import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 57349) (lf 57349)) (node (lf 3959808043) (lf 116554675683352) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 7231889363602151653384) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 1153055660595642472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812293645844612) (lf 3424597) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412517) (lf 131953610063926) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 17181032462) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090799)) (node (node (lf 114908697059469) (lf 107212047581200) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124557991190806554) (lf 810734800788160542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023575) (lf 93469628776486) (lf 2023575) (lf 2023575)) (lf 139104664576213)) (node (node (lf 2080579601) (lf 756683904919994384) (lf 2080579601) (lf 2080579601)) (node (lf 46734412161093) (lf 14161084424) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 114362363281476) (lf 843811) (lf 843811)) (lf 1144052860663513322))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 7315365901) (lf 10603986974) (lf 7315365901) (lf 7315365901)) (node (lf 130306155323589) (lf 140746615652360) (lf 130306155323589) (lf 130306155323589)) (lf 16040960235)) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322458773) (lf 113262583201856) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 97866467393556) (lf 114912724066449) (lf 114912724066449)) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 109964249595928) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 819750793585803310) (lf 69823350956091) (lf 69823350956091)) (node (lf 761939) (lf 1153029267886997542) (lf 761939) (lf 761939)) (lf 9150688575524852891828)) (node (node (lf 88255274414891845003001860) (lf 136349106503696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 14966669354) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 17181818990) (lf 7315693637) (lf 7315693637)) (lf 1153060609606975724))) (node (node (node (lf 2617319431) (lf 3178809) (lf 2617319431) (lf 2617319431)) (node (lf 105015105904783) (lf 98967723868206) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806791) (lf 107761535320076) (lf 61028331806791) (lf 61028331806791)) (lf 8389533805)) (node (node (lf 96216999387275) (lf 3342703) (lf 96216999387275) (lf 96216999387275)) (node (lf 855784546461073558) (lf 116561923440716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327135043605) (lf 140747420958740) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363561)) (node (node (lf 3691175955) (lf 14228676692) (lf 3691175955) (lf 3691175955)) (node (lf 106115691372719) (lf 9371810780636921724982) (lf 106115691372719) (lf 106115691372719)) (node (lf 1728715) (lf 855777391849963562) (lf 1728715) (lf 1728715)) (lf 9372063017957968363702)) (node (node (lf 127005338443943) (lf 11274616856) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 16376291444) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 114354578489400) (lf 7449927751) (lf 7449927751)) (lf 141304358887615))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 133602945179827) (lf 109963242962996) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 1153035863212032012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135037413930598604)) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119913) (lf 139652204838996) (lf 66524279119913) (lf 66524279119913)) (node (lf 581655) (lf 127554355527716) (lf 581655) (lf 581655)) (lf 16577880243)) (node (node (lf 3959644179) (lf 107213658783784) (lf 3959644179) (lf 3959644179)) (node (lf 4362592317) (lf 927851480844189768) (lf 4362592317) (lf 4362592317)) (node (lf 16980353229) (lf 13153894456) (lf 16980353229) (lf 16980353229)) (lf 9445854497302812360920)) (node (node (lf 31338833174537) (lf 810734797835190296) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560226109437932765320) (lf 639585917903945736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 936856480001851452) (lf 66528037642313) (lf 66528037642313)) (lf 141303956250817)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 128654538793098) (lf 139646433230872) (lf 128654538793098) (lf 128654538793098)) (node (lf 100344827939109294114947140) (lf 107761266884616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136905372803273)) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 12885426234) (lf 64325524332597) (lf 64325524332597)) (node (lf 53331750363153) (lf 8560226076996030562318) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 936828446616682632) (lf 918841536031588368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094124085) (lf 9371765731446508404766) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 11140562982) (lf 8120901717) (lf 8120901717)) (lf 139104933028053)) (node (node (lf 6509813777) (lf 92368640737296) (lf 6509813777) (lf 6509813777)) (node (lf 117111747322053) (lf 14966439950) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 17181474884) (lf 1990885) (lf 1990885)) (lf 14020088513050675347516))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 139648580960286) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 78074720927756) (lf 130306155323533) (lf 130306155323533)) (lf 16846282987)) (node (node (lf 112159850864778) (lf 3457383) (lf 112159850864778) (lf 112159850864778)) (node (lf 1098977826827436180) (lf 136352327729216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1080978823360118928) (lf 130851816718356) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129856946281)) (node (node (lf 46732801155093) (lf 13087522846) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356146207) (lf 1144009971319914542) (lf 35738356146207) (lf 35738356146207)) (node (lf 680011) (lf 11408998442) (lf 680011) (lf 680011)) (lf 8523817079)) (node (node (lf 98967322140804) (lf 6641539514444890226704) (lf 98967322140804) (lf 98967322140804)) (node (lf 5302181895) (lf 1728572) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 1062947375842525234) (lf 16443580645) (lf 16443580645)) (lf 1153060609204256988))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 109962840309806) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 130851279847436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110016824881924623630630988)) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974220062870) (lf 138552156323916) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307415701) (lf 8707908119275567382548) (lf 119311307415701) (lf 119311307415701)) (lf 141303419347153)) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117039) (lf 1117004865827602490) (lf 140200686117039) (lf 140200686117039)) (node (lf 1663131) (lf 936842186350624810) (lf 1663131) (lf 1663131)) (lf 66527500640313)) (node (node (lf 100617059360903) (lf 475160) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 14160461880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 17180360760) (lf 16577798375) (lf 16577798375)) (lf 9445881521099197104318))) (node (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1089971177462849682) (lf 12080382004) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53331750412365) (lf 90169483231246) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574799)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 17046683744) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 17181212708) (lf 1827033) (lf 1827033)) (lf 68727597867123)) (node (node (lf 1302559) (lf 109964249595962) (lf 1302559) (lf 1302559)) (node (lf 1581246) (lf 1117002666804510792) (lf 1581246) (lf 1581246)) (node (lf 1040479) (lf 15972810808) (lf 1040479) (lf 1040479)) (lf 1153058410315186392)) (node (node (lf 57728185999397) (lf 954858784151683096) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 90169080578056) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 1071971067906097212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 1157564758855909568)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 2885984269) (lf 98966650126366) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114897932) (lf 130851011411976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9150666052579048063176)) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 14227767354) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298487312) (lf 738671706776043540) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203773485231)) (node (node (lf 1204243) (lf 1135014318145765392) (lf 1204243) (lf 1204243)) (node (lf 68723839311925) (lf 9371810767442782191646) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510288921) (lf 91263492096038) (lf 6510288921) (lf 6510288921)) (lf 136905641074869)) (node (node (lf 6510092313) (lf 9664151568) (lf 6510092313) (lf 6510092313)) (node (lf 117111478853765) (lf 11006533668) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 17181573200) (lf 1892547) (lf 1892547)) (lf 141304224768245))) (node (node (node (lf 13221568645) (lf 3326259) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 11274764328) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 1153002877862707212) (lf 130306960629901) (lf 130306960629901)) (lf 15772246187)) (node (node (lf 25840603766799) (lf 3342697) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 113263120072776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 8707664924895688933396) (lf 942163) (lf 942163)) (lf 13577312605488510992464)) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576148511) (lf 1080959575597514798) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 127554758180906) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114800375)) (node (node (lf 125356406513796) (lf 810727104206766096) (lf 125356406513796) (lf 125356406513796)) (node (lf 13490512007) (lf 14161674320) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 1098976173398392882) (lf 15906676933) (lf 15906676933)) (lf 14093884496544365527102))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 11677728814) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 1062926485121597452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091621)) (node (node (lf 96217938911371) (lf 3252619) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558569) (lf 131955220676686) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 8560036937906308562980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731837136)) (node (node (lf 1677910037) (lf 878297595452440606) (lf 1677910037) (lf 1677910037)) (node (lf 140200551833759) (lf 1144050653250650170) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 1153049059365027882) (lf 6510321749) (lf 6510321749)) (lf 13872496543862660726840)) (node (node (lf 1035927981531660455) (lf 13825064984) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035271) (lf 104459175182396) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1098982770468175928) (lf 16040911047) (lf 16040911047)) (lf 141304359002353))) (node (node (node (lf 110510650499207) (lf 3359055) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538930286643) (lf 139650057355316) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843434569) (lf 93468018163726) (lf 62127843434569) (lf 62127843434569)) (lf 69826438291535)) (node (node (lf 1140973577) (lf 3539325) (lf 1140973577) (lf 1140973577)) (node (lf 34638710399027) (lf 138555109113976) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 1153019372147982372) (lf 1728711) (lf 1728711)) (lf 68727597867061)) (node (node (lf 86441664369572064459407374) (lf 1117004870861127756) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2097345) (lf 1135019264605683788) (lf 2097345) (lf 2097345)) (node (lf 1826975) (lf 13153894460) (lf 1826975) (lf 1826975)) (lf 8389615675)) (node (node (lf 128104447402149) (lf 100062001020952) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 8560027915313891016712) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 1153035866567475262) (lf 136905372803303) (lf 136905372803303)) (lf 3252619)))) (node (node (node (node (lf 873778601320824964) (lf 3473695) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7315218445) (lf 109961766567966) (lf 7315218445) (lf 7315218445)) (node (lf 130305886871749) (lf 1062924286098341896) (lf 130305886871749) (lf 130305886871749)) (lf 9150666052579047833768)) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 16912449594) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595529) (lf 6567806583544469602324) (lf 132505178595529) (lf 132505178595529)) (lf 140203773255855)) (node (node (lf 10403094675) (lf 107212987154456) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1080950779504492574) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 936839987327369254) (lf 14564368585) (lf 14564368585)) (lf 134705544077493)) (node (node (lf 319523) (lf 113259361976336) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 14161330214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1089999768121016514) (lf 130857722298476) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 141304224719069))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943849737030778894) (lf 11275075624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 93467883945996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389501035)) (node (node (lf 81604190059559036492267526) (lf 3162479) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407757334) (lf 136352864600136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 1062930883168108564) (lf 1990867) (lf 1990867)) (lf 1657386792527921232)) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705567) (lf 864791188308705334) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 17181261866) (lf 2056413) (lf 2056413)) (lf 16577880247)) (node (node (lf 88859811084653856798556166) (lf 7527172381168909221904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 15838576735) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 1153049059901898802) (lf 15369543845) (lf 15369543845)) (lf 141304358985967))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 139649654702126) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 1098955282677465100) (lf 131405532684431) (lf 131405532684431)) (lf 9298240007368016167116)) (node (node (lf 113811198697607) (lf 3449251) (lf 113811198697607) (lf 113811198697607)) (node (lf 66524279136297) (lf 14227865684) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 11006345252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896691)) (node (node (lf 3825410057) (lf 107212987695134) (lf 3825410057) (lf 3825410057)) (node (lf 1144019871287656606) (lf 7600977402648716738632) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369941) (lf 134152364916786) (lf 8389369941) (lf 8389369941)) (lf 141303956300009)) (node (node (lf 1384489) (lf 16643981336) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 76974940848136) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 140753326932024) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304358904001))) (node (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538661834789) (lf 112162400469046) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434513) (lf 107761669537806) (lf 62127843434513) (lf 62127843434513)) (lf 110620845065368920025317422)) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 94902964506261946789871642) (lf 783713200473751582) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023647) (lf 140748494667812) (lf 2023647) (lf 2023647)) (lf 112434528969722038816768052)) (node (node (lf 999903581552459926) (lf 1117024662070427760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 1117009263874277460) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 15972810812) (lf 843877) (lf 843877)) (lf 16980599027)) (node (node (lf 1044928033423917192) (lf 136347495383064) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634004080183119200394) (lf 8560036922513145774088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 1153055658179723332) (lf 136904835915945) (lf 136904835915945)) (lf 3211529))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361715851) (lf 1117009263874179096) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928820162573) (lf 1153014972222357512) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 1153055660864077932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3490133) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 136351656640566) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 8781451897892126474254) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735783)) (node (node (lf 114908697043081) (lf 13087408144) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738222026805) (lf 819741997492781086) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002143725928598) (lf 765703200144965670) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664576181)) (node (node (lf 4362330137) (lf 810727101253746704) (lf 4362330137) (lf 4362330137)) (node (lf 97926681079912863791333380) (lf 116007604027400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 127556503011396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 131951999451166) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1153025967338799112) (lf 114912724033677) (lf 114912724033677)) (lf 16846266603)) (node (node (lf 112709673787525) (lf 3195235) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517749035156) (lf 116561118134336) (lf 99517749035156) (lf 99517749035156)) (node (lf 132505178579089) (lf 9932570644) (lf 132505178579089) (lf 132505178579089)) (lf 9372026984762097385646)) (node (node (lf 7748434236364146507923) (lf 116561319460888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211759) (lf 864786790262194222) (lf 35738356211759) (lf 35738356211759)) (node (lf 761931) (lf 8560226090190170095654) (lf 761931) (lf 761931)) (lf 9298262528114529304756)) (node (node (lf 99517145063557) (lf 138548129792016) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 14161428530) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 17181868148) (lf 7315693605) (lf 7315693605)) (lf 1153060609606975708))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1543626759) (lf 1543626759)) (node (lf 131404458746027) (lf 100067235512366) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028331806735) (lf 114358605185036) (lf 61028331806735) (lf 61028331806735)) (lf 7584194637)) (node (node (lf 113809185431691) (lf 3375473) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974220161190) (lf 13690994764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632900) (lf 8781505944386189901844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363537)) (node (node (lf 3691241495) (lf 786467) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 1144014369366736950) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 1071950177184972842) (lf 2056403) (lf 2056403)) (lf 2039929)) (node (node (lf 100616656707719) (lf 11677319192) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 16376389748) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 127550328635448) (lf 7449927719) (lf 7449927719)) (lf 140204578824383))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602810945683) (lf 112162266251316) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092016033906830) (lf 1153049057351761932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135039063399366860)) (node (node (lf 7600842271574581174410) (lf 3219847) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 66524279119897) (lf 16107044960) (lf 66524279119897) (lf 66524279119897)) (node (lf 974871) (lf 129753378816036) (lf 974871) (lf 974871)) (lf 16846315699)) (node (node (lf 10671579283) (lf 954870335063883822) (lf 10671579283) (lf 10671579283)) (node (lf 4362592313) (lf 8855365006862502707272) (lf 4362592313) (lf 4362592313)) (node (lf 138553297895628) (lf 13959299128) (lf 138553297895628) (lf 138553297895628)) (lf 1153058410315284712)) (node (node (lf 57728185999399) (lf 954849988058529816) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 81372987424776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 1044942872669356092) (lf 66528037642281) (lf 66528037642281)) (lf 1157564759124410608)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 15704875146) (lf 1135039055815114776) (lf 15704875146) (lf 15704875146)) (node (lf 100344237589254090412032012) (lf 114358336749576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905372803241)) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 13422362682) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 90169885884436) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735727)) (node (node (lf 114358941237388) (lf 107212048171024) (lf 114358941237388) (lf 114358941237388)) (node (lf 68723570860085) (lf 864777994169171998) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973385241) (lf 127554489745446) (lf 5973385241) (lf 5973385241)) (lf 139104933028021)) (node (node (lf 6510092319) (lf 95667175669776) (lf 6510092319) (lf 6510092319)) (node (lf 125907840344261) (lf 14161182740) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 127557308317776) (lf 1876163) (lf 1876163)) (lf 14020088513050675216444))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9463472261) (lf 9463472261)) (node (lf 34637770743823) (lf 95668786282536) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629957) (lf 639588116927201292) (lf 130306960629957) (lf 130306960629957)) (lf 16040943819)) (node (node (lf 112159649513604) (lf 3178857) (lf 112159649513604) (lf 112159649513604)) (node (lf 134152566636692) (lf 138551351017536) (lf 134152566636692) (lf 134152566636692)) (node (lf 1080978823360086160) (lf 134150351650836) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 62129856946257)) (node (node (lf 10182836929063844724740) (lf 13087604776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956079) (lf 9371810776238875213870) (lf 69823350956079) (lf 69823350956079)) (node (lf 679963) (lf 104465013653546) (lf 679963) (lf 679963)) (lf 8121147447)) (node (node (lf 125356406538405) (lf 8855148803294062952464) (lf 125356406538405) (lf 125356406538405)) (node (lf 98531217785703672605851654) (lf 1826876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1098976173398360114) (lf 15638241477) (lf 15638241477)) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 112161863598126) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 134149814779916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091627)) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737953558581) (lf 139651667968076) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 9003074038853966594068) (lf 134704738771093) (lf 134704738771093)) (lf 141303419314385)) (node (node (lf 12282224791) (lf 16644595832) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 1117005965339246650) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056347) (lf 8781505956480817807402) (lf 2056347) (lf 2056347)) (lf 13872496543863466164312)) (node (node (lf 127005875364007) (lf 12885426200) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 107757710114872) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 1044939574134423608) (lf 15638257863) (lf 15638257863)) (lf 9445881518900173848766))) (node (node (node (lf 79791760605869320014209030) (lf 3195211) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 133052988022930) (lf 131953475846196) (lf 133052988022930) (lf 133052988022930)) (node (lf 62127843434573) (lf 91268994875406) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574767)) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279021593) (lf 136355548954736) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 801730897383931940) (lf 1777863) (lf 1777863)) (lf 66528306159701)) (node (node (lf 2080595983) (lf 112163272884282) (lf 2080595983) (lf 2080595983)) (node (lf 17181450430) (lf 927853679867445324) (lf 17181450430) (lf 17181450430)) (node (lf 778271) (lf 16375513144) (lf 778271) (lf 778271)) (lf 1153058410180968664)) (node (node (lf 57727112224777) (lf 819754091852234776) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 738665109437841416) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 140751447654460) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1157563659344281792)))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 1204363) (lf 1204363)) (node (lf 7315218469) (lf 100066161770526) (lf 7315218469) (lf 7315218469)) (node (lf 114912724082885) (lf 17180983304) (lf 114912724082885) (lf 114912724082885)) (lf 9150666052579048063144)) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 786490) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 9002749779680795328532) (lf 114912858317001) (lf 114912858317001)) (lf 131407411798191)) (node (node (lf 3422724115) (lf 286744) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 900806793335734302) (lf 8389140541) (lf 8389140541)) (node (lf 8120901705) (lf 1044926379994841126) (lf 8120901705) (lf 8120901705)) (lf 139104664461525)) (node (node (lf 6510092305) (lf 105562780467216) (lf 6510092305) (lf 6510092305)) (node (lf 125908377247941) (lf 14161313828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 129757942218856) (lf 1990891) (lf 1990891)) (lf 141304224768237))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 105564391079976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 90169349013516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224444023324234301610)) (node (node (lf 43432789811215) (lf 3391851) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855654) (lf 116561655005256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 9002812830075578630164) (lf 679955) (lf 679955)) (lf 1657386792662171752)) (node (node (lf 98966046916740) (lf 1597498) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823216705591) (lf 1144009971320225838) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 129753781469226) (lf 1827037) (lf 1827037)) (lf 16712130791)) (node (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 14966980688) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 140749434224690) (lf 15906676901) (lf 15906676901)) (lf 14093884494345342271550))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405666967751) (lf 140746884055052) (lf 131405666967751) (lf 131405666967751)) (lf 132507057823949)) (node (node (lf 113810124955787) (lf 3375481) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558553) (lf 136353267253326) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 93469494558756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011731804368)) (node (node (lf 1677893641) (lf 878301993499017246) (lf 1677893641) (lf 1677893641)) (node (lf 140200551768223) (lf 900825485033406528) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321741) (lf 11945836594) (lf 6510321741) (lf 6510321741)) (lf 13872496542763149099064)) (node (node (lf 1035923583082487942) (lf 14227767320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 116011630624828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 140750239547448) (lf 16040911015) (lf 16040911015)) (lf 141304359002305))) (node (node (node (lf 110512261111943) (lf 3457359) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339638579237) (lf 12214288438) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 765690006005432334) (lf 44535523123217) (lf 44535523123217)) (lf 69826438291503)) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 33539064487979) (lf 139654620758136) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 90163980468260) (lf 2023635) (lf 2023635)) (lf 66528305913909)) (node (node (lf 87421577519247) (lf 1080980471888609364) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 954876377143345230) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 13959299132) (lf 6510321745) (lf 6510321745)) (lf 8523833403)) (node (node (lf 128104447385737) (lf 1116992771199516696) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9002749773083725561864) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1153049061109858372) (lf 132506789404873) (lf 132506789404873)) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 4093943821) (lf 112160789856286) (lf 4093943821) (lf 4093943821)) (node (lf 112713566560397) (lf 882780298319200264) (lf 112713566560397) (lf 112713566560397)) (lf 9150666052578913616040)) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 17046683706) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858284177) (lf 765693304271880212) (lf 114912858284177) (lf 114912858284177)) (lf 9372026984762366017742)) (node (node (lf 12013707411) (lf 107213658325016) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 1144001175227203614) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 1044926379994873894) (lf 16711885013) (lf 16711885013)) (lf 9298276040563618513108)) (node (node (lf 352291) (lf 116557896908816) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1062940778772979750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 134156257230956) (lf 7315726437) (lf 7315726437)) (lf 141304224653533))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 105015105904807) (lf 131952670539816) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 9395699724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722662989)) (node (node (lf 81605370723237347941498886) (lf 3211631) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015642841255) (lf 138551887888456) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 1098959680723943444) (lf 1728659) (lf 1728659)) (lf 132507192107241)) (node (node (lf 116560313360516) (lf 13423370312) (lf 116560313360516) (lf 116560313360516)) (node (lf 69823216672815) (lf 100062001053750) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810587) (lf 801734195918815274) (lf 1810587) (lf 1810587)) (lf 17114783975)) (node (node (lf 88859811120682653817520134) (lf 7600977371862391160848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 15839518828) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 9003074055346641010738) (lf 7449944167) (lf 7449944167)) (lf 141304358985919))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284424723) (lf 100067638165556) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297862) (lf 8781505939988143390732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135039063399416036)) (node (node (lf 113811198828687) (lf 3473785) (lf 113811198828687) (lf 113811198828687)) (node (lf 66524279136281) (lf 131955623329876) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 104464611000356) (lf 729159) (lf 729159)) (lf 16846332147)) (node (node (lf 84628054252196339615170568) (lf 1080971123556745246) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1144019871287591070) (lf 918844281589432392) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8389369933) (lf 17181327410) (lf 8389369933) (lf 8389369933)) (lf 141303956283625)) (node (node (lf 31338833174565) (lf 16912449560) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 630578718649188360) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 140753863868472) (lf 1908841) (lf 1908841)) (lf 141304224751857))) (node (node (node (lf 756683911430455428) (lf 3342673) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538661834773) (lf 113261912113206) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750395977) (lf 114358739402766) (lf 53331750395977) (lf 53331750395977)) (lf 110621361578709332567638062)) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 7084333437505344225310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826967) (lf 1044925280483246116) (lf 1826967) (lf 1826967)) (lf 139104933028083)) (node (node (lf 999903581552459918) (lf 1135039060579942512) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 9298276022413756923988) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 16375513148) (lf 876647) (lf 876647)) (lf 16980599019)) (node (node (lf 127554691580040) (lf 954868679756480536) (lf 127554691580040) (lf 127554691580040)) (node (lf 1679437) (lf 8707610875103090622472) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1153051260938453072) (lf 128108608430249) (lf 128108608430249)) (lf 3260681))))) (node (node (node (node (node (lf 1106053) (lf 3211535) (lf 1106053) (lf 1106053)) (node (lf 11678343306) (lf 131948912312344) (lf 11678343306) (lf 11678343306)) (node (lf 51132458639373) (lf 9127264264) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 1153055660998295662) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 3359063) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418129) (lf 1071934784022183950) (lf 62127843418129) (lf 62127843418129)) (lf 132507192058063)) (node (node (lf 79724123619464) (lf 878288798419763216) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362575931) (lf 7084369466302363254814) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 8781415882289246978086) (lf 1777753) (lf 1777753)) (lf 134706483601589)) (node (node (lf 6509813785) (lf 1080943082922508304) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115941660810297348) (lf 14161117196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 129755526299716) (lf 1892581) (lf 1892581)) (lf 68727329366077))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 34637770743847) (lf 136350046027806) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960662733) (lf 8707745983091911983112) (lf 130306960662733) (lf 130306960662733)) (lf 15906726091)) (node (node (lf 79174300680324) (lf 3228003) (lf 79174300680324) (lf 79174300680324)) (node (lf 134152566751396) (lf 12885688384) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178546321) (lf 9932603412) (lf 132505178546321) (lf 132505178546321)) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 13087014936) (lf 1220629) (lf 1220629)) (node (lf 35738356211743) (lf 95663954542638) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 97867943788586) (lf 1007709) (lf 1007709)) (lf 9298276040562678857908)) (node (node (lf 125906229469349) (lf 139647641436176) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912811079) (lf 1728568) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 97860561862706) (lf 6778560549) (lf 6778560549)) (lf 1153060609606910172))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 11677417518) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 127552744914956) (lf 61028197556239) (lf 61028197556239)) (lf 8389501029)) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974220161174) (lf 131955086458956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762089264516544363790356) (lf 1153025968144105492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177)) (node (node (lf 10671546515) (lf 786499) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 1144019866924613690) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728667) (lf 1098971775351849002) (lf 1728667) (lf 1728667)) (lf 66528440295481)) (node (node (lf 127005875314855) (lf 12080021528) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 2097363) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 129749620326456) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 9445881521099734106334))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100067639189650) (lf 113261777895476) (lf 100067639189650) (lf 100067639189650)) (node (lf 1712209) (lf 1153055654421626892) (lf 1712209) (lf 1712209)) (lf 1957999)) (node (node (lf 7600842271574581174406) (lf 3375485) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 35737953443865) (lf 16643981408) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 130852890460196) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9224480056519836713138)) (node (node (lf 10671579275) (lf 107214061436974) (lf 10671579275) (lf 10671579275)) (node (lf 4362575929) (lf 8855392028460266979400) (lf 4362575929) (lf 4362575929)) (node (lf 794719) (lf 15570108472) (lf 794719) (lf 794719)) (lf 1153058410315284696)) (node (node (lf 57727112241161) (lf 1080950779503951896) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 666607515668217864) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 140750642249788) (lf 62129453998121) (lf 62129453998121)) (lf 1157564759124410560)))) (node (node (node (node (lf 1138823) (lf 3424531) (lf 1138823) (lf 1138823)) (node (lf 128654538793098) (lf 92369580261406) (lf 128654538793098) (lf 128654538793098)) (node (lf 100344827885064449117683724) (lf 127552476479496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132506789159081)) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 13690830906) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 6567779561946705330196) (lf 62128917192721) (lf 62128917192721)) (lf 132507191861423)) (node (node (lf 114358941237384) (lf 1080971122617221136) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389107771) (lf 86867861520414) (lf 8389107771) (lf 8389107771)) (node (lf 6510288969) (lf 129753513033766) (lf 6510288969) (lf 6510288969)) (lf 136905641205973)) (node (node (lf 4362280977) (lf 98965710602256) (lf 4362280977) (lf 4362280977)) (node (lf 112713432342661) (lf 14966489108) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 129756331606096) (lf 1925351) (lf 1925351)) (lf 14020088513050138345532))) (node (node (node (lf 10000343173) (lf 3457327) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 98967321215016) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 81373255860236) (lf 121509793800333) (lf 121509793800333)) (lf 16040943787)) (node (node (lf 112159850864772) (lf 3211625) (lf 112159850864772) (lf 112159850864772)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 1080978823225868432) (lf 17181081620) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 62129856913489)) (node (node (lf 10182981059645284720644) (lf 13087653934) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 69823350956063) (lf 927837187193028654) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 107763548586026) (lf 1007691) (lf 1007691)) (lf 8523800631)) (node (node (lf 125355601207428) (lf 7527028265980833103888) (lf 125355601207428) (lf 125355601207428)) (node (lf 13893181639) (lf 14161576004) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 140749434191922) (lf 15638241445) (lf 15638241445)) (lf 14093884496544902529118))) (node (node (node (lf 11208302727) (lf 3195197) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 113261375242286) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 17181016076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057873101)) (node (node (lf 113810124972175) (lf 3506545) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772813337) (lf 116562057658446) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206549) (lf 91270471270436) (lf 134705007206549) (lf 134705007206549)) (lf 1153054011731837160)) (node (node (lf 12282159239) (lf 16913031292) (lf 12282159239) (lf 12282159239)) (node (lf 105015642808479) (lf 139646433230906) (lf 105015642808479) (lf 105015642808479)) (node (lf 9224371956932425629850) (lf 1153025969620500522) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466164280)) (node (node (lf 127005338427527) (lf 13422362648) (lf 127005338427527) (lf 127005338427527)) (node (lf 99135754527523827993837576) (lf 17180549176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 1062953972912341048) (lf 15638257831) (lf 15638257831)) (lf 9408965512754617893054))) (node (node (node (lf 79791760605869320014209028) (lf 3375437) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 133053122240658) (lf 136351522422836) (lf 133053122240658) (lf 133053122240658)) (node (lf 44535523155985) (lf 747675607495917582) (lf 44535523155985) (lf 44535523155985)) (lf 62129856700463)) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 94298575369917379513745432) (lf 138554572243056) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023641) (lf 801730897652367396) (lf 2023641) (lf 2023641)) (lf 68727597867109)) (node (node (lf 2080563215) (lf 116561319460922) (lf 2080563215) (lf 2080563215)) (node (lf 17181450430) (lf 8855365009061525962828) (lf 17181450430) (lf 17181450430)) (node (lf 1827023) (lf 2097208) (lf 1827023) (lf 1827023)) (lf 2056315)) (node (node (lf 57728185999369) (lf 98962489376792) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 738665109706276872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487591464) (lf 140753058463804) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195139)))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1597579) (lf 1597579)) (node (lf 4093992973) (lf 10603675678) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323595) (lf 74770817679368) (lf 130306155323595) (lf 130306155323595)) (lf 8855486620552901755048)) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 16107044922) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595533) (lf 1153011674492731412) (lf 132505178595533) (lf 132505178595533)) (lf 140203773452495)) (node (node (lf 1812127763) (lf 548888) (lf 1812127763) (lf 1812127763)) (node (lf 8389107765) (lf 8855355976573503766558) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 140748628885542) (lf 5973286937) (lf 5973286937)) (lf 139104664461493)) (node (node (lf 1297071879068254224) (lf 109960827043856) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 117111747289221) (lf 14966620196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 130857453863016) (lf 1925315) (lf 1925315)) (lf 139105067245805))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 112161460944936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 91268860657676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613)) (node (node (lf 43433863553039) (lf 3195245) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 13422559304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 1153019371074240532) (lf 1745107) (lf 1745107)) (lf 1657386792662171728)) (node (node (lf 116558232961156) (lf 12885426211) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576082975) (lf 954862082686664756) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810643) (lf 130853293113386) (lf 1810643) (lf 1810643)) (lf 16712130743)) (node (node (lf 30239724216359) (lf 864770299735310352) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165191) (lf 15838576723) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 8781505960878864318514) (lf 16443547845) (lf 16443547845)) (lf 115457101795695841518534718))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 882782497342455820) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 3408249) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524816023607) (lf 138552290541646) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 97867541135396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011597586640)) (node (node (lf 3825410069) (lf 918841536971112478) (lf 3825410069) (lf 3825410069)) (node (lf 864796144030826654) (lf 8855337980866691924032) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8389402717) (lf 11945869362) (lf 8389402717) (lf 8389402717)) (lf 141303956300021)) (node (node (lf 1035927981128999046) (lf 786456) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035269) (lf 134154579509308) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 140750642249784) (lf 16577781927) (lf 16577781927)) (lf 141304358969585))) (node (node (node (lf 92918464454789) (lf 3490127) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638579221) (lf 105565330604086) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192783) (lf 9529917454) (lf 62128917192783) (lf 62128917192783)) (lf 69826438094895)) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 33539064487963) (lf 139654889193596) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 1044925280483213348) (lf 1728663) (lf 1728663)) (lf 68727329169461)) (node (node (lf 105014032031887) (lf 1117009268907638868) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 8855392031758801862734) (lf 581699) (lf 581699)) (node (lf 6510288977) (lf 15570108476) (lf 6510288977) (lf 6510288977)) (lf 8255266875)) (node (node (lf 92919873962120) (lf 1144014369366392856) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772278987) (lf 91268592222216) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 9003074065242245660740) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3244321) (lf 872488965) (lf 872488965)) (node (lf 7315365925) (lf 113260301500446) (lf 7315365925) (lf 7315365925)) (node (lf 130305886871693) (lf 936823494652952584) (lf 130305886871693) (lf 130305886871693)) (lf 7449976939)) (node (node (lf 5167521805) (lf 3514795) (lf 5167521805) (lf 5167521805)) (node (lf 134702322573477) (lf 109964048269376) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178595473) (lf 9002776801278559600660) (lf 132505178595473) (lf 132505178595473)) (lf 9372026984762366017710)) (node (node (lf 10403111059) (lf 107214061027352) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 7600842277067709333544) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885001) (lf 140748628918310) (lf 16711885001) (lf 16711885001)) (lf 9298276040563618513076)) (node (node (lf 417827) (lf 9664462864) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 11409186858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 17181802604) (lf 7852597349) (lf 7852597349)) (lf 139104664527069))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 136350717116456) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 9395732492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194661)) (node (node (lf 81605370723245044590043146) (lf 3244399) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015642742935) (lf 139651399532616) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610133) (lf 140747420925972) (lf 64327403610133) (lf 64327403610133)) (lf 141303419363565)) (node (node (lf 2080579607) (lf 13691805772) (lf 2080579607) (lf 2080579607)) (node (lf 69823216672799) (lf 1135007169977466934) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 8781451913285289263146) (lf 2056415) (lf 2056415)) (lf 17114783927)) (node (node (lf 100617059377319) (lf 1080943082923098128) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 15973638254) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 104457765879864) (lf 7047274535) (lf 7047274535)) (lf 141304358953199))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 12080070708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 1153029266142167052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1080994218402152652)) (node (node (lf 6420178585566483398790) (lf 3506553) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953542169) (lf 136353669906516) (lf 35737953542169) (lf 35737953542169)) (node (lf 974937) (lf 107763145932836) (lf 974937) (lf 974937)) (lf 16443662515)) (node (node (lf 1269787) (lf 1116999920575774750) (lf 1269787) (lf 1269787)) (node (lf 1144019320927797406) (lf 8855355999663247949896) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832804045) (lf 491576) (lf 14832804045) (lf 14832804045)) (lf 141303956283609)) (node (node (lf 22542605918217) (lf 17046683672) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 1152998479547695112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 1071961172301299772) (lf 66528037642343) (lf 66528037642343)) (lf 141304224751809))) (node (node (node (lf 900799099506311300) (lf 3375445) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299827) (lf 116560447045686) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843418185) (lf 129751902421006) (lf 62127843418185) (lf 62127843418185)) (lf 110621361578709332299202606)) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550665754) (lf 7822203200455068467230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 1098968476816998436) (lf 2023623) (lf 2023623)) (lf 136905641320661)) (node (node (lf 999903581552427150) (lf 1135043458626453624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1663171) (lf 1117024657037197408) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 2097212) (lf 942183) (lf 942183)) (lf 17114816755)) (node (node (lf 127554691563656) (lf 1080976068271767576) (lf 127554691563656) (lf 127554691563656)) (node (lf 42336231399437) (lf 93467615510536) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 1153052360450097232) (lf 136905372803301) (lf 136905372803301)) (lf 3293449))))) (node (node (node (node (node (lf 1138821) (lf 3244303) (lf 1138821) (lf 1138821)) (node (lf 15704899755) (lf 136347495694360) (lf 15704899755) (lf 15704899755)) (node (lf 59928551661581) (lf 9127297032) (lf 59928551661581) (lf 59928551661581)) (lf 128108474212521)) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 139650191573046) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192777) (lf 855761998687207438) (lf 62128917192777) (lf 62128917192777)) (lf 132507192058031)) (node (node (lf 936828446616682632) (lf 878294295977984016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723839311931) (lf 819742000042917918) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288981) (lf 11140530214) (lf 6510288981) (lf 6510288981)) (lf 139104933028069)) (node (node (lf 4362330129) (lf 86871082516496) (lf 4362330129) (lf 4362330129)) (node (lf 97926681115943859833552900) (lf 14966423564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 130855037943876) (lf 1925349) (lf 1925349)) (lf 14020088513050675347548))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 138549069316126) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 1153051256106614792) (lf 121510062301325) (lf 121510062301325)) (lf 15906726059)) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134152566751380) (lf 131954281152576) (lf 134152566751380) (lf 134152566751380)) (node (lf 1080978823360118984) (lf 129752305074196) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1974385)) (node (node (lf 46730922074117) (lf 138551552344088) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823350956087) (lf 1116988373153038382) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 11408965674) (lf 761883) (lf 761883)) (lf 2023543)) (node (node (lf 125906229436549) (lf 6198817656675055681552) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528711) (lf 1826872) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 855781789896474674) (lf 15906709733) (lf 15906709733)) (lf 1139548161054703836))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 105015105872015) (lf 105564793733166) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 129751768203276) (lf 61028197523471) (lf 61028197523471)) (lf 8389501005)) (node (node (lf 96216999387271) (lf 3441009) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107986125593821334) (lf 136353133035596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632852) (lf 1153035863748902932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 12282159251) (lf 1597536) (lf 12282159251) (lf 12282159251)) (node (lf 106115691307167) (lf 1117002666804314170) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056395) (lf 855777391849996330) (lf 2056395) (lf 2056395)) (lf 66528306077753)) (node (node (lf 127004935774343) (lf 12214255640) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 5570527288) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 134148203708472) (lf 16040927463) (lf 16040927463)) (lf 9445881521099733975230))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133053122248883) (lf 116560312827956) (lf 133053122248883) (lf 133053122248883)) (node (lf 44535523156041) (lf 81373390077966) (lf 44535523156041) (lf 44535523156041)) (lf 62129856929871)) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 66524816023593) (lf 16912449632) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777875) (lf 134151425392676) (lf 1777875) (lf 1777875)) (lf 2007157)) (node (node (lf 86871821664394) (lf 1080971124630487086) (lf 86871821664394) (lf 86871821664394)) (node (lf 1441187619047702584) (lf 1080973869248675912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 15838576696) (lf 778319) (lf 778319)) (lf 1121531563521933528)) (node (node (lf 31338833158153) (lf 92365419511832) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 8707529810309797806088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 1044949469739221052) (lf 66527500509225) (lf 66527500509225)) (lf 1157564759124345024)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 4093992997) (lf 95668115193886) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114947084) (lf 129751499767816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136904835670185)) (node (node (lf 10403045515) (lf 3440987) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864341) (lf 13825065018) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901283135817486237712) (lf 738671706507608084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773485263)) (node (node (lf 114358941221000) (lf 1116999919636250640) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362575925) (lf 1144001175226892318) (lf 4362575925) (lf 4362575925)) (node (lf 8120967257) (lf 130853024677926) (lf 8120967257) (lf 8120967257)) (lf 136905641205941)) (node (node (lf 6509764625) (lf 100065222246416) (lf 6509764625) (lf 6509764625)) (node (lf 125908377215173) (lf 116008409333780) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 130855843250256) (lf 1990887) (lf 1990887)) (lf 14020088509751603462204))) (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 100066832859176) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 666609714691473420) (lf 130305886822541) (lf 130305886822541)) (lf 16846250155)) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 112163608428616) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 801722101559345172) (lf 696403) (lf 696403)) (lf 62129722695761)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576148527) (lf 954858784957300782) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007643) (lf 114360618450986) (lf 1007643) (lf 1007643)) (lf 16712130803)) (node (node (lf 1026919682362613892) (lf 756683908678221840) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15503794375) (lf 14966882372) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 855781789896507442) (lf 16443613413) (lf 16443613413)) (lf 14093884496544902398014))) (node (node (node (lf 13355786375) (lf 3326269) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 116559910174766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929432590) (lf 855760899175546892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127639757)) (node (node (lf 113811198713999) (lf 3342709) (lf 113811198713999) (lf 113811198713999)) (node (lf 66524279136309) (lf 13825212494) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470204565) (lf 747687702123823140) (lf 134704470204565) (lf 134704470204565)) (lf 1085498367919587536)) (node (node (lf 819742003734659206) (lf 17047249022) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 1135043453861691450) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810525) (lf 8560226092389193351210) (lf 1810525) (lf 1810525)) (lf 13872496543863466033208)) (node (node (lf 819750800968704134) (lf 13690830872) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485877768) (lf 17181696056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1071961172301299768) (lf 16577847527) (lf 16577847527)) (lf 141304359002361))) (node (node (node (lf 92918464454791) (lf 3391821) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 8781397854696597929998) (lf 53331750412361) (lf 53331750412361)) (lf 69826438324303)) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 94300641405253634983526424) (lf 139654083887216) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777815) (lf 9002812838871671652388) (lf 1777815) (lf 1777815)) (lf 68727597867093)) (node (node (lf 4228112399) (lf 136352529055802) (lf 4228112399) (lf 4228112399)) (node (lf 17181450430) (lf 1080976068271931468) (lf 17181450430) (lf 17181450430)) (node (lf 2089183) (lf 12751192124) (lf 2089183) (lf 2089183)) (lf 8523849851)) (node (node (lf 92919941079177) (lf 100059450884120) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214411) (lf 7231862342004387381256) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 140753863868476) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 7315365931) (lf 105563719991326) (lf 7315365931) (lf 7315365931)) (node (lf 114912724082829) (lf 1044909887320424456) (lf 114912724082829) (lf 114912724082829)) (lf 9150634525732254580904)) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 16643981370) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 93468420816916) (lf 114912858316945) (lf 114912858316945)) (lf 140203773452463)) (node (node (lf 82814444134824463330082835) (lf 1597464) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11658900736126696767540) (lf 927828391100006430) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8120901657) (lf 855775192826740774) (lf 8120901657) (lf 8120901657)) (lf 139104664330421)) (node (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 11140751398) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 17181769832) (lf 1990851) (lf 1990851)) (lf 141304224719085))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 116559507521576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 747674507715854348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722712141)) (node (node (lf 43433863667727) (lf 3309933) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 131954818023496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 81367887446036) (lf 1728707) (lf 1728707)) (lf 1657386792662138960)) (node (node (lf 116560313360530) (lf 12885450816) (lf 116560313360530) (lf 116560313360530)) (node (lf 69823216705583) (lf 7822284277342989189172) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810635) (lf 134151828045866) (lf 1810635) (lf 1810635)) (lf 17114783987)) (node (node (lf 56628540203047) (lf 8855301925681393827856) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503777927) (lf 15839420524) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1153025970157371442) (lf 16443547813) (lf 16443547813)) (lf 141304358985975))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 138550143057966) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 1044912086343712780) (lf 131405532717199) (lf 131405532717199)) (lf 139104127590605)) (node (node (lf 96217938911367) (lf 3424633) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772715033) (lf 139651802185806) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 11006312484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852679219)) (node (node (lf 31337759285257) (lf 954870333990141982) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656622) (lf 1080969471202164800) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6241820749) (lf 129754318340146) (lf 6241820749) (lf 6241820749)) (lf 136905775554793)) (node (node (lf 1035927981531652230) (lf 16107044888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 17181597756) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1099008059235991608) (lf 15503777959) (lf 15503777959)) (lf 141304358969537))) (node (node (node (lf 110510650499205) (lf 3211601) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864371) (lf 109963377180726) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 9529950222) (lf 53331750412305) (lf 53331750412305)) (lf 110621361578709332567834670)) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 67624059232307) (lf 756691605259616286) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827015) (lf 1098968476816965668) (lf 1827015) (lf 1827015)) (lf 112434676557187077582389300)) (node (node (lf 999886538786652302) (lf 1135023667417153620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 1080977167783559246) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 15838576700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114833147)) (node (node (lf 127554691580068) (lf 105557411708952) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893197963) (lf 747672308961034248) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1153051260133146692) (lf 136904835915977) (lf 136904835915977)) (lf 3178761)))) (node (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 7315169293) (lf 116558836432926) (lf 7315169293) (lf 7315169293)) (node (lf 121510062301381) (lf 1044909887320457224) (lf 121510062301381) (lf 121510062301381)) (lf 109412288176133265261412394)) (node (node (lf 9887797105876965343236) (lf 3539297) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 1153014973027663892) (lf 132505178579145) (lf 132505178579145)) (lf 8855513644349823500462)) (node (node (lf 12013723795) (lf 107214597963800) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 783718700582027304) (lf 35738356244511) (lf 35738356244511)) (node (lf 136354006204616) (lf 1153025969352065062) (lf 136354006204616) (lf 136354006204616)) (lf 9298276040563618382004)) (node (node (lf 3557105701) (lf 131951059927056) (lf 3557105701) (lf 3557105701)) (node (lf 8412670172895966150788) (lf 14161362986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 134156391448686) (lf 7047258181) (lf 7047258181)) (lf 9445872513900345131228))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 138549740404776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 104463000387596) (lf 1695823) (lf 1695823)) (lf 68727060930637)) (node (node (lf 87420906365067) (lf 3285391) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322663) (lf 113263388508236) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327672045589) (lf 1098959680723976212) (lf 64327672045589) (lf 64327672045589)) (lf 132507192107217)) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 69823216607263) (lf 1144014369366425654) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826971) (lf 9002812842170206535722) (lf 1826971) (lf 1826971)) (lf 16577781943)) (node (node (lf 96218610196615) (lf 10603446296) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 15973736558) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 107756703416376) (lf 7986864231) (lf 7986864231)) (lf 141304358953151))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617462112403) (lf 105565196386356) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297806) (lf 8560226075896518934540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135039063399416012)) (node (node (lf 7600770206283894702214) (lf 3539321) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524816023605) (lf 138552693194836) (lf 66524816023605) (lf 66524816023605)) (node (lf 974919) (lf 114360215797796) (lf 974919) (lf 974919)) (lf 16846348531)) (node (node (lf 3959676955) (lf 1135014319085289502) (lf 3959676955) (lf 3959676955)) (node (lf 1581121) (lf 7822347338732888768584) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 12751192120) (lf 16980353237) (lf 16980353237)) (lf 141303956185305)) (node (node (lf 57727112241189) (lf 756691601501437976) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 78074452492296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500755017) (lf 140750239547452) (lf 66527500755017) (lf 66527500755017)) (lf 141304224686273))) (node (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140480991253) (lf 12214599734) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 134149948997646) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735787)) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550600218) (lf 783713203023888414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 140748494700580) (lf 1630359) (lf 1630359)) (lf 136905641320629)) (node (node (lf 8191210140077751713934) (lf 9663873040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 9127485448) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 129755123646526) (lf 843843) (lf 843843)) (lf 17114816747)) (node (node (lf 1400875) (lf 1135019264605519896) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 765686707202113544) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 1153051262549065832) (lf 132506789388489) (lf 132506789388489)) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p29847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4e328864b0b313e463bb83531ec53e3e3a888d311e723d42b488f30f5d3e3639a8f8b8e161d92763c7730ad20ccc39687ae90933b1c4244f898e161d8a77fc571075a126c77f4f8785b23e1639587509d5b15c41a88eac9f07028c00c44c5895e1312268c3eb081d0e3e2688ef9071e19727c0c3a3079d3dfe35c88d71efb236446344d58a361352750cea10f413dee3e78f798e621d927bbc03902693dd61528f71054d3dce252810c9ee300e40d64883913a220a438c8f510e13dbe01580a49ed715a43948f6a9edb3da435b4f5386763d4a7b5c66b0d6e1ecc7b4ced511853d8e2b78f629ecf20dc42944d5896a135277cc4b51df13ace25a8eb29ecb0e2c21b4f638fa21a2c3e448c9919623227b0c5610caa1e7a7afcd0118d608b46874f5d8bc61d427adc38f09a13d662b787cf0e621f1a26ac70909a93d5e41b88929c37342c0f68e1a9eab15843d24f53836a0ae27a8c4991c393d3e47d882d919620b27a6c5610f4d239e3a782c38586239a79ccf390e9d3d2e7a482a70e0a1c642cc4f49826204bc00c4f478bc20f3a7a2c55f0f4d3d0e1f7854c858723a446a42c1858214041614f418ee21bc4185878a9e7f1f641b64f258e7a15bc3e98f249e7b12bc37784c69e77031c0864edb8a7614cc76d4f398bde235279bc7df06e13cd615a82fd85fa20e4799c8e910913cc63b78ed09e5f00ac053483791ea20da796c6911e513cae76a88d2910b0e8c47a888509c93ca639b873b0b31216e42e885a9e4f23ec439c8cb10e53c963bb87c69e471c5c2af87a29c171cac1678e0a9e43144c78fc5e10ea13b862b4833f1dc13c7628684870aed3c6e0668e1e9e331de43d14f17893a118278ac7350ec93c4e2d681aa9d6b15c41a18eb5009205f275ac57106863b7475a8163003113562af84d49e23033c70f483b91b220ea409c8d910253c3e399872f0b313c3647488e70f193c2e2b7834b0f8e152c0bc4f098efe1df42cc4f07802602aa782c4b90efa1b92781c5a70c2938fe25a8e3e9e0308b46bc4eff819a117277ec4b50aba135277dc4b509a93be61c484d09def125c1f784349deb169c32d4ef3896a134244dc89d11353a862b086210d763a82778c11b04c93bbe2b783530d161f2a761c5fd1d853bb634886970b313bae37f870f0b313ba63b883070f153b9e3eb8ee586960db26d7c2591b5d3b8e33f86830b313b8633587b09dbf0b3415a4edd8ae20d0c76dc14b02f13b660b280bf02ed20fe42e883e9daf224c76ac8f511e53b4e2b086550f493b462b4872d067a1eba767c32f1b6d3b3647488e6910322043c588d911d50a6612c82989d9715a43b78ebd0f5e3b264738ec791d223da762c5c70f89388671088e69d871cc42b785f10b321dfc33f87c49d8312d43868e250b311c1e37d87070b31206e44e881a9d7f226c44e88dc9d7b1dbc3c54ebb8e623ae63888eb78a361d9275ac16502f13ace2ae838909a53ac6045823f0d45208e033882311c21fda2eac5d70baa140a757c62d0d393ab639e87c6919f175c4674eab809a074a754c0330155205644e88149d4f00cc70380a49d4b169c3094ea38b52184a750c5a70cb902b604a854c815302a400380ac9d3f14742814e9d8b6a1c721aac17506a93a6e2e3869c853f046c14f8e349d331cd474bc51d0c1e1d9a74ac54d1c0e106c05548639122218a749c0ab1d231074218854c9d1f0ebc1f24e8d94222714745c18514d13a2608d8e87806604ca742c5c90b313a0e1d880189d0316342c981d7001e09b273fc00d0026075c2c7826c9cfb1a9c32c4e7b8a32140a467c05903a91fce36e82668ed71fcc46747638ec613b43b54e798c42196a709c5d300a6384a3ffc8e30ffd39de2c9826a9ceb15843d14e738c5a081a738c7dd06d539be11e8053041239b62c681d68fdb1fb40014e6b8b66196a734c08b0415399e0458e409ccb18bc2a6439f86f210bc1cf482f885610642a647a991c220ba3d0c7a10a721ea202ac0550a05398e1bc839e9cc301642814e5f8b8e185272ec627035a396e003820a9cb300d40d44e5780a6074a72ac8e11045229e2c187f3114d394e01a81b09ca300e4727c5b7036111661bd805508b217441dc4e4d8c4618942a64e4b829a0b22724c82f11c22102723c379007a16e41cd4e458f821fa2721c379007a16e41ce4e418c4e082a71fc51b09ad10f60068208886f10f429b84369c7b0fcc21c48039122200a400c80110c323444304e3b807a16e40d64e39806a029271bc631012e082a71ac6dd04d538ce2db86dd114b09ac3f8c0090361198e3f888a50b05197e32f85870cc5066e0cd8045044e06e2718c5c70c2103962d5861081c7038c00680e49c0b38147004e2f808216f40dc4e059c061aa47024e2d812238ae313820c90ab235c46c88549c53236c434c8cb10d1186e36586198c36161430c4e1d8ada3872713ce1502fe0f9e0b2801887c30f9c27583e09c4b18ac314854c90ff22542f7c8e910fd17b62f785790bd9388e0b280989c4323a444a487587ee118a3fac7f510e9387e2b683ad07de124c22e4e1d875a118270dcbf5180a078c60646a38c5a0832350c6a30b1a1a8270cc0950415385e42f88e310ed38560a2816302fd384e12481d69c2316a43084e0f8c9e195c2cc4e0d860a2a4a705c2590569382628b82db0e9d381e044808d0a99) (ReplayFast.packedGroup 6 0x3d02847c7c70f921cdc7d48ee3211b1c543d0508b8d161f2a844cec90f5d421e34587c891e723cc449413b8ac2195421941378276002409b5085a0561132841c6ef0e9d420628e860907b93efe39887c71f7e1f2a83fc00700f941f61a0836aa0f719ac3d9507981220062737c0911cdd41de2d387a0a0eb036c23150738c4e39aa40cc819089941c63b983370f5d41be0458208a0db0df42a6506b80ba0f82810c6f1204141a62db871aa0cf1a2422d506586921a643e55007866e401a831c1bd03ed41862fd86070b31417e2d786210b3141760de81fa9ef31f5c7bc505b8c1e1da282cc3451e121f1a656cd89098232b282bc5b1073541561dc8502a0a71fbc46e50518e5a139447c48f18b1e1c72425c84b11e1413e36d871ca09b021c052504b859e1d3a824c3ad08b5411e296840e9f5319447d450458e5e1b92821c54908713e263058f88a08300dc2da839ca07f0e8c47a503d8c161da27e7c5510a0e11ec1c08fcea077032400c50398c161d8a06bc39d0b6210e2068c0d101ae006281bc5e71f0d210e4078842a06b1f543988768a0671f3c3bb90318e621f12817c72d1f8918163028598a05b16e4731502b90e62262814c6210cb9409e02681f6a04b0dfc3738ef2a0470d440bc502185c61d3a80fcf39098d407601b839aa03715a409f872d0fde23f43d64f2788923c9c3d65019810e029a80bc50102f1405624c8fe4a027156409486f5098d40460a5873d06a20b12807c547087540360e2873f0bb1402e39e83510f9940163949004903321cc40c50099f361532803c66b0f61401633487aca00713f43b45001806200ac21b4fff806602927fec3f10b313fee1a68f169ff3383c1f884329fef1ce413086e49feb14b43d64fd98e521dbc27287ef11f223ac46e8fd89fe71dbc7f8c7290f593b467688f2b1c113fbe00981329fdb163c38d4123828e048a7f5c00d00f93fa63b98fe78e521eba22bce2508ae0fe27c2c2db1f093f961d6845c9fc70fcc21a444b8746112a7f0c86b11593f7e2d7865a9fbb01e4306810f021a0f8401b8fdb810e02aa436c14d10d93f663d6874b0f0e19942ed86350d9d21fe43f84c29faf05ec280854b0f993f560a98c189fa7113479387b09fa30d4c7ac4fcf898a17bc44a85769f9b112435887f58fea23327e5c3a31e8d3f260a280189f8f1ca47e2c76f0f5d238e28e860f11c60f8a091c25f02451c961f7845a8e3f1c942c4871e9f8705140914fc18ba6075a7d5c0af08953d4e1a68f5290cb0bdc4324fa78e7a1f1a7cfc5ab07353d4e0de82549e2f06f41644e4b8386392a770c08b01553b0e31f86b09d8318b41054eb5807a16e40d84e2f8eee1f12713cfab0f8923d61f5844891d3183c1f288e389fa1d9a470cef31df604c41cd48d987de117246bc66b06761eca468c1bd0581232e20a854c9183183c1f048bf8ede3b8245cc7350ecd22d61d683dc805b00b401884d2809f013c28148b387263bca458c03909ad21b60a3801888131024224887110d922a637e8ec0871f12d41c748a38aaa3e7a450c14b1d6922762b88e2691231cb47a9488f8faa3b0a42ec2951f4d1ed62b68f1687070794717425d833a09720dcc19903710dce1b98382870b0dcc1c2438786e60e1a225c5670895131e25784c6898712bc26145778aca15da3d7c5690f5d05c62b581708f6315a43d847ad8ad21eb2228c5690f69113e2b38450889b159c22744498ace11220d0c5670899065e0cb81a09097217442547ef913a1fba001c8d1000521ae471886a87db238c1f647ed91c61fb242fc8e310bd2136471884c901f238c407481f91c6207a446c8e31169171646585c489cb2364272411791b2045a445c8d911ad20ce46c88328c3f23a430f480d91d22032437c8e910dd219647a8864908f23d4423482b91ea20aa428c8511181222642888b090f7214443d43ab91220eaa404c89110111ff644887fc908b22fc4224811917e20422c1c8e10b05221e47088b88c3f22cc30f45c5915217122c1c8a10b0521ae45185828a63223c2984865911614c2406c88d0a61139644384e48fdf222427243ed90d60fb21d5c8650755045e406811680071fbc00141bb833206ea78ec5651e393be628c855d1df11ece2b487b29c131cac7044f5b8abe3d6a762c56f1d893d8e3bb8f629c670a7471948758ada21d21ccc37907310e761bc839c8dcb12e437241238976048a26cc4b509b1134e25a84d289af12d426b43f986fa0fe21cdc379073511762b6845c87730dec1dc445f8ada117a22dc56d08b511862b6846088c715b423147cd8ade1f323e2c56f0f891f262b787c882fb15c40be41778ae205da0bcc57102f11f1e2b787c68f9715bc3e54f598eee3d62792c3451e493c1639b8f049c2b15c470a4fbf8efe1df43418ec31dd61d8a7dec14b069a05fe2b8817e9bf7120431f8dfa9f770eb424d83e49f730fac2044fb78c121d820bdc57102f53ed6795874e9f6700ac03d4fb189420f7a7d7c58f0c253eb609f82b89eb712d43898f5a9d8b1cec7624fab8e261c047714fa98c963ca27d3c28f052e33ca76cc5711db13e962608bc09efb176c3b448678d6e3df44334fa3817e031400c4f9f8a1e3e7a7d0c2d90e561d3a7cfc8e70f15215642a83669f3b121c35b4f9b8ef61de42cc4f99892e10ca7cbc53b0a961e9a7cac8d910cd)) (q (ReplayFast.packedGroup 6 0x40c05251d58416165400c51d3806a45228e8c587035947068e08196a39f022c10251cd8b5a472e01a81aca39317340e851c7970e2e5410d8baaa38b15bc3f2860b0fcd470e2d681f3115700bc0d64887910e22aa8e0c7fd104146fe2c6865ca37b062455251bb8d9604328dcc5cd235d46de53e8a9106662b828dac917236724a40c28946a363174c0ea51af8d8a3a928d6c34106d146968d28aa5030a272a8d5c591039a00628d4c5cd03a92bde57b8baaa34f01340248250a34b15c450b5191a3222c4259cc3391671468e02681d4a34306144eb519f944e0614573519d8ba6074227dc4f909f60b225a2c33f1689466e4e18185141d46662e681d2a32f14cc274829b053a3bea432c31906d10bd617a8864a32b28840c98986830f061c0c5899c96070cb419383211605464e19e8333161546461988b44a31f174c0e941bb808206ea8c6c5bb0bd52e9e029824701cd2836022823114192bde1b28ba6941b170c0dc49df810e037a4d7c0450b7a06e24d3c889105126064c08af713be063c4d34981935e06140c48980935f279c0c089ae89c728e4506818513810ace2e98e56850f0a1c1458cfc85630acc27182b0a31707ac60251898a3a02028c3c2a5099e0a8a8c2c091047a0822400c02506e6200404f51839c8e0e6c01881fca0330f5c7234e0b868e382a7c5c7dd1f152db633a87b093f706140c589fa96c700ac07f901896bb2d8c5ae846f16d93356145827519a92d662408b5896b711ac2388b5a96b311d42438b5896c711a423d8b62a303188432c517f8a36157c3848ef28d0b1a141d9845aa2fb15741f784950ca60e4c219517b81a6388a804c561201145e61ec85ab00620e728bbc5a70b5e1d828bac50d08de15da8b9c119011e00628b8c50d22df15542bb50078ee6401a8b6c14b068605f28b5c4750cd245a43d684dd09be15dc8158448a2d323ec47e88731136112426d8576a27b143424388f2a22730f466c821f1aed344e3138cf58b661972668c03501552fe65728bf1a27a28924b0c7292225246e48d8cf519a207845f8491b9236076c0f38bf89237305c0ee8d12920f241c4b0818f1235459e46488989cc7157c2b08e62a28316c42da87a097eb45040f581df17e945068a08be8a2cb33a410d8c4ca2c735d48b0cce1041e34c2837c62d20dd457e6ba8c45043633828aec5610cae1e928adc2ab22b3046c1365157800e004c09a5155800a003c09a51538a1e120484c515183be33628a7c015001602aa8a6c1a50e2a0a92627cd411b7a08546274cdb9a56336c1078d6ea29700bc8a4c5b30359451e2db81aaa28b18b473451439c32153275fcebf0ea145060f28ccca27f29b454b8259150544f60c289d8a277381c87f80a4a2731f4c1b75137802e3ca289ac5b3035544ce019813893eb17243a049f38f5627d44f9512989fe05140a4912908b944c62a98576a25f0d2c7d1512d8aa612042bb512b8aa611ec2bb512981a60062893c6e71df13f867f085eaa24b00e426c5123807200f42694e27871242da15bc7a51c4e1e8a0cec199033a0ada890c5290891447e2968448a23b16bc38e403b9de600ec77d511b9df63bcc08d803b807604ca88cc4a50c1a0f9288bc4a51c8d44563b791138e9e3cac3d651118d161f2c3e484ed0e7614e42698efb0b6a3c22887c5d503ad443670a910b02fe22742a483b508b9442e27f814908ba44261fb8018a20f15240bf4eb38a323aca882c51907c9440e2c68610a2031f6477250ff806600dc2694fa3a1b23e8a87ecbfd02a6325a713c7771f52389a87dc2011a5143e60df824c9f473e8c1f3d0d902fa05ec0a483e6a1ef3ca43e550f58182031c00c50f380ea01bc00c50f1806a4282877c7710f1543b604380e0a1d710bc0874f2d8f8e3cb43e450e980f20432873c47511e543963b988f2a1c7151c21950e189de13fc1f150df876a032422e50dd830a284286dc18912fd42de03c90b6a12f3b1c41f9096a1b3058c0a281789f87058c7e142fd82be0c2c3b882fca1af17ac86ac0670ffa22ba7eec4a51fb9434e0b1854ca1a311a41f581a09f9305247e44e0b819605ea17ec25906620bf470550cf8e561ca454350cd868e032c0be50cb89da13bc7855053a0a61d4280bc53b0a720d2c80b90c986961f1a442c5671109431e34586cca18b1dc431f878c9c17050c70550c38b26197240cc0b7103205c2705c3311c1543062aa88e69a9b0cbc1008d4ca17f08141058245217b1dfc3e650bb848a081285cc6470f1920d641a8298a16f183425283e091cf1bc447350b5a16a42dc694821b187142de1078211187942d666c8c33042a334a859c20f042635da858cd7b1896085469b50af8bc23daa1edc50f07b542b6067810c93e71cb44f950ab9e561d42854c7b31daf3b5c2bb43db8a12145c50043d187b60f4428150a78b9617242814b19963211725bcc551098d280e501851116f12c66125845a937b28144de8b18a0ef16a483b50a5831206144c150a3841e34e2835d06b02b523ce4798576a14316cc0d849bd830226f2580c0cd02ed27b64d88b01030227b284fc5710ade0d7284ec6f11f6b1dbc7da87aea137226c2bb50998e9e3afe75f857693eb1ca439589f49107001c104483f907e23fa41ac8831069425e1998e0a85330c2c14c50959c12424e7958ec6a1233b5476348e791ce) (ReplayFast.packedGroup 6 0x143c84c52c38d164af23fac6b70fea113274ec4d31d3a3bea4f5c8c911d9116622c85028ea71784289888b0ea6137c79042df85aa0b7c17489ea85c30b849614b39867a2ce2598c30306cd2cb659886890d162cb2598cb770d322cc2963c55b1dd14b1638a87030b313d3e7a782369bab0e046ea4ec59d8a1842961c5e30e994b062f084b29d070dec74152bf867e3daa812c7ff0ff11d4e4458f950ea640941e452bd8e7a0d3c3e652bb8e7a0d3c84552b9837a07d295bc60d0d9d22060948880a56b169c30850b98ab642e2411c1990082208a907c2ab0b5e483a8c9c6ef0f15031e06381bf2326399c12852b38e2a1c0c77652b1876e1762957c07907c923c62c288f0a55b371c1488cf6a557075c1d985d308c54aa62e981faa54f17540ea52a5a14e18428fbc59106f616541be91f6a03f142480f52a388c61b0c22e5141847607da816c03d205914c62728530873345041cc52a18b0e1634309529f8c861ae294ec07903f54a6e01c90a0a2b7456c15252998b0e16243c050ab8e523f9c2f190aaa52f073c0e880570ba9430e321809d188d2d3628b813d02b5025e04b820c9687162486144119c6e1532206c40d0a46104259dcb3b06720cc45a14b3b969a0cf459d4fd597ce3f5294ac4ed09de0b1a949c37106d20d143f14f9f87aa3e7a79ec5091e794a463c28dfea51f1b6c3c0528d8b0e164c38e4cc997ce470c0aa8cc8a4071dbc9014fa7868a3e9a945c5870b261c6a5f3c15502b22f9a160c2c10592051c13552898e7a1f2a901d2031f8d4a1e274854ca50b15bc71b808b0a9a1dfc1055283837a0932940c6dd24a149fe2d785b109b13f567ea8cb8a4fb0d141b4527b87d611a433a91690f650ec61d883e4a4f3189c103527788d244c293ac7d906e140ee04580a69667030c81d4b2596660ce419f8b2496672d3419a8b32a13b1ca484e5273893a117a938c5af0e3549be16d872b111620ec70482b50dce095c153526d876a118a935c7770f4949a63469267819e117a73dc56d075a39ea932c09104a9036606c8018a0d70dfc260906aa4c7080469c5027a04e07f267fc30919fd26a60c789a899ff067c67f524da49a2392930c3af0bb1497e19b88f2a1731dc485c5027a04e01f292ec3391fd1496e1a28f3ea1730c3485c522d893248b292cc34b019a05ea92bc34b0fc549563b788f2a4a70eb48c0504b8e56412a43fc47b070221fc2bb52518b6e1c72927c45f08c60eb4256524d9daa3f1a925c47b11e5492637984c6a08f0d2489c4b3f86122c2610082fe871f1e9c28c838e90af16dc3d34325863a19b41b386b71192215a18fc325063e2cfa581cb0316122c3a7bfcf7f0ea121ae29290468c771bc431f87888c6f18ec31b886aa48f0b0c3c352458bea1804784524399c642cc69952418416161c0d8523f86f612dc281523da47211a4558523b8ade12d42af87771c0d48e6233847b159d46560c39194985b312c2608c2ca46f161c2c68616a46b35c466e821d1b0947661d891d88f3f44d40d585b70f3d48ce6b88d7b098232926afcd6d06ca35f21b0c36106ca0d8c6b743619abe0d846ae52319bb632f42608dd496130c7c584522f92820062036c931003101ae035800100d91d363a684dd0ea548b63469048a4573b5490b522985560a8c36e826c92a7254c00c495f92be00627f2c0cf09363f92913c7290ee619a47935225860a0d9a911c32106362a1a910c14b069a05f290fc0cf0d32118290ec4a521d1486e2a4817696130c6c1908b08a43306340c8899ca327031c0378104a22b1ca488a50c58ab6431285fc091217d3c7e2868f1e89f70d0427d518b864e464a5aecb5916b92d6e23a8b5a9f1307a48c548d78e5a235a7c2c14502ed0a1e147828694070f6c50144b38a2e3e121f6c7db1f11045e259811686ef0ddc1f643ab86ea0eaa297c5510a5d45ee1fb917a99a3022c66850238296408a809c50b20251b8637085930b1e1a7c37187cc9ca30a847284f5b8a323d6a90bc77306423f9a90ac669223e1ec2884c46108be0ed488452139e3a121c44c88c90d71484639d87371e123b8c3e44e7b896a39ea79cc6ef1e72130a22bc46f07461122049c54d0126115a204c3eb0811483e15582a30dba1c6a906c3072189482e23184a6a4131f74903c70b0f4148163f0837091031bd4440509ba13623ba440c881098d480e47b8ecd0f0d48064328fc6a3ff0d0412a51fd8fae47ee1a4836ea3f31ca487251f78d3a118a8a9c55322a547d64a38185122d47ce30581faa3e3002c00a80a5015604ee251837906fa04ea8f6c49d23d947be1bc837d0ac2195421d51ed86fa0dec833508186f20dec84051eb8a36134a82dc51d20b5460606183f708b92fd63ea90309237460432c86230f8914be283857685f72fd448d42f985f614bc17c46058bf218123c7c5c70c5216623c4c7890a4a1e3a8f4c6410d6942ee04890ba89f706f427d50938a2e424c7c24b8997422efc1168b88a3cf471c8f08e67172b2eac5ca820f1741479600680a4a3c716a43ad8616a3c32eac5ca821d17750e7e01b85b1073d1a0634386810b3146962108e4695ef2bdc8d251df8ada15c48eec005000e039a059c0b31659476e3f08bf8a1b7061486d4a01840a081c00391d093f7022c71549e393c627ec500438382061b3a0ccc199070547660df805aa3af))) (q (q (ReplayFast.packedGroup 6 0x4236328908c9c930bbc724825ca77321c476a88f509be1eb29dbc73505894ed616d8f2090330e8c40c436b868e0daa424c337274a212483853b391ee4ec679993a4a75f4e2c78e53ad868e0da29d5c50d08f642e4710ce2122614ea61a18368a74f0d2c1b453a58ee20c3458453a38cea0fac8b48b6ca7433ab49ccc54b20454c9602c81d2a1831cac860444d889a224a93fcf291c5d46f63298598a32b169c3b14db1866e4c9267ec7310f9533be93f84d91df610bc28c901c996708f42e68e56995f16ac1ce4c8d87fe0f0c1b948cf8d56110c24742958b9a0a4646781d500ae140a13dc3d92731061e13d8187237a264a13dd195142d01fe006800700fd09e613d8291195e0a4c13c8cb284f7323413d8cfd050633b213dc27b052a33ba646cc8d192209f46494caf852232bc1408cbe85230a5c148827f1b6101ee006800700f5097636b825ca73f001c0d641bb855e06ea9cec14b26ee4e6e2a5817ea73316ac30b5139869644e29cbced5200d4d5e396814302be0c243b982591e6905be76a88710cd211340b79356a1db01248764dad82c605da65ec0db244132d665a828b04fe36b265accbd04e632d29cacc21078a37929c9c51d09590fd61fa8462a723003c00980e0a71f04640b3538d8aa2154c56052ff8d36094a75fc50f1d7d1ea637892fe8afb07f40fb804d809a075a0ddce550f5206ec2be825ca71722547669086a713024410253879b2e1d1c6d14c5f8e8e317a9c2c15f02860cc40b8537f8eee1f447565265807e00740758066903f166c2de83c70d5e17aa1c2c59f03320dcc42f8824832f169440f885f070a065a889d11326fd371e1039265041533de317820a84e309c46778db1050a36aa138c27119fa09cc6e3427184e209e467b444d90e23b54226436d86860db29c1c45b08be0ed406e5381809a07bc0405113a702311c10d9112a703087410f8c3ca6ff338c619822122254df62ea9054a6f718bc10348b5892622d29bcc11902654dde39e87cc889b11340d084df1fe94dd627f8176a6631a3499b438582520e1273bce7704154b561e2837296af0aec7094b5381d226cc5a9848b16ad323e65b8cbb0526323a860c50f218126de4db82a6a3b33c2496a46038c0617dc78450878aaa4bba459c70d0a3622ca581c07323b10c7e18f8b029f0b0d248434b798a0e2de2740c507266118c60b18f84812f18c404b4e7f857608ec73f8e8104193f662b48fd8a27712d489d510b828a442a7dfc7d51f7d416639e9058a41b156c90652f5a5ea10d29b9c1bd05814dc636984210d994dbe1f886329e2b146c78a536d853a1b743914f158fba1c2478a500389d6400a9b5c6cb0d8a10da9b4c5f7075e0f729b3c68b17e94d963329336a6c716dc39153618c4e196a9afc5af0e454b7e72792df03614d761be837908754d6e3b7878ca6b3182c0fe4f6589423d929abc7b309be48529aac76f0f614d4e1d9845c91230b5c448526d87de49b29a8c60503f92dee2aa855116f5421e3ec9086a69f19043c6534d8a363bf29a5c60907c14d26008801506f6037422e53478fc20daa924c50f24914d1627f82c8a43f126c90f52538936494a7a0c5551e814d0e1f98098a6834c2438185990e2a4c22836c4b720d94cfe10a8d38a0d30e4c7844b558aaa1e324dbd069054526ce4db89b3091a2d5299ec5e10d6126de2448487136d3af62aa8ebca677195424f8432a6731a243f55337819e4cd624b933387de117a924c551249127be17489eea6631544261532f897612e413652cd87de4b3423152ef8ee219049774f438ada3d0a06cc429083a116a06ac0d501b14cb62f583732657217c456532987de124c82453278e7a0d143e5506787de125483345f38be60f82909c5e124250bfe17f88f6a4f7154c93d53258ee63e3a7c3c5e31f0d4c8e3348aa09da71ddc3e88ed2a643381c0554ff98ac2128403c8ef907121c041f085fb1ff2418298fc37f1f71484690887c6a63b0e5426c531b87de437a17fcf3305fd4c6601085a3032d4c5e08d9315807204e2989c05d03f54c460e1805aa61f0b5417489c6a61b21444144f9d8bc23e727c7c7291f1d4c2e01c81a8a6133fdc983ce0f0f4d0c7e196831ea60b459c35b53038c1a1fa2980c30f14d1487e1d6921e9e8b1c5c7a24f618fa21ddc7b04e29819e1a343da43c9879221067148f2085db210417652ff85c22354766863a87970e8c23383caa5fb014c0ea4b7596ea060c4e552fb8b6216bc779504b8de2412a97cc66d0fe94bde0198134a5eb16c432d4b75830a2dd2829c51705b61cac8294b7583062a9246cc49711b12cae19a8b2a96cb163432d4b5f96be121c2378b7496bf2d9423a8b5ea5e3057c3b892f0a5e7189c70c52f1866a0804186864105fe212c3c652d9862a4b62977c30d0f1922062ac8880a5db12841c48434a5d701d408252e98e0a3fda973c0490031420e2849082a5cb0c1c54950378a2640da971c5e11399035e06b8434a3a300d404591d104113ba63778ee8a5c3128c21b52df8726136296ec7050dc94b6e1f7849708714b663208788a5af01e4087503f88ce40fa96aceed25794b4e0de873d069e0b22765c3651d953cf62ac8f3ca5a3062c57352cf88e21ada966c4f10a993a0e1c485191d0601c41ef52cb8a2617841d184af20a5060e0c1818b13a94b26043810ea133) (ReplayFast.packedGroup 6 0x254a1b5c36b112247d411c83330e5a14443b9893f28aa439c4a487e1125250ec1b74891a3ea08e43d58595002a1644485895912ca50ec065836f04161f8497f436b84721eac2ca859112022474448869b190a1f841b54891923a165400a91f5123250ec065943c84731eac49f85950b22088c33a86a511222494642857118de02bc11c814b289248fc28e892312421146237844c847319d419b8597002e09b448f872d08a223ec41682010b2a0054111820d0472343c69e4c6f8b2a0054111820d0b2e005c2c8801122da09b448f81d718de330c69e8d051a1f0abc6a14cc3844e343a642d1f5123122463d585910b2a088c352893f112246ca641c1851251224633a83371906224409f8930990715c4005801702960d0c91f8dcf026a0554661489192621cb422888f9107622444a3872d08a223f444d83370ee60de41bd851128aa45d4479892b1276119428e860f07b931be6418c85055e31baa30c35d06d133ae138946119d60a02a30c27105120a02a2fc7d719f9517623788f2a8ab251c2aa9454a3e3224c29751efa3e247baa2dc32128ad513ea278916a8b3064c4cd54558aa25152828c13f20a23b1aa2bc7730cd21ec2a2ac3790016005c00a8011245e45fc4a6545386a23d62777c7310faa3bbaa28c2590636369aa27c191128d48fe28d8735247d513609984d8a89709646d554498e6a15c40a5923ea88f150c29e85028cfb14cc29a90a68cf7028c03b810e8af719ec2bd867ca88b157c77948ad8c3a22b29b6c5b726d9510e332924ea883063c4cd543f9492292c1c08a4ea8770eac1a38a511386063c4c5541f9876076c61950ab8c161b325e6c15b024a49ba1d5c3ab068e29421d5c34713860eac1a38a4106960d1c52c834728760c64a0f8a4487570d1c4e1944106960d1ca1f943b21560c6452c82db027e1554287872b0e8615947e3876f11f23e3c479888b102620ec937874f0572049437685bd02b60f1c0f281990082209c41488890bd61a9c23a87e307562f342725441868e42ac52b543fa1560d1c52b834713860d2c1a3837114b214442aa943b068e0c64396876f205e23cc47e889b14aa1f84529913d225a11d45248a4b1e362932855d3c9068e3cdc8558a55068e0d2c52c850f28761cac1a3831913862914529813f05b61dcc7638f8f11f2176c2f0883b149250dc15c50ab9e6e4f24a1d834706960c6452a8a2b0a1e0b645228a5914a61dcc855543b86860d1c5214be5a87632dc0ac8be4a87705540a98c14852315c40658e0b219a50ec2a2816509de1404148858d0ba650f61058252a877032c705824d04aa059476054398ac23d0aa1bc1b3253950d623290e8a86719a49dc54318666507aa17c60b0da9507e396941f1d8d50b619d927aa85705dc2a48efea85323ec439903ea84f17847c7511f874611c4334911f1fe150960ed8d64a7d71c0c9f5503d8e6a40f2a11c5490865508600381b0a83f20fc76fc13f04b23b7aa0ec17902ee032c1ab4f0780663c1c09a4ffb82961cd47fd528986a24a22891d1231c9d4df6730937ca83712ec86954198e6a140aa0bc3f708bd18ce29c86328be31ccc2f88768a0bf1ccc39786d520be1b4aa0ac13f112139d63bc8e7516854b5601192d4a82719fc3195059868a4a243419058a027004400b814f247d20d637a812920260b3441a541185ae341aa07c51b0ed15036398851d0c061da25fbd2ad17ed502e2508438a813342463b82271a514e162b7919d252e150c818481b90364e12a03c1d1233a1cec717540582fa05ec280854b219141b600a801702ce41b2a01c499209150062c78616a49304a492453ffa26a451c3d04daf863636ba15bc55f0eee0ada9c1c5a70d76196a071c175011e4e0c07153fd88463e7a74ac0371d2922be2d5901c833716f42f589a7033522b635585c3088602ec33c8851101506ee08981ba8ffb15748924197915a22bc0cb87fd00d14f5e2de93d6a657164c39145eda65617b29fdc5930cc14fe6068889ca7ef38ec26b4b09860a2c227e9c3a31fa5449601e9124a7eb408c2a5900aa7e7032c91053f19f92140a7e9c6751fa54fbe3b987b0889b11342974fb58dde1ca47da53ed974a2e8c1578b98a7d71de47fb53e9a2ea19d444988711daa3fd67fa8456a7cf032c7d190ff005a04127bcc51b0e223de29f2c71126994f6e30793daa7c71cc474b53e18a9605da77dcf491df54f7e2af854ca59b158496653a3865649ea125d3290496387a976c55308d24e8a741d3dd0a9214ec2508eb325da04649bc80a11d063d229eec5490a7612841c680a30869114619b86750ee611429edc51d07c94f6614d8ef0a5ab167c96a43d387a618529ebc1b9134e17a29eac7290f654f4e2ae838908654f461a980db0f9a151c2a5846309fe05fa724c2771c914aee3ec92baa79f034412090d8a79b014c11e81cea03f1bcc171901ea28738dc3139142a797096416682671b494f263ee8370a5f302d497c495b8306256a9e3c0f101da2f625b2c58516c94f169458fdea7872f7c07b8c28a78310a432f4e9f8c2a184c39a8e9ea16733648598d28a77f03348b6529182ca05da700d2911c014ef6004826ca7770d0c1364def9bde1d1c6f652ad83ce07846674c8f885202a242ecc8f10ba4ab2675c29319d533b613e827085030a0413b828d19d90a0667982811b49)) (q (ReplayFast.packedGroup 6 0x31f46c68d990886311c077837f08024dac00d91c319c6423c71b845f021626ea00dcc471b1a100463e8d99088603bc0848c0f13760f0c70e89b880031b2c0008003988608846b940018d8a1b2c37a80011852086410f8c7118d208ec71b91c318d604245ef80f9000631e49b5885d03c231d2001c5ad0035000636086c50d961a9c0008c490432087c69a8ce51c6e16b48e18c110006361c00dce3b007a1834649839c800703bc04184030b420f0c4004001844621840008c35047630e41098c330b5a470c0f88e3b035a2f64620801b01e621e2000c4430c3a088c2ed83190432087c201808301de00044038805101622b4446837710f6214447b88f90922123c2ba86790af63e542b285790afe16042e085bf0c9215543b7804709ca203402181150006009400e83cc808f2e5c11d8b9c800303bc0418403088602ec05e8001007e011c02188b7100622f445d48038806187433c857b0af216fc401857510ee22f63ff809e900715ac3f788fd100522de5c891c316fd200e2018fc50c9222dc401809e8aeb15d424848ad8c3a2014405888d10a219e42bd85790b7e3f143244861888618742e189ad0cf222f44308c8d01de22b2646c1d9283e16b48e18e3b035a2f64620801b1919324e723855d087121e61ff8878935b170c506930d0cf1233e5068827101202ea42ec3c3080226b430689b88deb0904143c2870dea30e410b8c3c8deb088410c8d28850f311c69982151aed038e22d80e3050d11562c285870d390a36143845a81bb004400a80dc850f15b427884550a990a1642e8285050e32441468cbe85032bc437a8adc84e3233c1408270919f33b4675428590ba0a1c1428289192522b602288ac90f332341e1886110f2233a456c231010622b291fc7e90fce1d6c3d34e858e723a12913c11b026948665528ff3a43227540c9897e985b30b46204ed78aaa143c76b8ff2870b008c1c2433186624d5a79cc5591e7119ee250867aa1831dfca094c8d8b42323243fc2cf218116962a9887e8053169401451f78c424e0a8f7c02f270147b612186a2a20b0df488251eba3ee01b2459c55d1165475e8f6806ca30b08f472b858d230941a61bc9068a36715849a0516b8ac24c228b4c13f24dd41ae285906a871f157c1c74f398a123ce288cc55d25bd1216242929ea043145c81051158ac24cea882d34900d9439e03c91189e7701bc79d4b39865a2ce2014c029070d398684f81d700ae3982391c5850b1e1ccc2fc940f0e45432e015904ca11f087c1088d32a0af00ac04591d6a0a70d5ca1d835c856700dc1cf842f220a415a124c249056526c64d1818f15cd267e57189d7031e267a4c1c9b120a6260a836ca69138a414e0c7898c995b32b46d14e1b81964e22685c6ab1501341e6858e1b1a0e342e6858c0503ca3592685c1e303c230320efcd0b03be335c0f18ce09a17333468381e91a15077e0ef9424a02f161c9954ff5800e005404883e69cb706ac0d485871cb53ebe9c4820502ca05ea7c0c72d22793aee4c489c1031e28e26d8cc35189208c46144d439a1a36641188c7c9a7b032c12a4d0f96ea285c4df8191144134162c48fae99871f448474c858d324f42637c6ef22292c2677982a109a525ee14d829d09b1137e33a832b0f651376234855309ba137c2bb902b11e925ce0f48be892a301742ed8f808f5b154c1f5916927721eb444984dd0aed24fe35f86bd1b2124ae2a983eb0ede45aa48fc72d123d01b60368932923f19a47fa491d8bca3e0211cc55d23d501b611c806d1295246623a891c80db251c49f836b00da252448c894d08ea247a48cc4750a1e254444985770a5e153c29189411232253c91383a3125624ea4a8ced512a2253c4b3d139236924662b7891892a31dcc802406d80da251a48cd139123124ae28c855f06f2002c00b84d312a23bca036c06d0aa6155449e91ef129901b648b836b127e01b40c7890282771ca44b9406d922e002c00b8015002204ec393872b0e5201b44a783450fb21f1c2a59023190504ee48b837912f624ec85b892b05d604ec49691b5094a143c1bc800b002e0dec00a801112ce4fcc8668b0900da13bc4a7833307ba176c7c7413b922e0de44bd893b216e24ac17584a50a1e0dec8da8b09129e25cc6d8833708d2176c49e83dd027614644a68fb512812c26252837906fa0dec3ec834b202e432ca0283df07ba03fc2ed84351d7e11a449e497b92f6253c3ec81851dca24a24bdc46f0746143c0058017002a00443b9818512f623cc494892d06664fcc036497b8e521dcc4b986750a463c9a4b9c50f0ee6497a4b3c7730ee2253c89c894c92cb25cc377897a92c706d4680490785f6241a487c193121d25760a592d292b311d49c5917092a704fc82949518e2e04ca493c191124d24160c581931209249618e8b0892470d4c06582529243062c4ae491f8a1e155448ed38b0aed24663bb906c92170d449ce490186a2052c0be489186a23ab40a5939a90ff141c43f4239928e245c0c78239129e0dac48b89471dce320a1d5c7d70016005c1d58ebb02650eae39887d70ade0de428d84d30a721f1c864834520250daea2789388473513c49c836b112247d411c893f0756240c0058017002a0044494806d0ae24fcc0a5916d12ce48fc05784750cd211344b143ab8016005c00a801112064d1c1d589510682) (ReplayFast.packedGroup 6 0xc460e282c88617001c7f7417186f601b48eb80dd0d12118a016c02d02e2272214cc189132105c63be830b04ce221c14c8171005a27544e3825910fe27643eb8d5a861705c4016834506163cfc4eb430b805a27540b883450532221c2a388ad0aaa517c4ec850f1e8223bc44d85771e3a119423a89cd20922742160cecd21710a6601689c482e300b418889ca805b05c44438311005a2a24185877d0a96343c81193cb14e900b60b8877d005a2a4c160826705310bf616686f4853329fc16682591aa500b601687d7053206147728a1485330a64160c02d068a1f5c1b74299858205c4443802d05323b9c0164299853220d40c28a1285331f5c398877d05320eac28d81851446223c3b442c1805a05c43eb82c1110e1db41858511110206141c9851b0756155417e86e70f1623bc44d8f1d0aee44b423a85b51432287450d8603071222d22dac7d70e6215bc1a588b719f90e4e3be854b149e287c811834b04ce29f412c8ece85fb1f5c3988eb685c3063c4c842c1a3fa00b214cc185143d05c6016831114be1f5c8fd8a6921ba15bc016831114be1f5c398892f02e20d2c67e88b7026e1df43bf87770a96408c520892f14ba099c52d82d7065e28b46628db70c0a055c15787631846347c391804c82e300b41888a5f0fae3a2c508834b1ba63a2c5088a5d02e22904197939914b505c67458a110622297c2a58e0b20d900b60168a69005a221c3be817115ca2a4c37882e305324e64133944b14fd0a6614c802d02e22b9454988870a961db4160902314fd0b0618582e30a2e04fc12c872b065e239c2938f3485331df43bb871d0b5e16a4443802d053205c457285170de229449cc8a7f05822b8c1c9904a85831f648634171853200b4443877d0eee2b945108a9305c604f417e830b14fe0b0438e92510b5216bc0b88ae305c20cd452890631472178c17186f10e9a0e4e46a8ecd25b10bc60c0899c85c30d144308dcb1b9a1aa46e741719526057c3ec92bb264e29443448335159e02dc0b893b1102d0b061788299005a221c5498ae514420bf453f83450e7a04f417186f10efa0b0409282e115c64aec52883351ba10b8654982fd14fe0c2c17186f11ba20cd452882e126e628e2170c2e30de20b843d488dd1586205477c8b4d00c62ad2160c88715262b9417e8a7f068a1cf418586f10efa1ddc29c8e9d09b2146455a839315c617843a688d51d9a18ec56190691ba20cd41608a5087270d140af89470fb2444482c932714a20e4c3328689066a2b0c567923910310bc6016888715262b9418585170eda220456c4299805a0c44552428182522a8a016c8870622152c0168aa91512297c43f8a752046343a016c02d030a4e9c508402d85021444443877d0eee152c2a3853905320b8c0c28833111a0d2c178817921b21c742da85a90b5e13bc74e813321fe00b421d90e11e7e1bc44678a73152a2a343959152919f21fc7a08a8114f229dc47584810ea52236509887f142920ce44386f10aaa1dfc3bb854b0a8e408c50a8f4111de23ac44d888b0aee1d34232925b144617848968a19111a286a14cc54b05320b344198a8285330a642a58833a0462fe214cc887152e0c2c14085550efa1ddc2a5876d0a722a0c0c28a2506960bc4373817909de3a740928299106623ac3c542f18a9614e40bc90d909de00ea140c8870efa1ddc09b871f119e099c17889bb150644fc14082cd1b5526ee37882e3135a36ac53e825915210bc63be82670eee1c7c443876d14ba29b45338a5b0e560b6c37788a31bb636ac3dd82f11ba1233e2a588cf030a408c50848cf910e152c467818520462852467c5110a961db41858881030a408c50f48878eee276c46788869373061451349ad85c604a43798cba919f2b9c3bb854b030a408c5134887910e1ddc54c8a8504b2276c3be8267119e0c44555854b15ce061451389ad0f721f6457689b102f6382c0668a5715aa0cbc3368db4917b4bec45e49ad8eee233c188836f1555233e3bb89db06222aac1a5919e917b1b3445dc5ab0b523bca45bc54b0a72146c75b87690b8e22a2456c7b906dd22369e98fdf1df1221e3bb8a6e86230c444e2831110f7064453445e98b3618742f488870ced21e62ea8e60900f060c510431186be343c1888a93100706444e443118efa152c8118267100e0c44401819110f236bc4e348798a96408c3dd8db304b2271a401c77d0a96408c1338807100629fa160c1cb058121de09489d490c31f0c3dc8dde90bb34241188d7890a34bd432f48078eee201c3be8a9910a2099c54282cb0de921469cc877725a2289a406c1e51ae9202e0a580cb02fd201e1818a98900b4df4164480385960c1c37ac2591b4919e60068e6c8c9309049c445c1847a4e222dfd20f0f2e0aaa2d0c551213116062a084b50a6a40b472183d5087115fe25c84b70c4e16cc2cc457b89e613d411f8243059115e631085af0f2e196a2bac1ef1d5512461868af0891f12d425d8134879b12d427884e707c60f94211902c870b12d425d931486ef0f141c243738c421a7a109c0790151045601584b70976021c97340bd971e055c5c140479716055c5c0404389ce4a1a00dc3731c2e123a000c2230d961b1436086f50002311c6cc8d8d18fa020c07784430036361488991c31c76303c0ec81f1007e233c686401b8d821b1436586f50002)))) (q (q (q (ReplayFast.packedGroup 6 0x2b3433291b7029642ca8cfd1391b5544fe12f90f286db2a444e9836d15b22d7c56086f5227e29f40c28a1f233e061450f8783274e1f8a89fcadd13a644fc3ec818515c2287c3949441236f2d7c56093bf27e62b34527833724f544fe5af8ac10dea2b6c186839286db2b6437a89d315222d7c560913f15b60db453e8185143e467e85c8ac111ca23bc76a889b1d8e49dc0c78ae1159a3e644cd513f96be2b0489688931daa0db453e81851d8e287c9d38ae086db06141b68a1ea147052c16490a302fd44ce3568d74a1af50ec1b445b58b6a48425afc3fb16be2b62863d37b206142163f183709fa72b8492e8adc96bf2b045af8a909797216c9124b5f93a636ac8638b5f14fa3f4c5e58adb128244e41a58adf0aaa408c56e82db0e56063c4cd912f210a3afc243847515662b349ee9258a10b25042f090d71565408e89c8adf0aaa25043eb8731219250348114b5f96be44ca811d3af15652d7e6d58bcb15b63f4c7928adf1282052c89f912f204643348b693bf27ba293c0578acd16be2acc33683a3210a45c289fc99b031e274a7e9c9d3288244fc8638dab02962b843b98bcb15b625041a190cd22da4efc7d18179149e02bc56693dd066e11d47e98ab2a27f14445708bcb15b629f48db8ec7032223dc5518ecd031e266c8cf8add279244fa8cfcec711f220ec445813f0e5a0b6c84993b51f0e0ae42ed8ab3286e28da89fd08715bd44ce5518f0b8322274a5e5c9d3218e274c5e58185143e052c8998ae10e7a1f64785513397963cdc56f89d3030a287c2aa913315ba1ca4a20834312824fcc9df90d7149e2b349f48ab2a2672f2c4e98d4d830a287c1a193469797274c53e8dab179651043ec834b22663ebc6a68a4e979729f479b8adf240a2b7439582db027e14443b885551282159457091b7205e424c0c788f311f223f44cd888b10760ae40d98bcb146e505481b8a4f227e2aca5e5c5db253a07dc5598e4307820efc5e587eea2cb14e42a384348063058c0188018a2a703fc85a4e71868e39c289fc34721ad44ce251933100da3e8c0658fec90974bbc42593a4a0fb1f8483e5123805a2fd2888c601248a3b8c9bb51078c9a46f287fc46300d942be24390aea1ef127c95b50dd8e621f327c1c0a11f05435e33d8fa2a18f064455150c586961f1a859c0db220e493a851c5d304923bac4304fbf8faa3efc3e3509b84020be2420c47105d6210448e508f848e395a834c3431f45406e15e82bf26f93c9e7238b088e834df42ea87408a533c9c294901aa0b30ce4a2b491d8a2a018c48e505584d209e2825c4d90a3d0a0614089ca9fdf1c1c3d04f69819a36dc24e8f691fdb0434015810a9f8b36dc879810c9f6f437c1f78e9a9ad7328c6b582831aa53e6634487b5819a127422f87b50a924dd27b4c0cd0032442c90d90de9e7f36d48994f358e563afa767cd2f19be083c6b94ec38b12500274ed0a11c9e1e8274dc005001a02aa749c0410b7a435a745cc07041e2ff2736c4eb09da17626b6d3871ad936de1be8db69c4335c462082151a593876340824e9c2f33a460981e71ad9376e6be90a319d1374e1bd837d08b601b2669d0b31ba6338c10b8cd29ba742cc10e92429677357461d82211acd2c6e0458e67161b33dc3d24b0796762c1c5868333163536ce0458db29ba302440854dcf8d0239ca6e6d27926f61e926e5cd5d1a4e083c66b47018abe1de438087a29b6f0dec6ad806c99e345946be46818d1a01b43404b2599e22c9457f833716352e865d58b87042a2e826dac013001202aa6d9c02b015536be25a93de9b57274c50f818515b1369601781049b0f33f45144d5b893a11726a2ccc5142134fea0389629a7700bc8504d1f8116475267ec18513b933e62438ebe99e32c945864ced814a4134044817a81a303441f34ceba77e01b47d14cd5a7e60a4406592ea998b06144e2440d88fa0e0420642ff8e5a0bfa65fc0cd24e532ee1029389196b02540bb42ff8ee6080419b82ff20e132762878576993738dc21d4c998abe136264acc95193635141418d3a992b325464e82751a7d325614782771931324e10382050b0e5082646d1231de508466748d390422313263ac6210d763a6a1d5c00902423a4a19fccb50756325213fc33f148909ce63a8273194609fc6a94273851609cc6504c7599ae33546454c6b802600240524c358b6e394a056c0ad040930ce19b8339141d308e5728a7f14a228847fd8a38982316147f6411d801e047482a4b9d8e7a052c1648b97a7ea09240be4b918efa1b643e64b8381a621d25c0c48d21351f1e398802d0f8d2dfe2ae851b1de52d366b281e719c10e6e18690ee820f0e6c26b40318a9214ec0518497019a10d40188106948303340854a0387de3e624ddc4811d85238e03c88e292c31ca4287909911d714944b048e79ed21ac2467c2cb28a122de09b9227054922b68238206911b381c75448878cae10ea440c51d0e621f547db48618c0a1d8a070c09101c120d64ea848113ad20ce4eb89c30cda2742411ca9f158606444e748198b0a46fa3d4c1e504521ea240bc6fb0dc920562b084388f530074411478b823a053a3a6c2630dc91c8e28d85028e3b158421a46f594060f6c283850b140d18ee1a483688c071df43bf8eed21ed16d63be877f1dc643da1d5ccf904ea33c21c9c4811c4243121b7c2671b65) (ReplayFast.packedGroup 6 0x340e117822b1a05321e6438d17044e351a8a8d151199d4e6e9cd8cfb17da07b4679539ba736079c0f48c1ea737370c0f58c1497c303b407b8be0839f07440e78585000a06b268dd37b0f891c8e25a8722999f346c66781e91a214e6651f8a57036a2a129cacae715564e2e0c889daa70f06d4540538381e631da9c0c00d000e02029bac6fd1d6d4dce97c8aaaa6d31e0494792990dc60a9c72952658ae24fc287fcfc902fd1b7e36f944697a71b8c13645c390da0b1a0dcc5c30371037e01a803d0875015604880df17a601525eac59304152f4e02880de971f2f545e984c1171d40961bd90fe934f4904678481f803a020c9329025013d06660cc89a7103d4d9e0488e40a6af459c89653498d7e40a28c6c6a923194d0604180ef10030f04200859f100140762d8901ca67708044e15323948e08045445223a6462ab2193d33b24462a6c1938a72a6772a24556833314e90c8e99d8323148a0c6c521533b9512291c1978a74a6134c2499ad335063a0cac54d5335948a0c8452c532ba72a37b2191c31d064629ca993d30d0cd219ac5264b6b93aa2d86a188a6896b72d6c5b0847d16d54c9619a8a58a5c74b8c4ec531d944628942f08a18a62b0e04545530d95de29643368ad6a613291c544833715594bfe1b892fb9abe2a9297ccaa90dde2a8a513c55b26b5268e4e1866b13b906064d18a270302276a732c0971cc94bd62cd93d6a5d716242c9865aa5cf18bc3c052df9fea3902920ce671bb546c667b8cd2a237022c9204feb80563fac0524b71a2362bb43218b70a23719043238b6e9edb16249fd4a0ba39e376a4ffc33b205d27f62f18f6c828f051c505864713f9051e320864313fd00ee88d803b028e4eda126d1b104994b4e68482251a5140f63f0903c8e031dbc3b88b508a5311c428a872d0cd20e8c294436f8e020dba71ad0d91c690c4639f8310843f087c6ce4e7b90da39ea968c72b05aa1d4283dc02d25853e1e9c7854c9e571ca483d8f2b1f0d19de03680cd1b6e47aa0dcc1b9261a19da967c5e716cd4b363a38d74a27702a42ae913a856306d415852c99dfa391a467c265119d44fe0a58ed9227d4aee098855d2639442623885e1221127be16a89ee9c3b070470e511f85ce0d9a7e9c4790bc23f4a884c6690d6e230c4388ed5223d1eb623487aca197374c8844e3d814238f25cec3511739221e2b0888685230d1c1484ee98ab23ba20ddc27503753ed62848fb4903f079440f50bf8c9242fa453c37b114d25063eb8940902f1cbc40b480b81fe432a1a6c34d101515e635e8578a5030a749404aa386da2a8a95bc03727f9330e341867f0d1201b42cc41978eee330a013c027032d0a469f98290837707840dd4e759cea1e8294fc56d2599407e094901ea50f0064069889ca4ff0d4c30144df8cea50a426f48bb9176184271ec4a31c79112e1f5844a914f162c2cb88a6a2230d4488849238d16248a796cf090f990ade3e882b69dc70dec1be90fe8c07180c796470d8faa1cc438687110dfa3b8c8914107a69a041a93dc02d26cd070e0a681c3058d3f3603c88c09e1b01b424e8dd28e1b146c38685fd0ec1112e233844a918b19b4967452d8d623f34462852d1e1949ce77692bca4df3bac81c4efb8a361c4477d43918722135a934c4751b21201639a851b096a3a644024b6d8cea50a45b6525f8cea13749d1525d88ba01b2458ceb51161408e31f90229ef7146c3848f7aa4b31cd475c525189424da287acef90c2941d6726865a9ffb13bc0bb4e2380da43d2453c68106fa41d403644518cea1142338c125054d19be3378671114d0b1611d81f483930d3416282c904be07249fc4dad820a388c03a90f31f9236b277bc5611ded0e2e21b843907163ff2921c5030baa4c9291ccf0f0ecd3d463448f50a44b15843bb915d0f4a1e8c32792b324fd44fe162913f03f9486e9cf8208a4230d4c8fe90d900da03428fec353190a036c280817c8f971cf41a887ca9f9705d472647cb8f963f2c3e64f0198ee3c04694485d90ba31da8fdc35304a546fe27a8e06996b1a8c85d8cb4882f105c213854ca37b334c837911282e30df40b851b78faa0d449448fbf0d1201b2862c58f21893bb634c806d1dd9467e7849030a2ef079c66c51218a7605da864ce731a4d43162c9869ea167033499a50a38e621c3c37f8eed0f9a09540e08f0891b3033446c5091819a05f248ec4711239024e2b18092a0cb19b422b502389021ad2802c0c500b53f2e3bb87ea9e43159c39582db0bc211c479083a311a6254c438912080bf145c02f8fca9fa70e8c97c47398e720b126a6d2c902192d7e24e926895bf3b2480349418e62419248dc73122ee246a495c72d285912a692784a886db0db449593c915bd24ae56c89d30a222a441b68b5f158236ac4958a7d240a2b6c896902311264244570492b9b562b644e9851115220db41a189411fa62b849a3892a92832b642888941200a2b846a6892b8686052c56c8b5f15822b6c240863f225a24ac4498899159a3b5446493bf200e293c06d817f0a92510c35a50058686052c9db82610e6a1f5c86493270a961dfc8514fd38fae43127d3c5370a8e1e8a50fc02d1f4d0db6548836d143e3cdc56f4a1f95b20db437a8b5f15822b7c56e8adb225a224c76a919f1fa62b8450f87730e523b1c7f49007200a3fc453e8319149e)) (q (ReplayFast.packedGroup 6 0x282695d8185140b120450d49f1940a282479589f09d5f117422f83b31d5d477603b8105021e126c8ee46f394d227545748ae50a161bca637c9d7139a268c982450b94a219ac57145098a1231ba263c50b098d26c64d889daa48f271c4e189d913ae0ceca0950218e524082841c7290ede1bbc9239082a05f06144e1483fa82a0cec41f902e944b505419d883b11f23f1a0c4cae51342062451250db88ea12344cc42f1a5aa436c17889d4a7ef4f4c57152d5a5aa28829dac26904e14b2639a93b505911a061558681054d321e14d92c909ad1f1e03680cf190d1a0614d93f684c31a04382826111a23dd21a2c3450f8d287e3ec8a1ea85b0304085403b8a3600eaa15c20719a54c1e2b09306990f162c64354298fa60dc2a12c7d706e139163f58d7c917b391445e53059e3a121c2f29304a8470334a155167a2ce3e72a10c34701a14ebe0d490b4a6eb1aa46c74b1b9bb62c6c67847c78fae1f1a988c56111b213c47a15251806a334a91cc70b0ef21dec8ad8605034a48e2750c7770f9e40cc3d18ea10ec5443638b8c991c760aaa885d2791e891ce6130873898a7314c3a38c649bdf37bc6e450cd9c7625ea796c347219a4ebc705423f838208fc7964fad88d650ca379c2e30de5333e0f88cce9bd31f446f4481f81d6207a08ec53f0239122e2dd848a88cf44648854161a232443208bc161022d1026233840896bb0b6c7d64b5996b22d7260ec0e9183946362cd918ca32f0534988505f8a3a49427dbcfb71a912e5e1a88b96872f1c4c1cb4c73847a31ca397c72f26e913ee27d8af6a03b10bc80e48178ef2205a749d19723cd0e2e9ae838a8757004c1d54879a13e21e2071c0e308bd1d5e3ab905e8bd30794749411d89760472245c6a90bd1017e245805e99d70d0c675541fa16a390488942b185b20ac2795c33b1e55504e2878f2a91d719ac4754c6d8c1e31b25cbc14b172d503e4ce818d13a950362b08e3724f25032018c3ef092e437c7a18165006150361038205239e025421d8587000e36bc1ce54058a0e14444e94397872e3262a00c68d0f694f7e3b993dea7fb39cc69c4cf98bc233e2876c2d521d94b6e1f7849725b6437c7c153fb82be2122520c49d148149662168e94843f1f8492c4211842249e4674821f18994fc635286cea7cf174c3694afb93ba063c4d2425b86422bea08bc25b022d1ace32086b2a7bf11944794f11939e270c4e68f1113a14f6e0c889dc85c30b844e453d3a576275a7aec2eb1eb94f462f19092924b149c2928924a79711d450e53c78322275a41ac835139d4f0e0c889d8a77f329c6c284c11b354ee683c889ca76b12d428d9242a7631f040bd53af8a7613bc9f353a58faa4e8e73990c6a73f018c54e433582be0cd29cec7110a3622e27fbc6ff1fed4e0e3208d32a61b436c96ac9bf031e261a965c9c9030a285295dc18514454ab64dc89daa4db06142bb8a23090e286292ec7d52071488e04b8438a4331b3c3e086d4a3cb30744c9508b900e2a9268dce731976140468d49198aaa246214cca1505322a4a5c0c5551702421a66ac6e70dde4aec1b64391826214641c84335866a4e9245ec0cd11b213fc0be46038fb21a2c7c283492116180c29c88bc8aaf028c66a44098702155c20442cba3ca271416589c689ab049426a8280a3cb0b4c16e8a5a9bb31dbc3b98a9888130e8c20442c38dde156484182c321dd2c1683a8dd8863f0c7c582501f8bca270259ed223154d2c563208647162923ae3d887b30ede1dcc3968b3c8de7145c394901f0de623aa8c8c5e114ed3d1e2898f46a0a315a4828491d9f0610da433c5e510ce2472881c3a108912d069e393c295f70ce419b8afa9673161c8814b05960a46445a04b0596722c1273dd2531cf5462e2b392ca81a343640684b05a3162c128cacb7514453eb63958faca32719a44e850ed90aa4b42513c8f71d9a289a07cc0f9185141562ac919294ab2954579867515a53ea6004803320a92d6e60d8b5a96ef16145bb48bd89da22f26f3c17d030d2dde2c6866096df189c2d9921a96cf03fc8764b5d96ba2d9c5b7846716ed3786017810e983b3fcc7d489ca96b7379c60e83c51bc12d665ac8b5aa0ff41fc61e5151813a30f288cc37b06fa497283fcc7701de35ca821c66b26194096006907ea01f169c3058e5ca0070d041034f2f81163cba7d4c18f243131666178c550982316273acc07187a03e46b946fb8df639d274fce0f0151397e2d791949bd33ea47174ccf8b5a333c8e44de39aea35740f68c069a3334646034ccf8b9a466402c8cce887b16142c3843d03a5352600291e48c3b202c0fd41b9846218740dc4c6b806a31ac09991189a8f022c71c4c2b9856301a68cd3831ae530ae0788c768bdb0f142f692d485db1ddc7aa404f8102012e025804e83770abc0dd82ec97c314eca114bdb97c230ac0788bda910706ac0d485871105345e28d851d1c85344629c900e9a0714ec8214cfb86a6061a679c54b02f5333e02b8e9e979312ac93684ac93cb16b472f4985930a06244f240bd817a2f22643c59706fa3bb48124bf79a3235241148de883bb456c13341db83b62fdc68841db83b607749568cf283b72fb40ed8c1498e7014c0704c6da0064f6a60fcccf22a2370c0ed8cfa9837307c6f183c7183508961128c86983f0f041e18c1e844b340c636822518e5) (ReplayFast.packedGroup 6 0x2c2c1948b4496172c3c1958b0a9db72d4408242e385c61bc44514e658a1e47e243ece6510f9130e23286ef095e3cf42618151077a3f62750c8931ccb3b549004e358e163a82713d16916ba12cc09281b30bb64c4c0ad4d45a23e3d9c1584d2d8aaa495267fd3390fc933f63958f1e999f2b8c3218ac298df0c241878a88902b02841f9881496972d2c6c58d930d5636525a5cb4b0d5e1ab46cc4b4ba6ea363259fc1c52529268e10a88b5992e13046964835a71e3a4205bd37b221500ee01d8f25016e4ea46c340b7816e4ea496540b7a75202dc8d6919a816f080411193a9007602dc5fc8f370fba4f4c33593fd1b4102de41a836d066e3fa447e889b11f6232441688f71e66143c10082230ee64ea405b803b1e4a0bc479b93d30cd609fc8968f9d046a02bc0d991eb116a149c2b98b3f06023dac35a8d4504ae176c31a8717054e07ec94e8f451f2e04bc03790f3155e151c9bd8f83013122d619b8fe911fa226c287813b286a22d241ac3371fd223f444d87290a1e1dcc9d480b700761544297846505e23cdc9e9827f227a02bc87488b484ff19ac1009007066e3d3a05bd3a900763c9479b91ad2596361c271827f016e2fe43ee8f1506da50142a888351f1a14745a58c6e906b138c9ff8cff1a8902de6c3877327a6143c2f18fe71f1e23ec175882d119226fc4e1933b134620d411b8f9d015e02dc4e68e1f168d2fc61a08a009693157c25a90b519a62e5405087970f2610747c38cee80774ea401d92ac943f08846ce4a0f826e0a12476c2151a55212e87e8fd5042e2f9201dd3a924fa00ec1b6884b17e21bbc9658d8706d21dc418687290632422475e484ba40a4f4c32092cb1b0e46b4186908710962d2447248d1a6522a3a17ccb5104a5098635e837080774ea450f88ed00761554986925b17e2143c6678cfd034a068c1308d871f8e1dbc39492cb11ee23cc8d6830d1e663b3475e935b21721b9c31a82f9030a0cd44e142f988ca24a45078a1b040215747138e3d05f22864102825708de0a1c1538a1d1f6e3d22130d25b0632321c0de88d104c2095412f8b5099fb333c476930d24b600ec5f8850f0aaa4b2c6c384e306d246b43b8830d0e520c6450087af11e623dc2328ecd21721e3431a8287239647342c285871bc61b3c2ba80ff0d4a50248be8a4a999f23b492d803b17e215544328d871f8e4b2c47b91ad061a3b349ad8635198b444c646d1cf19a5321e13f8a29264a2a6a3d6c76f0f59287e9d48a1e98d731ac0544a1f91da287c01d8bf11b0e0da418c8f411d1930ce0d491351cb62e0601a828694230c541868a5c941702447324a099d6a128c97086d50c02394a4f5c29d190d261e66991130116473c1058cf70d224af2477ce3b161123b601d8783252522fe50c8185139922d693689cc8fe74494a2646b38b5a38c210fceb519190846320921280771cd401d87e11d6e087c28d903d228e41f45058210868b144428689cc80770d141a1814b276e1fcc71a83431db600ea1a2c7f3068a46b43f9851b0aaa22fc37389871446284451489bf141e4b64288866b11de23b444d88c91e3249b43598a0908ea176c1c488b51439261e9e98641198a0c544258cfc917f46b43f9851b0e6a15543b385db117e288c5088a29141e190418a866b26b627ac35948bfa7a646b43f98641198a0c546c3884b8aaa4d6c4728ed5117e40ba402c8b321e91fce28d8735096a1c449ce87f30ae20d0c0a59449276e0b24281825f00b2212c9648ccf100a0aac09892869097146ca24814b0e221cd47fd81c902621a023f9c7111ef21cd42aa93d30fe646b46c38185259609fc4e1815f10951fce2aa93d3137e24a450a8511210e2e0448c88ef130e2d1c44d87f324d909fe619827f14294276549833928c53d062878f41213a0b8c4e4524b950629dc53c850f219e492a9cbd413065e29ca99ec1c703e928b678e912d155d24be2878a7114ba296c4978a6b138a1dcc9e88ec706660b6ca138a2d11fa29847fc889b225a298a923d4311529449ea258a14906b143c39487ab139e20d44d1855321513cae92381851e553e062aa8a9b152a29cc545876f0e5a0cbc89e4f198a2245ba5b0ca9509022a3251fca8513b628fc9cc9410879f2d844ea406380c60f3a73dc38909423f32711c009002e046c2e14b51819e388a5a7c9d7138e3e044e64b4ba4da06144498a2316934e5c5074b4793a2061450e4b27969e2d445a48b27168e2d2c3808b6c8fe70e4473d45f9890e4cf2133c5f903f502ce3f98f1904cd02c605880b29ebb150c29e90a71f3526f628b8f5c9357449c50c4985937a26140c289aaa8c70b8c84e545787fe480a52cca5915313996732820ca8ab29cc16d8a96a8a31abc6ba4ef184e23bc4142544f938a296c16d8a6c876301cc1d84f41a49a3d02a20ca87153651045384b6b96d62a4a5b0ca7f15d22d845494f578556046c152427f867209fa795ca0f1446284c7958a28940f3d5c89849f18a863e6c2e8926493cf279c4f88a069357063c4d5544b830a50c451454438a263e3a95dd2bb1471510643f8af2a87b144428b8ae4a86f361c574543395f62ba296ad2d515c920fe52289c9153620fc5395413865e290c19b8a86a5ab063c4ec4a5995ea2a14537943113b50cbe52c832f06762a6a52cca450666296295dcae915ce29fc528883f13a9))) (q (q (ReplayFast.packedGroup 6 0xc2629c90e2859f002c83c42b5a26a2e040d441b38632271c4ee89c9138a3b1c167833104b20c2447b89bf1e66426ca1d418d9e6e157c01d8369031a06cc6358e53186a3ad410f892f0b0a16b43f98c9909de003c08c8185224e0d1c0bb81d70c3906ce79b8369031a0b6c0d98d87153650ec1a38201239e349a0d9c3190a1e00d438b93c9056a146477c9445015233447ed8079021a11941ea929d03660c9c5038b5c864f061450d8a8d042250ea15ac185056a285498e9092856b0c64a1d8347239e084454a90af1515084616d82011a4d063600583190a1e00ec5408a73150e3fa40c288fb11fa284c464889b2876063c896866b131e29e47ce8ff914ed060e8ad8f75277a06b206dc74300da04fc16d872b0a2e06449e98aa722722bbc1998ec7212e424c84a88f914d61b9c409883b16ba0ad412b80db0ce2056a06dc1b30bb601740f281fb147501b69e9800b00762a045758aed10fe29ac3b8830d0e56275c16d88a3133e01b466a912f0fc63722036caed0cbe2b143238dc4802f468486b8a22802b2a0c54b8ec715e5004691481ad0b121c5457c400b80160dac4a391f5125212dc00a400b86d6251c01d871d0b2a162c498800b0022198448b82db16750056481818f122d0046008806d06f20df42ca858b002d002e036800b06f600548a780a511b224ca00bc55d165100460c68939002224b42c8894700da0dec71488a712090046193818d128e036c2c88017002236da06dc5910422251c03680db030625540c98909019a36da06dc591128e1254036837d01b63c34a01833f0dde516219fc9470cee143c6e984650aee225476692c712d216944b640db8b2201b4344818d064e036c67f8665092a251c33b85970b161c6c1bc833f129e37e476b832b28ad16464a384950a1e08442c886650f8e24f44a48907a6ae408a3e3c947064e249a2c8c947064e063477185910022005e0c98910802301b40058017002a00440668b7512bd16467718dd301b6063419387eb0b1608442ca8659092a165c38d806d0b221f1c066849b0c22256c5ba8e050dde255a3e3c0db064e06344a38677092a1fac2c582110b2a19642cb871b28b2143c6e984650aee225476686ef1dd2380c4b5863f0326243224ac211128e036c193897512fa25c4283849512f244b444a8ecd241a25ba24ac94701b6243c06d806d1b6e033449042118e3a01b410884951ba61994591892d06f6419c4a38677031a0c9c0058017002a004449c833f129a48bc4a7872906563b2c284471d81b6252a33bc3270aa215544bb421184220cfe19380db0016005c00a8011129a252c377922e8423036c0c683270fd6036c19385970b161c6c6d1418d928e241c0c682110c822522108c595064e036c0c6858b0cb6165c38d8d9b0422165400a832701b606342c5865b0cee1f8c3e38209125a241c2c88011067e4a4c9c181d71a1a0da411487c11b3119de2ca801504162c3a19fc32701b625944bc42118b2a162c193818d0cb6241c0058015067e02942aa80db00da0de421b849312962524108893a867f063400a800b014e16542c583270cb60cfa24cc7471b350636483858b064e01b40058595002e0dec00a80110cee0634833871c831b162c193806d00160df42ca801512ce48b41048499014e063224cc06d06fa259ca018665202a126406d83790016253c4a5904d12063b5c21b80fb0d7a31324b3c93b00760db44a78903145a24c233bc06d06f6475c71486771267320c48b4907864e253238ec0a70cc2241a193d1b512ce0c9c1b6894f096e002c00a80a5128e00ec498890312660de41be846509061c7449e44b780da002c2ca801706f600542c5801111b23cdc25b4a2d891224ce29788931daa3b1c4994327928e259c06d806d0016005c00a8011129e252c91789390e52143c2a881931206033433b93f322320c9c9ef893292cf002c00b80150022259c9178947127215448da80db1296143c036837d06f6064c48188d9019a475c77f8463129228b449d866522cd2d165a28d7c928335dc1b28d66896f19748a7890681b7036c8a784b70b2a162c32e800b002e00540088907a3aa0a1a06dc36b01b601b424b8dd3096e16542c8800b002e44645a894250d3912de1bd806d01b638a48eb867723690636330828682e3143489540db922e240c06d818d1271037610e8ce881b74f242c580dd0b2a196c2ca801501b60824005817081b7002c00a80170022475406d433f92062524861893c81b70bc406e85950b1612dc32d800b002e0de48bf813500da1f7406d83470b2e45b40be826d09de14047c5858b001606c419f906c896f002c00a8171814a0a1a06ec0dd114e0bc206ec00b002a0294036837d0b2a0dec1048171220a03744a0846282e34d1c2ca8015041205c400580a50b22162c008834303ae12dc4a0908100fa47cc0d6828718ea241a4a0c6bf050d12de0058015014a01b41be858b0022500c03e91f3035a0054a0f417180da165c2c58941096e330c0b8834b28bd12de03689410e6215b425b8017002a34e489c87771e4a059c88294392726404a69cc01500da2504102800b014a16542c5865b050d2d1699f8c4c96534d7421a84950cb52c8e03684950d1a374a587cd7d1a72085c6ce4b0b9aa60d946aa4af984da0a9a196c3f11c9a10ca194c32915f22ca41968b228653) (ReplayFast.packedGroup 6 0x220c15a406982ae079c8e08068867b18b40ae433995d20ce45738ae3066e2a4a19cc06d15ce2b8c5498a511bb21904186833911ee3b343c685210ab20cf41b64339867241643d89365159d0cf65498ae7061a2b8c32088f71d9a1e243738ef9156a46b44ea85151bb22a4c5718a7f20a214a41b483a1159e125c1f78b1880db01b45108ae915ce2b8c28b836d15260cdc49c8a50866f0cf419b90070a4e4eca28bcae715c62ba42ac93ad14a22a4c19ecadf25dd01b69028ae48037049c00d806c82a304f4842406d929e0544573876f00da2754510851712aa28e4175890914fe0cf47688fb51f1e1b9c1b685e71df22ad2484c94f14420544573872906d246b448493fb152525563a180b6929f01b43a193ad275202dc95d400b80163d7206ac00b01a9253600589f09297002c9834949801650824a3c00b23b124f600593b88063002c018423f801608fa49dc00b247124e60058f2c9267002c96d46038016180a068c00b01a124c60058e9e925f002c6f445c38016170a496c00b24c924a600590fe924f002c8cf4921801649ba48ec00b227d245e005927e922b002c888470d80161c32489c00b27f124460058dac8393002c0e4490f80163bea486c00b2449235600590a29153002c7c148a180163fba44ec00b220d223e0058fbe90fb002c7874861801621822dac00b0b6921b60058e848eaf002c3ab41978016065a424c00b1f25207600590f2856f002c15b47af80162cca3c7c00b1d051c6600592c48e0f002c7e446f180164f3a376c00b225d1ba600593508ce7002c8d9466380164aca31cc00b22d518160058ff88bbf002c92245c5801621b22ccc00b0f1d15a600586048a17002c8044509801645ca261c00b225111060058fa287cf002c1f343bf801641821d2c00b1f350dd60058eea866b002c383431580162282180c00b1e910b8e0058f4a8587002c45442578016223a0dbc00b1e5106ce0058f08833b002c44e41958016383a0aec00b0b310066005801880db01b45b5815080db2754534800b02a22b9c3789021062a29fc46a8ecd0f124b6431a8ae3094601b451090691dba028c681406d8a2e427200dc12702a200ec00d806d06d206cc52c82db14223572036c729138e2a1412b8a5a8037006c093815106d206549d6803b0a1e1ca418c8dd90f5e23e441d806d150a2d7419a939880db002c39483191bb21ebc47b8ecd2876065401d87430aaa0674539830d1092421c036905521de1e340ae836d0dce335431a855d1df238f453b8fc927d205dc0668a7a833b0c64394850f1a5a15543d788f91076222c47b8ecd0ad204fc16d819d1c1212cc5ae94150dda1ba42de81b7061a0c0451841b78f1a18e43208bc709ca0dd41df8fe0832b4eb401d81690e520d7c07489c71226276c48a876f0aaa065440e89c313fe23dc47d8ecd13920c3482a90ef0f1a0db437386ed0dd218e477c8663139a19cc1d281b70bbe171200dc12702a2143c00d803b0e52271c4ed89bf0ede155419e8d2d05861b9c377836d1df227345a7846f13a24cc4a3042c38076271c4df8f3111ee3b3475e830d1391006e09382c31d1a002c09392ad0aaa05443948743030a0b8c16d801b0fc64f4c3208cf9210628641b68ef91d0612d42ae8719179e2c1200dc12702a24ab40c282e30d4e006c1b6830109c611044458e09206e26aa220c15111f24802180c50f06d20c647e3833511f10b8e01d8a1285870544956872904af1dbc171415195ea2ba44ee81850016054401d855514522a1c86782db15361dc418682c311460db43738cd5096a157477c8abd19f22bbc2518dc108de2b5c01880cd08ce4f820a8c03b0e865102093cacb15922b0c4e783010e521dbc171818514c62b1450d801b06da002c01d85171e5a29e4525813f144a0cec4ff82571469006e37784af0aaa145c0748ea110fa3c645bc8e8109861194093815502a23f6428490830882191400d42e3862a0b8a180c6a70e86421212bc90d11f1057e93c91cf1ce6366462482211af102de09e836906320dc43f18ae313aa2b94574943d0e52243c53f91ad275229442858a93144241c4100877302be23dc799830104ae4534488815502b202dc69a8bfd00f22ad42f08e311a6102de7398205016e455c6544911a19235a2487c319027e243447c8ec7152504f61b483191e6e27545728ae715d250f47e388f711f23ccc09e8a21068629fc19ac13f121904f64ea8369063204f44868a7f235a294419a8a92921b20ec409888b05b6389a484d05300762942482cae314424afc57444999b2612646b34903920617942f18b6892074b3c5be479f9a221e7a453cd7519c208746c947159ace1c546c947f39b2635d41108c448f8f002c48e471d95c601b454a471583c63432380cb4b15c51b6611d81d2887b08ec21e467795062b943808af315722b4c396945c8707341c35283828ce3189c3648dd10415187627f84ef1f61165e18a830f155516561378ef084b7096c5958b108b233fcc8f2458b8322270225bc9b316a626d224acbad1f4a2e2a1becc6518ba1304618437b8aba08e488e84d886f327b485289a913c10dae18689b0867f061458a89b8866319241984283867e0dac6d482831bad0dae19f828f04ea36ea19fcccb196209dc65c4333899a158a198c10505e10c9e00586210b9e3e6c2cc86d90f45)) (q (ReplayFast.packedGroup 6 0x10d435285851d6a394c21b445189463ad42194435817e03143158629098d0b8e06680cb017e03142b881a32176006414384bb02c6202c71292a90d4902660ec80cd019602fc06280af0d4e0fec32a809909d613b417187430a36182c28e8d171212068c90280190e3a49743b186bd086a202c0fd8955038a16ec4ab85ed12b60b4c4ee89cd13a2275422889d292b729fc53b8a8714fa114453d45ed9ac235942f68c0492ab044432a889d03ae098c15685bb077a25524abc9c3032229424aacd551aba301c6bd81591c9116ee5518aa5153a291c5508451155910d62518435021e151c0f785ba929f0ef4544830d15552426251890885c7128c1718909a1e2378485042e38132193405f80c50346006448485f50c1a227413182e30a3d242632a80bf018a068c00c82a10132242421790b7209604bc28f490989464b5c04c8655017e03140d18019054216cc251890903de043a150c2a125023f0a484c0bf018a00640b184ed09d6139c32686550ae2147c1808fc309b2098c417815d0f021a0c2ec45bb8bb21d3444e4099819602fc715864d0caa16cc06284a307f602642638549083a106485b84550b7600bc8e1881d03621c1c0bc83190e3a42c43808909220224ce9ca893315ca1bbc56c4933a5f24f0c3778f0a92131bd406686bb19d6006c09e8b7b11ef19dc578471d85424db47e146bb8fca2d122ddc0c5013202fc25185bb098e107408745bb894610c408744c78ae2506c06bc019115216ea04cc4a3013201e487590b68133128c36f854701321aec8e185f5197e131c38380a1017e042204cc4a30dbe026438380a1017e042a04cc5b30a96195404c8b01098d026625186df0a96151c2a185390ae2163c2ea80d7014202fc21a809902fe373c97387bb26e11b7e2a38539006a16ee01e843481af152c2a38539036200640fd850701ae202c0bb4507860227ac7e144c7913a0ee436f43bd86260c1454c433b8b3e0f042dd932c85ff177c366418b94362b0c06dc18b153d005e48282ff06da2bbc4eb8ae300762a0406d8aed027e154428384af0e5a159438e890905ae28ec00b833b13fe34b447b88f9133e05542f784e5098a131c1bf83bd0dce238c55b4909952a0c346ae42ff920a2b8c01d8a8105fe29ac4eb924715dd14ae0b493f685ff4fdc577890515c600ec54089d70a22036c576876f0aaa1c7454a830d1d8e23dc47c899f06d23b3441d943b21721e34a0a82ff158a18d451d852b0aba4f9473d9051025e2adc1d1893315a11c7638e890481b7241457189d700762a049e48aeb01b62a52340c51b0e221a0415382ab0c1e27aa482c887154d240e45987110a3612d40a5939d0016429c31c4887a78e2b8a441cb5104a121de14e829b0421093e6e3824e8f6334a48e792791926444a1fcc54d1c9a0fe226bc4d704951e7e94880188f1315a4380c87d0ecd186e56d8add0bc22aca28bcb9f1752083c5c944a9914e10a48af44559612087a1cbc87714d10cc65fc85e327ed0bae6108c03042a2f7216cce4116190a4610b8d2a85071e246c9424b86da091e1239232842342c41089232848f4efc1108c2c8423268c61640a7893201fc10b8d7b259a357203fcd371a4e1d1c6984011814e01fc8e6801114020a1a053c3710022091c1b48a01287644e403f80a7039e1f743ef82872396115410885171a0e3aea108c2111a0e202c0818f5f16964e1a108ca3d145e28c410889c0848f01fc12388ab0b6e1e843e980a700225182123c4e3014e00440e78247007206b42d68d06848f0044500801105063a3403f920909c6029c0e78247239a341a123d429221a091c1b686f51e6e138c1488be50496279a03fc0a70022073c2d9913523a62dbc0d688ab00720da403f8f3700120dc43ee879b0f261e5c1538105021e477c16c93bb02ea4cbc4658b4285b3043c27191dd0c36341a148c24b14fe27540da82d721fa085461b424ba792361c2838f2b17f1091e8cd8a50834f4b2c549407f85e20b841b4943b040243f44e38963138100460538223002216cc89a91d3115601fc86b82f080ff3cdc14893c906e20da408284e30f2e091c0c18d051a0d00461418011228e3e5c8368e0b1d1900461b4920906e21f7c82380a71c760d1c19883970b0a161c2c485ad034e0044734807f1c7202ac4a5830917f2138c0818de304964fdc6b385e30f11092e16c82eb138d01fe7348347001a023404381d504a21a6c03f8fe509c64e04683407f930202a4683824b00fd00462c3834724120a1c59d8e37041619241218887002600443808981031212a416c8b4b15011c060098105026a3d6c9c04397835a472c0c1800717aa0a1a198c5b71156472c1988286814f029c2d981ad000e390401c88ab007646b452889d521fa080454940a7814e16dc8e58396814f029c1cbc28717e20da2053c3971f2e3b743d087df1e4a00348e585870b0a473401a803b05e2138c8d680a10d3a074c38080a71a0d0e5e8e58585006a3e5c76e839727d61e843ef87dd00763c9471d8e39015646b44a5830917f2138c52884650942240c4824789842e34c2053c10300f6029a1cbce8d050709bc0d581a926161624004839706da09ac13791472616396489a8e3b1cb60a0c64a821704323162293ce3b226a39643cf452181461102170c2e11525145e6a48fb28a2b04849148264856b) (q (ReplayFast.packedGroup 6 0x4c5e984510a16155e8ab82a68a171054285856102be032c2a58ffd08a9142e20a80c70ac2057c06581cf0ef639a422887a10842042a228c5470ac21e5438b843b2816390a20ac0c70ac215c43d282dd978a450a0e7ce9d000e0b620afc561018e373206bc371018f026406381cf02be125c06683ef11b2437c7578631027a035c27f9120839f0d1c2ab894882bf026400b9327018e057c04c801102d201b401d81cf05ba148435093971402377462d82151a950b763508017287628fc8218d79061a20fc518415f81321a84063801705ba10543f1803b06d250ec821815f1af234d410a8217040231246cc8a991f0210bc2148fcc882b031c04c87dd0d420da49d4943b002e410c6b4815f1a6a0804a2a89c885bb031c0b482dd00db0fec00d806c85bb031c04c87dd016e2b8c5748acf15ca1bcc884836d0c0a2ad2094cacd15a627444d68a64818f02643f380c7002e1fa420a803d04ba00d477b84350a1604a45518aa5155a2a8454e852f074617944498a3310e23b5448f921514ea3fec98441298a1602643f380c7007a00d477b825d082a005c22682dd0252064480f89cc825300f401a8ef70132005c0d18f0b086a114429788950bde224c43885610d6a18d421d8d1107d21e9c3738b790b7627340948a608b77115c31442dd81321f9c063803d04ba00e400b850b082a2b6455a85e51472068c98089d5072e29a416e8cb68a1702643f380c7007a00d477b825d082a005c22684350fce005c77b86b7167a06bc228d3db0cd218a2226c43511863b542268aa515d22b3ca2d8a92889b233444d88c310e214bc5708acd156619a478e852308ad10d621a8acf08e22ad221ac48708ea2ac220ac0990fce031c01e802f0012001425093dd0c3a1b7c3e383e10fd216cc2fb860f032a06ac7fb941c835f2ba43348ace818f02643f380c709421fa428e81af0e16105471d807911d1105625081af0e1610d44719148835f3ad47e681a8818f02640d787e9018e10d47278561082910d62b0870b082b1e9c7cb83091a22040405082e38e0e05da063c099035e1fa412e85b30c9e1e5c3c990a1035a10d4063841d07e610541718019103a031408442e3813242842d981ad0c9e21f421a80c70e9a15a4171870085a729fc16989d4818f15842b880c70a9a05940b18018886b139c25c8788818f193c2b08571018a455403782a7086a031c997854c818f003c2a2826d0b1e110401883570d36031a21ac639076e465a171c5b3035a42842778ed909da11042a48177018a032c00c874d032a048c9138b3f06ad048e091835684bb45fc3f441af813215c472184b50aba1f9c3f481af07e605942a6879305c620520d7c0991c861fa468b87e70b7215c438381af1d6a38ec48189eb1276205c7a281950c9e0edc12e42e38842345c2b88eb51c763d14481893a835f390c04c87e70fd21c249a68d170aba12d42dc8571121e00640d781630236205c3c482ad8b1a0fc4285425d90fa1c8a0a2c5611c7606b41848856827b02840b293428133128c04c813d0142042a09ec4a3013204f4383810b022205dc8e98e3b17c10446251810b0142044209ec035005e0422088c6311f89026606580bf022238ac04c842b086219342d9855d0ac2153c29c80cd09460fec09e90b7021e00bc8e181ef103a06c438e90b104ba051435e903906e21aea0a2c6d3028a21f4380874d09d617640ae414588820c640a2425da2024974499413d8132044421885b3094622ac08741118946044409e8e3b086e14848e69218827b02642ae80c50ac2044409e85370a6a033405f8571034a068c383801908821c74324925d050e4304405842d226e42dc28f892d26fa0ee433e81fa822302642ae84a3022210b471d92d71c85044609e84a3018a02642b0855d0a9e14ec06680cb07f610dc3e380a31016148438e8111239647342c2858727e1044618c811104de033406580af216e0b8c33290bb086a1b540fd8e1316ae0ab476e87e50e8611442dd894116160ef43228d7b0dae0974418876b0df211345ad8ab4889b06444ee89d1139a306c22644518b764e2c57344358d822c3a171c6cf0da2182c0a2c7e50dea33ac00d88f6827b026429d84a31d6a10dc7298e590b0e16b40a286ce8133026409e80092292058c25d80cd0196128c2b88e3b035a0cb42c285ad0d9e1b542f68440827b128c06288a9017e378400c4099817e03142518099027a006401e87c6827b026425184350d9e16b43f88099094610d436785f50b5a02fc06285710346006425d8163027a142c1d283f10e321e9a09ec0c5017e0b8c04c843521ee128c36886cf0b5a17d406683b9034600640b180cb0ae212ec505828708a21c1c0bc81f307f60a844af936f1d2a256c276872710da11543f29053003604f45798ab915a62dec9f4495f817e031425183fb0612390c3f283010036212c4ec495ba6de1d340ae44518e0e00640b18179097615c43df81b31da624b474a82a10a3e0c0426c443585c6026406680cb017e0314251843508a206940d190bb00320a1c40589550d4a05740db81b31da6098c15086e492ab17d49544451894610d404c84510a920512484d3db15d118ae0c889cc8c5306444e84145819a032c06284a31d6a282421b87c71ca605142c281790bdb1f0435242e38132033406584a30c1650bc36787d505c6) (ReplayFast.packedGroup 6 0x3db4938493b8c4e16cc33040ad812e4dec056493396ca4ad2474c8e91bb524b60458f6e925338ac00390a0923f49e466249039afa287c62648cb919603a483648f790f6297a465c87b1196297a477c4691f7123a658790f11689232e4c18f3706e21f843ec8a6d14de29745348a710036191c508803b039e296a45ccddb1ca62d123d8c30504021ec2448c51721e21bea204c635081121ee43d89c4891b1204246848708ea298c4c68a611e362992433c8c3119a21c444d90650a463c72430ced90c62207242bc07508810cee356833a855b161c15641078a36041a41fc0131c451f1e01a87c6906323bc10f48178ab2420a0a0c6e325cd045e0a08116902b1b740ae47f188e2219a3e3c26f1f510eae25d83aa8f5b4c9c00b4789829607223abc7550ead1c8e98a8a908e3b255435247099d162fa237dcb9f1752085c5db438b8b1a164c313838a8df338ec8a484368deb00d40178e748de70a1c71c8cd28dbf163c2c28e1c8d3f0a1c94d90b48d370a6c94d46978b9a4f9a33ed3910c3919ce60c821717fd03ce5c98ba9043a2eda075c0eb181603cc5ef40f98ce63632075c0eb01f1198e607866317d119ce10e8cde8cc70874603464582420a9a30ec08700a600622fbc01b17f10cf62e3833c8bdb1c2c15545bb98de29741828a5e8a0f141c4464527a176042a290d3670211141e2af8f3e89fb1b8c3c04483a31222e2236cac11336120c2368b7288a324ac550444da47a120c23490e7133110565568aab153e2a943d68aa086531af480587e4864f1f542da40f381de2f62075c0f301d503e607c8c7a84b7096c1944325805a3ab20f5cb4d03d6335a190cb51030d0bb621288ca85cf094c15d8250859b120423a8abe852339342d88660844b129496b416f88ea05bc8f841cf944e3b1a075cc7b01d6310a0bfc5ad1ca60a1a0a4c0c7039e1f0404c82251ce6114406381cf0f820264112817f1ce60c9c862814909fa4284004826b0521052611280c7039e1f040bf8e731c2a05240be4291a0220c8c1268dbd1a82369c63782f314b905260a4814b115209341918c4e82ff089473980c7039e1f040bf81a3088108666b782911afd05fe06381cf0f8208940bf844d1c76031c04c85b302be1e5c8e981ad0ac20c9c3e791250072084451b8acd15462b745488adb149e11d417385e3060a0c920e7c225018e02640e785b30c42057c2b08777064e1a7c73985d10ba61e8c09e8e511c663f0c10c82cb903a22aa10cc2190e0e401400c41cf818e0bb40e78225018e13f44a788910646377a0e7c0c70f863d540e7413d817e04f2126c2cb1396297c1668a74844b0c8406386910d2e0d4c06580990ae208942d9815f226a3bb40d981ad0ac219cc25c800522860932112c0c70d220d4c06584150142028c1124415818e0d4c1438ff504150c8606580c706a61a4470a80990a0e057c2908e691b4a031c065835307cd05fe063809902fe032c1a986911c2a0c84283815f082a1fac7fd85210a4e39a459d452785a62a92290c28721f222a2283c0c70eee158434b85070f4e16dc33181b1186a037c71b82868a0f031c3bb856106a6032c70a85710b66065448b84b90f2e3c14283826522864a0a283c0c70eee15841a980cb1c2a15c40d19143027a43e400c4321818e05fc34b85710a0e0c842b087771c7614844a587a71e0a12e489a91d327b243348a1821115b114863319146844b24a429d854904490c8620a8c330132057c71d80c702fe0d4c0658e150d221a5c3de87eb06ea1484112853b02f213bc0a487c709420c82290c3530a920fcc494803504160a1a112c0c706a6032c1124507a7e605fa112c0df07cd05fe063809902fe431411292fb0f82294426a8507217613f40ca85d30a174b4c6b745079ce631dc6b7822b1a5113f685d844c89ab3834552445795ce4b945524225882a031c04c87c1044a02fc351845182be11362908286864327943b34225818e1f04112800507cd089606387c114a2385404c817f11520c84351894f044a174c34f8621050d0c8606387c11c2a22a40b28ff5268505fe0638497019a0fbc46c90df09fe0c9c20a87b90f8205fc29d8320882b2b9c5528a93060e35f2193c3ef092e437c06385610eee4c44190c165098d0bae1908a9282bf16cc73c40d79dfe2742063c0c702be035c0e7c94f1af9057e06381cf02be3a7410cc0351689073e04c8017039e08640af80c7161e16cc5a28d7d01460c9c214830524d22a3a10cc1cf018e38346be41cf839e035c55241cf81ae2ab417581cf02be158406b80c701323ad4293821901463a7210cca5f002e3bdc59e8aa108a211d4554917f09aa04dc6188cc7193e0864250844d0d69073e06b8aad039e0bae3b98a88839f035c0e78aa902be1584063809905d6068c0d28451092e033499983ef11b2437c27584fd064e45ec20a432791b213ac1f78eff092e437c05083271152141c72144518a1e2ab400b8b3d15423fc423a88fb11fa21cc44d852f0aee2a8c291860508ae2a72193c561092e033499983ef11b2437c501832709d610564a684c685d7158471d8a3305d63bdc8e98a0285d72ab400b8b3d15423fc423a89fc839f057c2b080d7018e026438586fb0f461e844e581950ef616cc4308e3b1466474c455905f273e0baa0afc15f0ac2031c0e784150a961dec1a68e6905b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47bc520923d17ed0a862a992cb1b0e4ab43b781cf249500561b887e124ea0dac087802f115606c4112815100760f341a2801525960c3495640158aa6042c0878049005e290405f923d003215dc150889321623b5400a8645042a34ba322cc5f18750dae1b582e0851b1bbc858426184c206360c688191686197c04090b5168a16cc008879b0f261e5c0ae90290c4a0bc432288750f5e0a3243ad0b5224a00f401c886b84220db23d7c2f1216a06c43d7886b02420464153486ba16a20d41b68135042120d639f84548f5f40647cf810503f6014c226473f89d6146425387af08c519160408ba11686206485a85b302ba189432f8e4d1b5e12ec1b6902d1eee0842146cb43103242d42d9815d0c4a40a4085810f009200bc03c81b1089a17e41468b58889b023c28483b98c8a059a116c0812169063632f91390ae220645a18081216a16cc008815d20520dc41b4879b28760d1c0c68f0117523f2a0c6c6250ae206345cf8d351c9a05d43d68911249d06362b88215170a3124726822d02ea30a2040c0a9031a00ac0558081089a15c476c84f507711136054818d0206020432f8819168600ac05580891b661cfc226807923a6265239fcecf0b6605741b8879b0bf111360c6802b01564e040408db516b220d42b684f1077325e41b84081831a00ac055808d0152040c4058db31d36026c31a8f3716ee0dc43ec86bd0fc2117c1b4808121e2474c0f7815100f2094401d83b906ba00ec18c8ed928760d142778f01079a11342a985771126225476a886f002a21ac20790cf11e60fac56b4081815206340158db306e20da43f086c51e6e3db45bb80ab020636d474d80b50686252476c93bb0afa256c27784ff010249c488e918707b906360c68370879b2a341868ac8831b1cfc0c680a9006a02ac3648d4c831b02a439f91d3006a02ac7ed90f10b6633446da865f168640a49e483710f2e1f4c00b8369021a263443a84a712fa0d04128826d03e20a9c1e68f0712f22efc05b89a3031a2fe24d1d19313b921d6044856d10ea26662788982931b02242b88ed909ea260a4bec73f006a3f6c32f85b3103240a41b887d3074a02ac044808d19a2518401d89d50e3e3c1c6d78b8914a11cfe733897d0cbe26345ca851706e21e6c3c9879712f222346778971006e16fc1b6873f138926364be93c90cbd25f69028f3716ee3db44c6897d2752265605a8370931b189c770815d006616bc4ba497d9e6e02a46da8b950a2e0dc405a86c91a9a0da40868ea902ea25d491489848bd30f1c2f448bf84f23a32107c8bf041e322c0a98be8917f22fc74588e182a6329245fcc9102a62fb239fd2330e7e083e10790fc8e7f322c0a98bf309822fba38fc71f194605645f1471f82a6055460244f989e613e44c145f997622ecc72642318e7e4d142ec413184622d7203ec0b5034a1f8c38b855f025e04c425a871f0bf207ec27584f7076e5114470801900fa02841438793105e1084284810a8bf31c7c0fd812f016a39442c682f117f220742fc80a119ea029a2fcc71f03f602d4728829b025e0bc440e87e3002e0a1c2fc858d0b0a197459f900d235a51143508421230117e6143863505e20da418c8bf9016a068c1ae8b5104a2199405b8d870e521ecc47d88c90bf222fa41ac4651fd620748c080a116b11c7e0e081c528c102d666980b50f2e20d43ec87e10e3e25f45bb83fb12e717dc178494d83da25ca38fccd3106a1f843ec80b50b5e1e5c28b90b5172a1c7c38d894d0db610c44b78ea7241d25f666988350fc202d43cb8517216a2e544be89850e0a22746698b950a2e02d43cb883512fa1f843ec85af0dce18d43308e4d0a9e26344ca8ae915ce480c5fc4995964a46b4583498d99a602d43cb88350fc22e5485a851712fa26142d786611b6a3934266803b245126162d7911d209e3a447b6497d85e225f485a80891b6a059a4bec8350fc21f6466980b50f2e25ba41accd3016a16bc3cb8517216a2e5432f8b65130620d44be875b1c221e3c9e2497da16a334c05a87970cbe10a4767857922c613f49fb4835a16a334c05a87970cbe10a47678fdf0c462d944bb85790a2e2e54753897d278a3acc708883492fb334c05a90b50f2e197c2148ecf0af21d6c41ad163130a13f6356897c816b334c85a84fd12ee20d428b8b9506d202d4753854b0f761e4c94c898292fb34d44be8d78930725dc72690750cba1e4c748497d841e339227eccd3106a42d4054864d08621f7c3ec8517172a25f415582a509fa3a9a4bec971119525d61558285119520d64ba82ab12ea145c85a8b9519a60da4152897d0fb21f7c36288351eda456c15d803b03ee077c51c48358142193441a497da16a00cc45b8cd3172a145c4bc842f16fe25d45a492eb2526456a41ac4fd106925e64bb865f0f264c824bac9751d1925de3cd84310cbd25d685a897184de09c4744828492df0fec2fb4337802e0ce496592ad1b0e0cdc8cd496d941e3a324b5d1570b7e0a1474643318662138a1bcc6410aaa484c50c40b5850a0de2058c0b115fe02d458b46738ce6305223cc12104d90cfe4b590db08f22b3a0a3c147067e2dc24b5d0db13390de615583788307082c2c38593030525a627584ef00b5259e3c9907492cb16cc7b8496381da26524afcc5318c5256e2ca88cb22b6164c7b6942a92ab31a40788be8929b) (ReplayFast.packedGroup 6 0x3fec0a58441111e436442b817d019a1b8413581a3008e1ba20d3c2e1034e0cbc31d81a7065e14943ec8a9515261f4c54c8555152e19049098a8b139200eca2a8d67002a49e42508dcb1ac6057c23a88d08a4b069c1978a931dca4b2a0d3c1a715264f2454c9205152a00ec53989c90a223b9c54d85250e5a2d8469693ad272d0dde32a8014865f0b8433d8529151a2a4c54b850f153600ec539872d1e6e2a644e48377030a0db450a8939065e29146968a2508f628c47ee8a8a8cf72a4c54b850f153600ec539872d152a19ec4c889c92596515446b8997151e19a423a8f2112c22a2c3738ef906da154443290a891af2a54287803b14e62a3489688931daa235c86b467b81d20b82294ca9707f60b8400dcf3700351496170852515162a4c25089c9259614444cb85290cf62522294ca93151e11d454d86690d4e00ec539872d065e1a846968dfd0fba2a62292ca9b152600ec539872d05c227249658997151e14a42928dd927d239c4522499787de125c06690df0c6222a408543c98bc2144c1e44995832229fa4c6c00f0db23852147c28f146525f6362907292f300340078e7690db2a4c5748ae5156a1dcca2146e5819618c2163c86d0b8a0b1c37285cd02b9256e0db87cc91e704642a648e7940a2882456c60f2605212686c8d0e90874f0c572427584ea35aa40bd22b15250a3e53a81b5148d055e6b880231af632949198157051e04b442182ee9003129c5ac8d728b2f232c53542778b2e23da13ac277051e09d46ac4277995609dc650421f8aba087a3e2cc35050d1ece5a580168c671bc431845a19b3a36843558d908b03188c3c0405980b2015ca0c92968aff07bc8d1457b95aa11c455d40f981f235ca08dc11b188515e63d387a310921fa2279c8e70f650dde39682db0dde205c79c83ff06ed035606a90ca89cf09cc15188ca89af1e443c0409d9326027454f44c781024ed446544938a02379a247c1b3218206dc3e243e58a3a1d84930837487bf14dc31943b180663a9c2ae92268717022c7ff8974828b00d40a24385854a232a1bbc7290b410b3e2cf859d0b3637d2114cbe512fd070e8ab89b6817b35c46038d7506ee3422039cb851752086c5c940478c5a1884669403d838600f40238eb507be0a7405e8bb6807b0ec424784f109ce0f94023803d096a40b42dc8541097212ec27985351c7608a403981ef070a0b3c6a3838b1c3e10e40ae8655098d123e27884e707620f940e18047096a40b42dc8541097213cc29a871b0ed238ec11481ef070a351c1c5843902ba15e42ec43b1808e12d48168423084204520e1c3b10386011c25a902d1c7608a437d8d470229070e1d881c3096a011c81684f109e6139c21083e51c760e140f7857f24f215ec2ec43b187620f7e0238e3b070a17ec2bf43b18976070c023803d09e613d42c086fb239e38ec68f8b030c923c5a1c2c4b5173e1bec1cf8800845313c427384a1255d070e25d84b904da011c75a82a7007a123a05ec0471c7618d401e84b5205a16e425c84bb09e6139c37d80bd170a108c0458bb10032070c1d8860d03e20cf49f68d0b177904565c280bd975208845db4047808e00e42474047817a124c27884f309ea139c1c285b7053a04541f18ba90452135c8e58b9f0df62e945d181f10c1e005402382f3058e27e44f789f684532ea427384f1022a0f7c1f18493170a20041108b9f0e422eda08ac0bd070a0a744568ba3175216dc24984f109e613d427388ab238607bc1ee8b99058e4fb49a48bbd0bb215fc5cf880105e608a408a8251164122b65d48bb70df6088426b8b848e431b1c68944d7892633421c2c495175212d4109caa3060a2a4205ec4e704260e1405e802f1c9e428445684d711ed02f627384f107c616b41c28213092612e425a8f13100218343078b9f0e42344c12380bd15460c3c53340bd896a2e3c05e89d2915b2e945c5828f1781084e24984f109ce396472985ad04260f8a3d7c5ad1ca5124e3d7849f0926150427884f30a6a139c479843b0b66256c1f188ab100207bc5cf857f0c4e41cc263c5d9098e22b4350824306d1256e2d98801173e15fc2fd8e5c91e71ebc21484a11a8e1bea43bcb9f10032e1410a8ba88f5f13c427383df0d5b470c1ee44c78a8a150c2a084f50a6a164468784a11db205dc06284c68c0712d493c91430c064b9a322c3a522850a6636486c50d7a19140128d2f1a620a6469a4645804a08546b98d79053235d22becd31042a35d2144cc3b05120a3c617440195e22a1416d89da879b2b0c04e899c867721dc85a4261842a349a0c6c11b0d5a35e410d8ce4823735cc10d8cde810325d47ab811b04e2232a00ac18d0cbe020400a82610d9249e4720800701222524150c10b05e10a66200833a84c30054313818d0cc216cc0408cf0845b4ab4573418d86e200543138f370cba169c689881901021f748af818d0662073e96f818f868e49e20c6c5a70c4e06061b49003228215f200ac18d1e6e005207dc181061a0a6200ac18d06e21b24362822d0b660984040863506d200540c78c3d1ae635d469480fb010a20047108e3b03b208940e782e1040250ea0e7c4e3044a0bc20c7c36906320dc43f09275031e2b9c5498ae515d22b0c92690b8831f073c56389cf0036063c4cb41cf80760c64150943b079a45441708afb1362073c4c743cd821e)) (q (ReplayFast.packedGroup 6 0xd4058806da09a084200dc0091cce1f843ef8571068609a418c8169002a193435e87d9085210c41fd85171d9e139c6e582a5251e3a9c748801b0f6a01b408c85730d224bdc200878f0ced09a644890f11196139c2ca803326f22612131c2a9117d08963ec801a8313002400a8e370ce241cc3cd87930f2e0894210826303124282131c2a71c82455c04a8043161108969b3810a839700ec0a840fb85364c5a026c6c50d7a4ac444e4009809a04840188009006a022400c80151a92059c058c6ed018d01360048031002a013434d843119de10bc20e90f123a616cc07d825f01620db424a89830a9a39343ec87df26d102c600a843119de10bc058800d0076352440e871f13a902c627d856d0ae222a44ef836d0076072c058899c81f700240188015009a1a6c2188cef085e16cc1b68495044a260c3ec80fa844b15bc07dc031002a013400484310852474c2d9822501f61f743f084f9002e39ac74b84350bf1089600a80090852107401885b30ada0894999845d0d7a2662112c0351016413406390ad28c103ee0188015009a002434d843119de0db4217803523a60894043880b209a031c1b48ba703f61b143f1879306ba03ec5a842258012399c0048031002a013434d843119de0db411282630fbe09a207dc0fb075509a600a8009085e00c434d804d0b664cbc07d898284c700c400a80c712dd089611287e30d7a0842112c009006216cc3ef82f10ae24cbc4c1421185e20da4144943a839731fc63c84c118cd03ee5c68bc309822eba004c00906d1038e0e58d6e801300243c980310f3600540268189214208445d0887701c6097c1a180fb084209a441742118062005402680090f36062485087d30632193c3c980110fba063c3249003265e450c749836d054211941788bf9034e02dc6c385511cc906260038e4110e9038e004879b0062005402688752142038c07dc18906760db2071c031002a00243cd87df0fa621dc5d0864f0f261064210882f024209b42c78269068e50ec063869d01c603ec0eec7ad1a6903ee10082e0801300c400a804d00120a6c07d842b1c7608443f081dd1cd64bac8398623174221dc23c8290842300c407d80150856084473592eb20e6188c5d0887705220484949826c84230da401880fb1c761af410884b90dc6098c72182250532063c1784299802a10ac5d082f105220a64a1d426384221b8c0048263097200c400a804d053603ec1b486bd0fb2108420c842b1dfa3a4c021914304d20a7ea1d80c7053305d4144c36b1e0109a60b3808f054108460188015009a002414d80fb1c760da436286bd0842106444e868504d23bf473681ef021e0842134c0311c76390c112821185e20d1c9dd93910c6107769f28e991c85072e4768c3e81f700c400a800903120a6c02685b306da0844313907301f6057435e81dd0c4e400c93c81cb049d077613680131c8106262ae897a81f74bac36487e10fb2005431a8e41012225842a7855d06da0da418c818f021608b40c480fb0dde480c83f89a4801300c400a804d1d6a4a6c89a90a103b2001c00492eb11963904858828905323882004c0150062013485087fd00124a6c75a826910d64284017913512fa4174494404d9ca21b7414e879726c63ad41bd40318062077485a91130c4e1e5c00a85af1fbe20543f086c9182201342ae89611c81077601886dd03ba1e5c1b491e71cce02d41a593bb0b020eaa0eec36919a6022c07991e100621b747348e7f0c9247b431791cf053e47fc28a826d1b6a18b41f885870a9a0ab420b855d0e361d6c3eb87e10f6501369798627002a157425a842f083210848e3854d0f261b8c30188508063235c00a81dd0aba12d44d18031016a189c0268ef309d226543719142809b4bcc21784190842471c2a682f11ba233da018c0150aba00c4979818f02f605e47d786f109de0e5477940318ae2005477c855d096a0fec85a841d085e10a46778ef31d9e3a2401993a9129245641b4858f0b261b8c1a5943b0086381c1d88175060200c408686a5009a01bc7808ec322c2077c27e8a3d0036005a0eec8d7134626a41b489711cce02d46e5834303ba513c13189aba5ee0aaa4d4c9a311ae42d41b48e41031e25aa4d1c8d70fba1f84975836903ba02d4313899483bb0d0c0ee499586d2400c0ee49918a76450a4b0c08b1fc524e66cd8ce7043a35ea490d1771ab9235e6699113123e39a42c991ad03b9234629386ce911f083435190bc90cb15d472b810488a3219453a8a4708a22ab2432c1911212270c4e8892b138d1ef63b992ec852320bc14844598f7a1162400c66522051ba61fb80188dc32a4c18e8a508d33305c7c48bea8d23144428789d88cf726544e343f387e636ba31dc14926ee031a292c6a9189109ae9bc830b05c5024e31d852503461bb4049826a8c77032c31d45259c6a011c33d91bd25d62d9477a86e906e607dc0378075019a149233dc7d50d06248231dc26b06a63f447778ffb0d2223548ad85890cb6158e6698529a28a444a135c1a30dda38d413583531dde1a640a4894f11aa4f8c40045259f820d440a5819c84d739cc71a81a30dda05244a784411c6a068c39885710f821f0c75c8bd70ac64c845a2409384d61cc42b880c5017e42ec70985250346052400c84411c6a12ec0b187c10f863ae40494525a2a607d2135c3512022) (ReplayFast.packedGroup 6 0x15c46768347069650ec0bb84ef161220c421184c305c2080400a86a103b900563ef82111c4a1c72005c009050e334c1b683690632002c1a58343287606a471c915705c208041438cd3006a413400a8d271a5231c464b836b02aa12fc25e87dd0fbe50cc4bf89d513e6275c33580f5215106a61b6828719a600d40588f07205a48cc9df8015042e22d20c0c36d0ab21e0c19c81812596361c33292ef1d924fba005c00900162fe43ee87e1031f08b400dd3f70c8204a2005c009002a0bc400d836906da334c14380a70dde470c11687d30fbe4fdc0058f07205a212c9df8643139d002e6698287014e16b40f88743006a02842b0818f0f4e151c1d285fb0a3e390c00584330b8a0404128835c802b35ec00a8d9a831f334c3a180a70d8216b42e387e303130e947a6401b8012334c1b6801b06d20a1c8e58585239a01f41a3834303a2062468380351e0e02c475d4189901618c497b407d850e334c8e58585239a0044271822d00fa04a66bb807f861a069a03ec07d042e35746ba8de303c634248d183410ae901f669487851a6d006e0048cd3050e38ec008803506d201f437980ab0162006a03ec28719a600d40d482a72396162471d801100264eec00dc22d277e48cc3c28015842e34da004c07f00fa0da400a8e4122ae063c313801b00120bc40c484e71fbe098a03fc369002a063c720807d00361f743cb82f1031225aa00ac01b002a42d403f81290fba1f4c5fc80c725aa2682094c07f003642d41b4807d002a0fec09481cf0fb21f8404c85f6839f04a485a801502be05bc3eb80c7045a060600b8339066e4b2ca028919266e2d1a0b7d25717f104a61788181287501fe00d90b5025200541b4834b018e50ec0b781810fbe1e5c4cf82e1040201fc63a8d350cd650ca0c0c36b21f60b82094c16f00360da403e812905e21d0c1b6801507f6089411693c5051904a685a85b30252002400a879b0fa61e4c327879710ea42c48508747054e01b48ab82c706b905be3a1801b06d204a443b8ba1216a01f400a83fb00120d241a3897305e21e6c3c9879710ea42c48508747054e01b48ab91c3271e0bb40874129987609846ae40d99cc2012c0fd407d81b200542ae801b00fa189c71b812902de196c5b288511dea22cc25481cf03020cc20b7c01b0252471c00a807d0aba12d43c991428253005403e80d90aba12d400d818920e60bc43c98571228501f606c801b002a42d42d9807d2142087c3fe851b0f2e4a3432d407d802a006c85a85b3174203642ae84b507f6002409493f705e201f4087810b005e01241b4816f20ea057c28493e512e60d2413482299ae634bc10a8c4282df1e4c3cb82a7089a0fcc180407d802a006c85a812905e203649fb85b30aba12d4004863508ca10842508497161213b4282851b17f205bc3e987930c9e1e5c0088c9925ba21d41b4812f02ba0c6403e85db23863b6c05b82911b0d05be5fc93f7216a16cc5d0801507f641d40af8973045a24cc2a587cd00da0d242f0828906f22c4a094c01b216a036400a81290fba1f4c3c9864f0f2e0e3c00b80c706d20b84a1d8201187250cc335827f1a6a03b44b186b3134217846984129803642d42d98ba101b200542ae84b520ea4e9c00d90b502be005414f836881b3006c00a83fb0fb21f843ef86c50d92036485a8973018e0b841b58129275205bc4a4836921f6414a0b7c02f0346378c75d4129a16a428434f802f0dea08a206cc01507f6073c4b9406d8afa311200dce67003603640b7812906d21f749758581002e005414c80350162057c0364299868600242b88015085210bc28b8ecf1d22058c14c92f7054609cc24683ce853308e45bf87111d0d04a600d816f0252005a0b7d3a701b104a606c85710036005420e843100121f8c3c98797025205bc25a8cef1b5e3a9c0199379018e0a920b7c7970f260364733800906da0a64150816f026d0a862b88015085210c42178009092a381c15080c7055209e453442a19c720cfc767429986da1e5c3c980d90ae2399c00a8431085e0a8424a89971c0e38e47b7820f13a904a600d87e30f2e1e4c06c85711cce00542148431085e0024094829906da0a8424a8e07132e38e476782a904f21232150c03325ee455c052816326210a662b88431085e12d46778ef31d4e13ac46c412981b2006c3f187970f2615c47338015085210c409484b519de3be47538435018e3b3a094ce67002a10a414c90f1026e3b3c23a812885330364004816f854a005401a80b10aae029206cc01b1cce005420e8431085e002405a82f127ee43c48e980a106d20c6406c87dd0fa61e4c3cb82a7271e010c584836d25ee12ec7a182990542361c0c2816f13a10a8605b82f085332fe417880b706da4b2c6c3855127963992148c7290f5a13ca06cc01505e2028473380b523a643c400d93f7085210c4116815f01b21f5c3a1833706723cec99b92cb121e501448c8291030a274206cc01b1cce02d40af8e6b045a4bac1b4801505e2028487893f7085210c421780090fc60d2413485f9271e26dc58484eb0a0a03641448a2105234b2c48c8a1c851308b414492cb030a24644e84269845a0bc41fd826905124b2c0c284750ae6121c9788f10851329440d3830d21f509a65108475090e28749948a18803700541fd87d90fc21f7c4b983690d7a1f7c73380150036))) (q (q (ReplayFast.packedGroup 6 0x254009937b0062324c9c48e73001201f41b491cf1676025c01791c306321f643f087df0d9e11940a78571062a32ec9dd84f509fe070c2a692a30a9e1574093836b05c205441e68c3c82a32bec3488e6521ca295456984dd158d049e03c8151068a15dc0d384010cee22541608126829f072c1ae4143a2ae092a095c74709321aa46cf40318016247c00583690012444c734858d00fa00ac0458347047607dc018875b014a02ac03c83fb17f20894708403186d20d1c01882a504e23a32089c031054a25b203ec00b00fa044c095800b00fa247a095c2c506d1044e089800b00fa4eb448f41298f0e1dbca1b4113801201f40058369022604a4271800900fa444c00583691cd216342c38663124203c410e8cd7129a229c3098649237504a63318981124203c410e8cd702b225fc32489548227002403e87d70fba1f84331822d022603c427141138c82005a078cd6703ce338a03ec00b06d203c403e8649020901f6078807d06d20c640058e69006a161c2c681ad03f6044c1a48241068e043436592b70252128421393f70c221d0c3ee875f045a11540c0412999a2002a089d1cf001503c60058d4701e22d04004897f016f2cec0ac80b7180d03c6005864906d1039e1a382f0816f056400780b184422f6203ec3690016192403e810500160da4178823b0686081433c820680fb002c1b4823b239d014669782171ae5010610b8c96803f334c14391cb239a16dc053400f981e05646b3400b8012334c0058287186a0da4728829d006a003c1a1943b1f86014400f803b2812085c64b8d251a02349c0aa82af138d00ee043904d018a006200fc00919a60a1c0058c35053a39440078fc306d250ec1a1834b068e16dc8e5803503de187442589dd138e069c4ea8201003e25fc0588e9b0156273c046892b2556274200fcc7101e22ff2007c009050e334c00585b72396076461a826f1ca20a74373800f0bb607c48e1875b10962fe403e8ca71aae0bc40748113137e27542b5803b0a1e271c0a1872b0e96237400f8673055e2fea00fc01f025620443fd806500d60e9c0208b9b0fdd01f68e185b7239607c40ec8c3504de394414e835f00fa35546ae8d09194a06ec603407d842e34046938c9717fa06ec692401b8fbe0894323822c801f00241438cd3001616dc8e58c350dce0bc4028801b00fa4fdc3ec87e10fbe25bc007407d80860a0c10b86af1a5d010ea288d7280370144178801b0012334c0058287186a0da42db91cb1ca21bec08181fb1096010c03e80b70946125c9fb8641045a1f743e987910e06147c5d5841720361d0402b878a816f002414386fb19a6002c00d82f100a2010c2db91cb186a1b9c01a80b7001e1f840a340b78fbe1e443cc84a70ada4c82021c103006a1284252902d028e02ac04680890f221e64021932109ee0f8a028c00900a2002a03ec28300fe08b43ee87df25c64fda028cd7719a60a1c61a829d1a66355c17981a680370024669800b050e30d42db91cb0dce1c4438b800f07f60bc411685f70fb2006a00ac6411aed003e1168369063202a45fc800f0fb208940a885530c8e480c6c3400f845a002405b400b80120a1c66980350016003c05580151d6a0c2c0bf8e3f014e01f45fc401580a20da418c8009050e334c01a800f015602340448fdb1b6a005400581a501ce176c0f891c31a9a119436592b7029e04a41a58343287605dc00b87e3281213fc307807f094e2e0c33286b711863b544758af4829f3d142af87790b3220d2094c0e700120a1c6698035001e02ac00a91c31a9a1b2c02881a506d202346da8e9b00161bec116812925261f8c0a7856f0f7e1f041e8873f254904a614392b70d96334c8e181f1034a00d47ed87d70a36099c3078b09094e27ac29c904500fe0574a0483df0d26294401d835c81cf002400780a700fa2fe43ee87e1045a02de0a3812880fb0024053805106d20c641438cd3006a003c055808d01123f6c74d801500160d1c1a58343287605dc27784ff0a021d9c579807d03f64aac572832f15a61ef4563407d806a3f6c05581ef00f2040ca048e47230251142488b2680a30da4004828719a600d400780ab011a02247ed8015239600448e6807d0b0a161c053834706960d0c0bb81d109de13fc280876702de28f46ad8382801f00540058009050e334c01a80b1001e3ad40bf8b7f014e2fe2007c00b0aba00246698015050e00d405880a106d2003c03e91c300de029c4878bf8801f00540d4800b0aba00246698287006a02c4050836900fa003c5fc87d70fba1f844878f3b066d003e0048cd3002a0a1c01a80b106d201f40d2831903520434057800b1df202841fd86fb0e86089405386110b961acc39281cf00a23bf4153884b09d2003c00c80e704be0d2405b92cb1b0e3fa447e89bf1036271a007c00919a60a1c01a80b101421bec0078f3b03ba059c92c41dd8f760d7401d89d480a3069430885c903e20a6c18084c90b863cec028909f2549073e0048cd30e860fec00a822500163be405386b3050e00d405893f706d201f42ae80a109b20c2418087a71e7608b413486411b1906a6005855d0012334c00a8287006a02c4050842302022c245bf84d917f20c041b4896900fa07c405340158016002414380a91df200241438feb05e20024669828718d638e404680890152157401a904d0df6) (ReplayFast.packedGroup 6 0x202c0fc4045998a334c34587ab1aee060411d8d7918ee07643538d09008a06e20c0ccc50d16060417f87c883031f64662868b03021f342a5817b030d06063ec849282df1f54855416d8b5220520b5c0091209007e00c808b003d05568e1815482af38ec88941559b66334a0a8c02f0afe07bc2c281ac829f080469492791aed053611d80ac827300241b840599ca2013485a862700b23f7c67886c90b5e1984a0f9157099e13344b040b59c5a042a02cce51009a42d403991c70f2a1e748a1404d9ca216bc019804d00b21e543ce80b51032197402b8627172a4c82097c08b01122e5428b8e90816b016432787971ca239a46ed4059809a00cc72885af1cce197c7ef8e7927822e5428b8ecf085e10c4311832d1c0e046400c8ddb0a2e2e5400481070eaa1d743ad8dcb0096458c4a681fd09fa28ea02bc4b90a2e189c0ae404d809a3944920404d809a1e5c7288e67172a145c0a78139029a16bc330842f0d8a1b244788c11099601642d78797029e1984004805680b304bc28b8b95006622a402c85d70baa0f748139297029602d40c3405983ee077c75d404d8f2e399c7288b950a2e053c09c814d009a1f54947404d8b1e1e5c2d7814f0cc210c40198e911c0e0464004801900ae1d543ae804d038e016202bc3b70b1e1e5c2d78c110fca132c0db850300ae01320a7c7970c461934199888c827300243cb8e671ca216bc330841d0a2e10c45ca815d0db615347538e0702721f940a781190d7a1b143648033129e4e3c01d83291e023f140e881df1455053e491938e827300cc0ae83750db61bf44798138829b16340a68b770862163c2c686bd1ca2399c28b8b9524e223c4097814f00663ffc8d58882829f021c70382530f761e020a6c58f0b5e1984218841d0d9239447338517172a00cc3ab87d5029a135c703854d023200620a6c1cd0099051e57b8dae82872abc1828de51bd6498ca1f846f16be2afa095c655006a02ac044837715ee02a48e98651007a183485b8079094a398c1598e95075e0e92094c3051bd6498c23d923d16be2922093d0bb021904863f28dda82271f9c6ed41078fd6376a073c7e10b21006e00d9112816f09c41c2401b8716334a000c60b000247344ba808100361d648f08cd301e64bdc0458cf70c1647344ba80330102006405b88cb12f209c205bc08b00663aa45bf855d24b2059c0c187890159006e000860b239a006c75b872f0e6a01568ad84c68037000430591cd12ea020497b4001a22617f430581ad0072006c78986810b5a06b40038e3b16760a1c1238a01030633dc1058ec10e6a4af42c680010a3a18243b2836d0bb61f9c31c8ac115b6274c3218cc88003240c2d6801b035a001c78982870306082c2c68615140241f457b87351d8238dc71d8247022a1a048e186cb0ebe000405b85c1059213fc0a5845b021e015200dc5ad0c1e0a1c0738e43048e006c25c85930416001c0d882a70dc6092c8e182870416024405b80950026001c103860f0c163b6c4cd84ad09562f6ca1c894e816f03ac084899a8037183c0738e43048e2cec0f881d923861d0c05b8275054e2cd40838b370036240a083c3051a12301c6aa82af02ad02de14385690c5e16b419e860f01ce390c12381f12386240c3ac81070fae437485f812b022609b4009820506a602dc4f1411386a20d3c57e89e9030a2cba083d1c30c16183c07382870ad2240c31781070f4e006c2d688a5022a068c3ac82870ad218bc71b91c5015a1534101812123aa09b40a681c902cd041e72182471676041c2b08ac1002e274c3218be6820f006c3f340e78b5a146c0838681116102ee0f58698817340ac0b8409fa17605f41218cb4810738dc75a80df223610ea03fcd73226635e203ec423006e40ea03dc5af26c100c61538275119500968c88a8080231f443d0400b8ca616d2004c00b00fa00444968009222601f400d88ab0b0e0044005807b041500461b4801b0012002c012911300fa00bc01884e31156161c00891c3041610f4048938102163d9425281470e2900c64a48a00804b006c03e800b0012040c1b48e690b0e18b44558db3004a0d1c48f402587f600943ec87e10fbe25ca012c58d27ee2d2c950875b100a044a00dc1d900fa002c00483690062470c0f7807f04460d1c1a482410486039c03c81270036040c36793f68037009400b801b23b5009603e91c300120d7c3f9810b167603a40178d77188e31f45da8d0d1772366404180450b7a28344128827105221343ff8809111202e405d852b02d605b422384450946391c6c280250b3e027c9eb85eb080a1d1424c87470e922214727829d0a6223941378d5705ee04a418b412781d22d2c08187f301da311c63e8d0d1b32020c0228a0d104e202405d843f0cd2361c0d740ed8d5235e4110852481cf0da4073807f80fa00c40f791c306d20764093800b012e00248e782051ce64e249bd8115012a04aca1d80ed177601fc6bb40ed82561fcc0a182211af2342463b86a9008a4bd40768a530036262a0a1cc3d170e01fe03f854d0f32295a095cd4310ba08846d84127801601f4018802f2386473c64981270016081c2c3937b040a0024095818f0f4e398c7a281428257002c1038593040a004c9bd8e7300122cec1b4834b19764eec00b84ef0a020a9c3f9876722ae04ac7a2816e824f002c1038593040a)) (q (ReplayFast.packedGroup 6 0x74e08791c311a106ee1558b7f116d06c609c8276835712042438aae834704e466784d51aed060609c81b0829b04e42c840d98272233c47b4083817a03640418181152502f609c82eb1549020e06c814d019604e455287430106068c05e814d035627545499221242e23e441d881314721ca453f8edf027e2d7443d81e5179906ae065921c830304e4552814d01960bac3d581a30e8606040d58111158506ae09c87ab03462a940a680cb05d61d0c0c08ab5010602f4394921711f2222c3a7859d11f621cc41d822303562b3c4a28943207e112c3328f5314fe27541d185e716ba41444d784b10cde20a20a6c7ab034605320d5c1390f56033406c849d035606ec1ab8e1502c2001c7b441bba80203620d5c0cd034605347de854916bd068e09c8aa505d2275206cc7ab01b1053609c8aa515d229441958a93242e23fc09ec85b1c1a0d9a06cc1390e861fa497f40bd82721ca45528751102e234a041d43d13a901ee09c8b74800b04e403d85b7010606b445580d9168a0a1c3cb87eb0eb604f409c8005050e2d940e98d070c6a38ec1fd894f1462053c05e413d82722d143f382871cd61dfc9758b65035a00144558e3b07f6088c93981d5017b04e44a780bc81b301ec2db8083035a001c101807b010638ec06c85610f2e326a06cc13900f616dc04181ad000e00140d588ab1c761fac3f390730eb61bfc500813919ee088c776820b129e43742c68de30db206ec51d407b99e242d4889879700f5020e09c8e510b6e020c57b829d034607dc0a682870f2e3f7c0af87eb0fce1dfc3aa875b0eba437406c835303cd036609c87e7050e2d9443b81ed084a253c0f38d7306a23f0c06c8019027a45ec19f890483db0a1c5b2887720ea079c1a88fc302ca036400c414d82722bdc0a681ed040e41cc1024207827207b40a68af703ee1e5c102c115015907b609c814d03ee1e643f590730eb604e4739894f1aee1fcc09c80ed1209053609c81f7010616dc0ec8223029a1e643f587e720e61d0c3ad86ff0f563bb44a78d770fe6122c6bc414d827207dc04181ed03462bdc2db82050fd61f9c83987550eb6045485f8e3711aa10ec21c814d073a0f5c0fd4205827207dc04181ed03462bdc2db87970f22045471b854d087610e404a839d07aa0f5c0fd81bf0032058c68741f782722bdc2db8b4512064d842b0879505b907b609c87110e2e1fac5a290731205020e09c8e511d6a393c00381ed03ee157411c820301061faa101ce41120507de7288eb503da07dc2b08e4f000e0b647288eb503da07dc2b080838f2e020a0fbce4f000e405c10541ed91d20a1c3cb92eb06f64d7a0f5c13909a9079e09c8d0e83c7101c1108d7083bf016405b41dd934e03766be80dd1b39073e0d78696839b1d8c3b4873306e9072e6f181a9050607b40e141c9842a34d20e3cc4b188e1e1461e4041808232920e1cc0f042e2ff2020c041194d02c60588c0e837735dc32180bc8007000c6c641a99a4e085c6b341a78ac20e940d387030f45069e1d281951ea904be09c8009801204bc3858f57216a0024669812f085e45fc38589aa825f334c32b81a9001216446ed87970f2604bc85a8429085e028c05081a703760f840388018837700240d48cd30cae376c3cb8793216a069c2c8842903763b3c4548fb7086a46520d3d1e70976069c4c141bb88523b3c0d888bd216506e625d8163130506c621a8904825f334c6ed87930f2e16440d4800923ce42d428b812f1d22069c45481b10c324ad440e933c83631e5c3c981a71df24bdc2df41a7a3ce04641d582a883370bd418b413387de4d4a004c19b001206a400b40099bb642d4669800901461a9c0d386570f2e1e4c5ca85170266260a0d7d0b50852334a0d4c65519a500260048590834f21ec52f80098012376a0cdd4290eee42d466985170336376c3cb88f7014615bc7488133834e04cc14241a78756046413c419b830e42d4669877703363ab447b879712e1066e66988f71bb61e5c2ca4199a1b218741f3418fa66a096a0c2c2bb09cd060651c8ae5156a179c436416f82063cba07acd9101c336241e18c12808b36446c483c11b2d00761d281b30fc9006e353801b0d161a0c344804503b203d436086c30f8205bc8378d771aea35cc6b78c3d0806007463b907f01c234242ba8c07078e207a070c22f131500766bb859b187a35cc63980e11a12301c73a801d0bd105be07a87c10d861b0402286890d16006c3538d77050e00d46ba8d730b3605bc33e80e10a1634240cc8c0682df34a46b78d7303b231dc115898b1a3207bc684819b08e6122459640f58d16240c8378b0e808b1a24345804501ea09240708d7d1a12301c360880c81eb1a2c00d8d7d0d861f0463b8d731ade05bc684822f01ea262a0b7c68b0d0635bc63b8575231e3464006898b04561a8c69440459afa1a24341868b00361b0c3e08045049205bc8e8850b145505be0708e75131103860248b6701c20a1a022c98920fe34648e8857528122c7458f84771ae5006e8898c8d2226334c045804501e633dc7c2801b19f61a2c0458cf7257a15bc12a87cd09da14046a492a680371a2c6699113011633dc95e8bf5003601142b793cd04823d8c3e684ed22764a2c12740458ade444c662868b02de334c0458045047a09047b1801b19ee2e443e684ed0302180489d871a8303) (q (ReplayFast.packedGroup 6 0x231c46d874b0dce252c24281e480bf04e412d91fd02f202cc4c9820b03a200943e78aa903be017c4e541798272082c05991fd03a20e8c12d818106a600943e78aa9027a29d439581df0eee272c86c82db258204fc79083c911b6462c332837f10d22a8c3e68d3d1e8e157c27685010e7606fc02e84d31176244c01c81fc827b04e412d80250f9e1f2c0598aa90416077c2f0813d030207441d1866506a2052c0be80af0fe904f609c80b306a2052c1039091132502ce09c825b004a1f3c12b820b01b2024c059813d04c629fc3e5814b0a3e15bc0be824f02f1098e57185e10a260c6c16a92d11796237a09ec0930416096c12b8ae30bc2144c18c835114fe0b54968813d11bd095e0598093004a096c1b0835106a61f049e3820b04ae225c445826284af121c0c981710a5e266c5608a4f2166095c56642638416178428992d114fa290c2a88257242629ec321819314f242cc4c74129863609a2059c1390416036412d8093016604a4131826704e6121c2af84b5004a1f3c3bb856f04ea0c7413b8f9d0d72199431a87cb0f9a1e9c7a284ed0a021c4c16f92a51b8509de24388c703220d8c3a984ef02fa3fcc06589c284eb082c049812904c6099c6b7827386320d441398191138d09ce16a885519f9099e13180b30416024c28980d904ce1b84139835121da29fa139c0d90416024c059826304ce1b846b7426985aa36f2133c35323fa053456793f313aa159c1d18a7f06362f444a94263860a0362094c25b110d02ce049825b0416178444340258272096c3bb80d904163ab40128f7b0abe3c8c13488f7016604a404983031bda099c1b74129827229d40ef8aa904b217846dc402582521ddc756825b01b2082c3a1827304ea1784012861b05aa098c1cc8dd51589098e3bb915d122e098c52942758e8609a41828dec84e704e412d874304d21ddc06c856f0416077c2f08ded04e616ec486822d281a08046a8427384160e640f28df304e30e0455142698eee41dc762412982721e0c06c812915523f4411693a324c5099e12c802484b704e49bf8f910fa21ddc3c180d904b604a4554822d14ea40c40b68e7304020fb469f824a84b74dfc3e88ed3056e0e64105825b1bca09a4551826714f909a69bf8ed30fa20e040f28a7904cf0b546e4425b81b2082c133825b060a2a8a133ced301b20c140f2425b860a04e42dd87d104b61994341867f0d121c640e884090f41096e3e8908d1f2224bc717926b0a021cec29b8cbb091d095e2f088671189074609c8aa082d304e44e5413782722a2206cca930272200c544409382521e0c4218ff301b205b40b486830126074409b8307100504de09c8eef236e0c8c09b41d18272092c77787d508ae29448db81d104b629fa0b4c139108603643ea826702521e0c944816908ae0b4c6e44169841618a4189855517ea1df43b687d522ea2254766878d0c6a095c36640d9910e210c13381811fe604a40b4820b04d2088c1a980cb21b209c45498acf13aa09cc33287f10496308c7fd809301b109ce67990dc84e30d4c3c1850d0aaa45bc44a8ecd04e243743b683bd269d09c6286916f1132232433291e884d3255c133812904d209c41898d79032220ca138c1391086099c0c08129041609a4286916f113223242aa8ff30f06199498286b5049618d404991bd04ee35cc0a484a684d304e4094878308ae1b841338acf0cda04dc6bc42679fe603344218731190a04a4133890b04d204e41918d6f12ae3c0404b846309d613fc278887910b9099e09c88430e6232140948ff304ce0c8c09b826982721e0c183880308ad099e0668900849b0a1c85a85b30cb104de6b787c11af904a60948ae515ce503c549945314fe3f445288f7b15b240cc3e78777041604dc38580930f46092ca038561036a2b0c1cc83811a4104de56c887b026e0e5c1818cc0825306444ec89db027206442c88139206619947e8945306463dec10589c913a604a42a889d71e3a4c1444f824b10b6024c43d824d1661050e49e8007111d04a63ea816d1da63dec3859033240e0e640a693a51f4e1afc094814284c7346c931420b956a18ac1054261860a377a12dc1b51a39095609c8e44803704e4756900b0fd60ca400d424f8a8a1162125c24b0b1628e2125c13914650926065810c84871b143638202847335cc60383c31ae108be1e28c56845b04e4523422b805600bc889422582722aaa105c1391539077e09c8aa6828304e485a91130c4e01cc8e38539028202b4105800719e21e4c90887e48283444c4d390b522261f6c3ea8141039f077c273411f8d924f0205bcecf22c60f1c384405980b236d485a40599eda09b402c8f6d04da02dc32f40598cbe01642734055830a42d428b8b9500aa0164273826d023e36d444e81cf0eba17520c2c1850576077a10fc3750ec5073e0e7889c8423444c7348cd2840b08140ee420782723072102c2052142001c72088e8840b23a44818cd11a8e282472c42039bca30841e18dea82db080c3ea87311196448c93d86830cfe40d43b2860b02da1c3409b82b504e5080e10187d51abd080e09c851b0faa232c09b828118de33020fbc8810d0619fc1ba41cb980e03a46ba8d770d9e35e425281011c8e31dc6b8803f00460f140e590d52319074e88981d3050d07b609c882322260fec20181e3222e000a0f2c139153d) (ReplayFast.packedGroup 6 0x131a08bc05b1c760244217864d1c3242d202dc13900b6193433f90f70012343a073c1390132343a02dc05b0ca6069202dc0911c32016c5a2842f161d016e0488e1901ce00dc217808919a63ad402d8cc30d161f0410c8117028304e419141178b8a1ce202dc13901223864073842f19a63ad40448423006e06dc2a586cf21ee1f340f981f10bea390c0ae870525ba4ba43a689eb003213ac277805b02ea0c841aa40e7a16a079c04c814c812304e408b8141031e10842d8864d0caa024435e86c5030e074c073801d0fca1eec0e086df0272038c0e281ef04620c8a0e2c13901c607ec0e2832281cf3ad468b82630e220dd472180e700f23a3a0e0c7bb0f6e49e411f8dc6830f05040c78091022e061c85a86c524f23904831801317a6073a048c18f012207040e9c139049e2bdc41741c18122045c0c34091831e269c09c818f085619542d884210282045c0a681c126e2182c0f985df0d7604240488cf6838304e429e825f0382390c0e985270d75074e68b90390be20b0a0e0c13900f2042485d8c6d0d75063e09c818f03a6127c08b81410946107c1278af7082615340e0890284cf1c5c3d0425f8f8616d20e0c5b90d960a1c0738139003a4dec67b81c1204a07ea0e9c11703a605320c7c1172225050608b8e3b0282108488941419c76045c0a08187a38e444c039882e8283063c08b8e3b027205040c3418f831e38ec08b90b50a7a150c29c8a0b0215063e08b942d1c76507c08bc42d085e045c0a68e3d031e38ec8d8418f885e063c2c381a58b7208420c7c14d085a10bc71e8117236204e4217814d085a38f408b84231d6a02640d28d1704be1b54367801d0f721a1c67b835b031e08620d2c1390a7a150c01b826704be1b54367801d1c4a174434385cf288e17143dc82090349097e67b825e84cf182c3678e250e021c441ba90410ba2439a131c60b0e01097e09c85f5003a2c3a12dc0a701a5045e217811701e6093e25a803d1c85045e09c841b085a2bdc2a6408583ca09c410540678272224c76a806700120212033c13911263b540338085849e095a033c13913960b6c395850f112e222c3a885db1c121b9c409889510de04fc2c8806703be3e6425282b700223d840e88aa30c6a079483588ee80cf04e44e582db0e56143c44b888b0ea2176c704859d112a16444de85dd049601e403381d1284613bc7dd40678272164412580790eee1b9c43789cb05b604fc3958c1d0a1e159423a825b154612bc37584e50752019c0a984c1010a208c2508c0a810b190c477406782720eec40985ef10de04fc49a893702b6131483580230942019c0f287f70ff22a241f585830c6e045c3ba86670c3e103c04287ec84b7157c28c8ef90f4e51140f28635263d095e09c8aac849f3b1c5444227827223da0dfc3131aed05fe0bf8cd2816f02dc0d9c3e10415069609c831f06b208620c0c1390fd62d14481907319e105ee19a87a282f33d44004416587de006e824820a801304e4004894f003600940b287d51af90596069802d1ab9050e99586c916b502ce09c867b14e9017e4ab822c805b04e4987805e80370094004814b06a246dc06980df00362e7405981428037006c004802501be00b4192900b0d8235d200dc1390416002401291b701a6037c1a885db0bce092c0a1802d20f60c94805801b06521b0c42b91bd16b618ec72341438272052c1a883110e7a2574725901104be050c8db8165250206946f780a703660ca20b2c14b06a21ce4188873d12ba392c808825f028642d44c3891d027b227405440df8272253a069c13910862aa2059c7391229024e34493f4804b04e400480d9004a024c183938b08ad024e004802501261d0c12a40258272036410581df00120894012822d154a47f44ac81d0804b002411281df0c82088c012814f01b1017e06f8a74804b0024112830d01b1002609c80b300be08b410580250f9e2aa412d81df0ade05e44c98fd303a2034c0048097027a14ec2a280ac827b1ddc0bd87c1253e493a004c13901a602cc12d81df00be08b401287cf1552082c0bc89931fa6074425b813d0bc21ddc2b7800902ca18d49d8929f095a493c23085370a8213ac27f83b507661e9c8878e111a9e348c1138c8882cb04e4059825b03be00943e78aa9041605e425b813d14ea1cac28985e10301002609c80d30166096c0ef805f045a00943e78aa9041605e44c98fd303a212dc09e8a750e56144c2f0816302ca002431a81819efe037e16d89ca801304e42a4853b0416144c2f08f970dce1d2c46d88c90d6e199422f924f1792002406f801881a704e412d80250f9e02cc0ef8aa90416178402f813d02f208b44c98fd303a212dc0c088db11921ae431a80d327121bca0c0c13903be082c53a85e1037d05e6059805f045a00943e7813d04b606040e881390416077c5548a750cda05e20c0c139004a1f3c0598aa9027a29d4105825b03be17840c081bf8966272a0c0c0b300be06fc46e889b030106fe09c90b3029239cc00441818272082c0f281711549017e09c80250f9e02cc554813d14ea1cac105825b03be47f40e8805f049621044e5405f827202cc10591fd03a2096c0ef80250f9e2aa409e8a7500be19940bccf211395017e09c80b302f2264c1a980250f9e2aa409e8a750e56082c289825b03be17843bb87cd0e6e1cec02f8f9510d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4140f38173819605d49fa814101c50476144808f04ee1b1c13084a10cbe09fc5d0827b10ee39346be875907a204140b981e6811f0a243638277216a09840478105023a35f43e7828d094e03340f3428d818e079a08ec289020a023c3638277216a16cc43b8ba116724ad4359865d0b9235f40d287930f9a0bb40ba81e6811f0a24363827710ee2e84130865f23ee3bd45b28933084a125c3118e4d1afa06dc3ac875f21ba0474082808f02ea059a144c10f04c10a063628b4484ff1e6c6be427b8b4e1b1c250865c84ef4d9c08242718ac233dc3d3409d83260272130cc0704c204fa122c2451af1067e603819f1ae9098607b8c3c84bb35d46848d291af21ea461e41e983f6007a082c105168204fa0e9cd730d5635e20e5cd5d22ee301a0ccc00d010e080200fc01f0299041e41f8186809f1c1c100401f8496007c02740998402079a00fc01f020e08ac01a939b03b6334c3658cb31fd9013e083809903323a6c00f80ab1fb6022c66986fb239a073c0f3820109de13fc280804f02061b0c0e5404f9a9a0f7402741999c7600dc07fcee119a5026600f8107029a028405184a303ce00045f080990496334c3838177101646140ed404b8012074a00fc14d03be007c0838d770496378c0818042803f079c083804b01a618640cc802b01fe01c4318801e83334734025824b020e066427781a504aa076c2e68b971d464bf47cb81768333092c5d481e90a0206640ed41e984962ea40258d05020e334c0ed8cb3033205f415f87bf13e906662b8829502964fcc921404b8eb21d7c2b88107033203fc31891c302aa03cc02588a883331d6c08391cd0496334c0ed8971196617344c681991d0e2f944e2419985560a940198e7f0331041e8e9810703d2079c2b8824b03b646e43af875b0eb225c411382ab054a00cc45b8199096a0aec14a41e9820e09720cfc3c51ae1041e0a6802b04c207a48e9810304e2092c0ef8cd917522eac0cf810700fe307c2e991a31d5648840f34107885e474c2d389830a96089c4c8812f020e06ee3ad81ba84e3474c0f4802b04cb3b8405589770cbe2e5428b87931c0d0986130814c825b35ec6b88023194a48cc0a98297025903f66b980fd180d09860f491d301fe0404130820b203a2d6c78185cd04e1098607f91d304c20994138c1db0495099607f810107c2014c8d4919927e6079a130c0ff23a600dc12e824b03b6173430e908f04f509768e9939b049507a636291d319b235d412581e91ab909666df8dc10782370a121cd731aea0f046b841438486050a122c6a91ae908d61f08b5b041508ce252820a840318c43cf41bf83a211d40e241b5875a082a09fcff304e104de32081be8037119423e801a8253091485a405b801204fc09b813f038a04a41a981df027e08b40e0831900b6092c0da859702da096406982b110fe05a441c82250bde0adc9248aa2836b09dc12581c1094a05a416b819701a62d7441e88371136234c10081b523923452100c0d302d214443e88fa1044a1b9c12f8f191df207cc7cc81f788d207420dac2771a2a467436941978c121f5444087310a3a4e140fb870f07ca1634493405b80b6077a09fc0b30252077c0cb83530632016c09f8803027e092c168830506ce214c42c882b108e226c12e80d30a1e017c10081b50322249411982350aee02bc2218f5113a109763ea93a524c6017a09fc24b05a22a4c5288e0d040206d41b389d510a604fc4158837046a2d7415c866501a61c9c5fa86090faa14749c2877f07c9065e09483530632077c2cb819715261ec4528419784c605b40698191100609640cb805b9fba016c85b4197849635144e1412983be065c12e826101a629fc0f58129152509760e2819783be097486c81df0882070413080d30e5604dc0b4802d032e165c132826305f9065e13080d3026e065c11280df0ee2228c373839104bd09860b688810e1e0c9a12ec19104ba034c3ea8eef13920504130425da61e271c4e4831b060a36f20efcae3278e077a077cc4d127e03bc640413982720972089c1390225007609c801c824304e409041078272041a0a3c139028d09ee09c884884f304e4456427782720a3a13ac13908a1062e09c818a81b704e406d4273827215e204ec139013909c609c899284d304e420a4263827216ea091c1390245097e09c9372829304e40a4424f82721aea124c139211508fe09c8b3c846304e418f421982724c8a0fcc139261107ce09c882283a704e491f41cf82722bda0e6c1390fd5071609c8aa4838304e453a41b782721f9a0d2c1390fd1063e09c835a830f04e41ab41838272285a0aec13906b1045e25d80ac8223205427340e785f607e412540a58c4e082471694168123046497b4001812214ec2a2853f0a96000421780a5228642d2052c0010c9a16c42108eb51c7602943058d17039a21f413186bd0e220dd472183af1d1e07bc2ec40a58272000432a842f00b602442a5853f0a8a14ec8a186ba800302440008d0309460532000c0910a7e151429d8423014a334c0a680e702221b3c36881e7015a08442c6824907b209ec8f180008223334c0448ec081cf04e4048814d006e343c088817508810296048803701ce0224052405b9da602442a5853f0a8a14ec02d8e3b022e444c66984230112386433f8bf50d9e48dc1c4928b015a152c2c992c30306) (ReplayFast.packedGroup 6 0xd4c17840f38b26163409e40f199a6188c312858d0b0e015c5ca854c802f164c2c68587128e03c402391a7216a202c1288253037a42d401580f323120afc15e8cd3008e164c2c6858700ae2e5402a8503002e0f4c85a802b2312334c3b4848322c61e5c08f84fd1d9d03ce125858d19a6034c0c280171d4a178c8b140f18b2616342c3894719a602ec95c80f301e23a8c325812081e7011c85a80f3054a3d5c15582e70066021c5a88ffe81e74ae41258263039503c605d824b0eb6385a05dc1fd049602ec4a68b4d181902ce40e863103cd027e383809e8117077c03d88e680c3334c889808b00c2198c1158db320ae202c059800101cf2f8417181e68167444c030866319a6415c0ef80b30a522d2a072c5e101a502ce88980610cc6334c0458f6f20ae03e44058db30456039405981bb01b902ce8898cd300c2198c82b8db317c2444c66980610cc636cc07980b301ce158494240e583be45e41ec842d086a4c6c099890f01c9018602e800500c2037a059c1cd01b901866699113011601840598ea91b6a48a2059c05d2226334c07e80b3042216342c38e3701e6073c00081a7055a2f8491a91150d96082c1e288a680c301748898cd301fa02cc71b91cf042203cc0e792b9049603c400082ad17c24454251820b00c204fa078ccd3222602a48e7805d2572092c07e80b3042216342c3800501e2087466b894d03c2229c6668617047a3dca07ec08b19ee1c2c7a68ea9055502ce05980e7834a0372059c2110b0e164c2c6911319a6473c4a380d3011633dc7a280e70bb64a8459c80fd029a00140f5810d08ca12849c6802d1e6a02ca07ec23d03e9039e10885870b2616348898cd3239e251c0458ec101ce39bc11d87cd0a0205f40f340f789e200f490540b593f602d2074c3c70782309410b8c0081b700048b2409184ea07ca029c4ff09de38ec35640279b020f146c5402181ee04fa00ec5430a7a152c4b34005800a00740138037085e16c41cf80a901560224046804b00423532025c65f10320e940a3402180420072014c0910095009e002801d004e00a46be8053006a16cc0e7808f83ce01ae4bb81b90076043421493c11d3602ac3c991bf0401014e0028d7d003e07f400e80051cce00740148d7d00a61e5c3c9800512ee009c00f87090a2e2e540978819111a083c03592b500fb17b4142822680d7076407483bb00d61fe4407812d19b101a61668ac308d62b3a029c005005235f400f801d27820734460808e80971e5c1dc403f806a35340554029804e00740028143041612942f9934b01b642dc11a91af03b9009e09f80fd003a323c00240218d9235f200ec01d027e30ac0028021006a0074826402199a600140298eb11af2012c00e807d1ae2336404586631aee3ffc2e08ca518ee00fc010819f114e4e6c013918c8043072c0258005003a02a407f80530b9a198c66985c118ee00fc0458fff194a0fec6bb8cd90b46008403e8d711aba0a2c98c806910420eec4318029246638443ad8d7c81ff1b2c6be405383b607d4125404b803a03f409f401d9aee0014011804b003a077c0e980430b8e014c05180a101fe16ac657842d01ca04743d78562823b35dc02181d30b8e190448787111f6e06242bd8d7281ff008c00e808e80a70074105802300a6391c11c401d809603fc0028d7703be008c6be801f0086183c093825503a6171c303801d04f204744ea89d108ea35ca00ec01d1e9a0732093cc0702b2357207fc0050046012c07f8d7c823b171c90f868f20de1c640bf40ff803e35dc0ef8ccf03a6010c13c8d73059a494c90f80ab20de4942025c023000a012c00080ff0406077406d820a81ff008c0258001000a007c85b808e8097008c002804b01fe1b44367860d003d03fe07f8cd30046049a07fc04b0046001406d8fdd1c75036e11a90b72399014e10580050cc603e411c83c7115e229a011c02309461294025c0050096014c032c1dd19a22c3a025c0371c8e03fa011c0231aee077c12280650c86357460381e702b205244e74023800a4adc6bb81df0c82190c06d80231b6a2b24055811d026a0c2c91d813904cd008e00292b7014212842138d7d0046334c0f38cf7009504764e780ab0116212a06dc005006a028c019866311c2273a032ccd31aee00141228eb103d235f2011c05303be00143d7826f003e07c4029808f180e04040ec80e91aee18f43218d7118ee34246ae8023007e056403287f70ff21fec72a885f108a28341c38d790d661d0c3ad82ef24660abc14d8d54811f08e410540538416014c365823880a7067c105400584c2014c6bb8c07011e047410582891206001497081ed0d9608bc62a400580a6240c0478d7703be190406d8d11000a3d340db8ae700a635dc320811d00124ab206dc0531aee09840ef8643051204742538ccf020a033406d411d84c2043c13084a503be014c6bb864304c212846038b3b02b2273a06dc0db1435023e0298d77050e09840478289094a0f540ef824521760412047c0532226391c13081e70012031a029c277216a0a2402991a500a6082c047819e80a7041413b8ba10512098425290b50b66128432e88770cbe09fc7268d7d0f2e20649a483bb011e03a4603825d03ce014c065817310ca075c74c81a4811f0a2413b887717420984363808f04f61284310865f1afa09fc726811d034a)) (q (ReplayFast.packedGroup 6 0x79a01cc03f007200942d9800f26920104252803d0cba344c3bd8625174215340f3805300f222aa029c10502ea05cc0fc80e2808300fc01c81e7004a16cc02086c90cba344c2538625019a24444558104808349e45a2403f807200942d9800f021e042c05a802f115601e45d08b4510ee079c3c980cd017e11040048175018e0fe201cc1e7004a16cc007857101964fcc085810502a2470c01788ab2422218406384f509fe14049a485d90c8a0942012c073238e444c85a800f22861e4c58d40239bfe309c1e28df6804300940634011806a073c990400f8ac2003c0118039029a14dc010828708ca2344085801103bd00860118561001e00842af902d007200fc115814d08ca02ac020820b00f2014c0cc81e68083158401180650f320084668800f00720eec00d81df009a096a01fc465000a0f84105804119a203a41414039829a008c2af8561004240b400791c30072082c01f8041800a01041e180b0808331041108d84807f470c232803e807300840a6855f0ac240b40078537007242dc0ef80691dfe022a01cc021238600142d680230abe1584816800f239a06b448180390f32091c0208ac118820ffc62340238abe1584010800f0a6e1e6c3ce8023027e02a402d820b027e40b42328b451a26020c36994030c1a2594656846c81072d1485d80ee80b7122423f8ac2804700843ce879b0ac2003c0118b451a260134069805b238635b202dcb4508ca1482011c0210b661e6c2af8561205a003c29b80351fb6008c095820b08ca03848e18044804711940ef902908be01a2010c00f08ca158429c85370a6a14cc010911301ba018466980a90f32141c6d9810d002225d40b540218f36269a00dc20b035611f4561401180d242ec066801b0315003e008809b0042444c2af85610022008404d854f0f06240c011800f0f3208ac8e181df01360a1c81687f300b6078c076818b1582027c8ab824680b740b404d87f3059e35dc6cd8bb9176a361402080fb1aae09f436b89410932079455181c50dee0ff4297876b1126213c0cd400f8022008400282211282003c0b440418136091c10940238022026c01089030f321584011804d01a6026c48186cb008207b424c4041827e02741e640218022026c2b0879b0f3a01040108cf10b66470c5a288ab1a2640e46b680d280831e6c008809b0abe15848168cf0804300443cd809b19e200443cd8023013615846c480210e422d12010c0110f36008c04d8561168a304c6cb8d13078a082c25280208047016c008809b000500462b080110046079c02080510022008c0f3804100b71e6c6c840418ac202a42af853b020604040bb8f0702d201043cd879d1cce0e7c0a581c102d23c1c0548d891bb602148e988e301a62a8c16d9230808300142b080650f32016c66881c302a6010202dc0050cc624e40308153044e0a4c645405181f233440284023829a008c2af8561222640b4620805b03be000c008854f019e2a8c0f281c5010614bc1058895093621bc26881d0819f190c0f2405b8abe05340118003094a00442b08084804715843cd879d18c22d1467887211a2601344af80d28023158400880a9188631343cc8c4b0046013436580d3188a1d1c61d40238ac20044054813f189a1e6c6238193199d004600880230f36357a011c56100b603e40308cd302de008c113405b8ac233440288103000a0d940d4405180a23632008c0d700b61f44008879d1205016e2a7855f01ae013406983db00b615dc4498ed518860134069855f0ac2129410580cf01062b8490b8a90819f2b2c90b8a8c81073f3c2d281250dce033a02dc0d700b60922008c7d10022318435f892e80b7013406986a701062ba49bf805a81af035c2b08ccf01e21e6c62640f19aee0d9462840d783ce077c2af85610a9e14dca028577112a21bc0c881f313a6190c206840f04160fac06b40cf8abe1584067879b222640b412340cf99e240b41be408195ce4e2c11240598bea1804088808080ab086c66e4023861e008a026c7db009a1c2c102404d8fb61e840ee804d168a403c3b1404da1e20fb48e94047990e063c66d403382da3bbc0cb8008802f005c07980cb03cd005e00b804723f6079a00bc0f319a6189402385930b1a015400b81df24ce334c0898ecf032a01a200bc04d0066005c2c9826d09cd01560798017008e163485a8cd30852040c080825100aa192c74d812126b2075202accd30066005c31185930b1a01546ed8057a16a334c214879704ca25dc3e382730bda089a02ad0b52782334a026ccd3216a16342c9805700b203cc0ef8017008e015421886e502ba08c41298101019e013202ac4bb002e334c311862500aa05742b890d280ab334c85a80590b1a164c02b80f3002e011c1298101019e032c118805480b3164c2c6889d1b69015e0ca8db480ab077c07e804d836e01a46f84033806604640788cd3216a00cc2188db4806742d401980f3008e16342c38cd316a201542b791fb009a10bc0d784310142015c0b3832c809b161c2c6859319a6188c00b8055009a005c02c8cd2809b15bc85a8cd3032a015c283804d22b5015685a803319a6164c2c680550c96065407fc2651bb5015602a812081fb334c326811280ab011c85a803301e62d4412882f90b26334c02a811281e7334c85a80f30b2616344988623008e376c0db81cd21ba) (ReplayFast.packedGroup 6 0x364c6c68e3b0b7217841e3806501a6021c037890e811f009403b824280b727ec35180e0809f0004007880b0002027400780a3009e016c0074025804a000405b804500b7043c00fc077003d00960518025085e003c02d880b007e0262012c1df00ee009202cd333159d004602c8011000210dc08a808f017d0456063941f1c82452c5a281ef0d7a03ec128405980220164051809d022a1b5403b8117003d045604e80a3022a474c08bc0c71016013e037804e822b02740518011000201644d3800f0d7a202c72091a7009f013c0f3401180ee004203ec11b01da08a2008c1df00b2009403f807d010616c46b9811522be04a40088c3d268231da08ac007014635f40db8113a422079a087c6d52296077207dc0ab03cd016602c8111002d01e60e2848702ca06fa00bc5a7002601e4042801680b3001c0878113014602740888061001a0054113806f1016077c4b880190c164a3407d80588227444c088d1c3018d043e08791cd01df018413180ee821f055c21b410d9206020c678410b823600441e0915e821302145a2405780a6015c0d940a7876a029c22e4103808a006a080c5b10b56038207fc22d0cda074207ec62107e903ee13581e6812302440f981c5159e294426f8ae881f3380410f80e481ef036404083071ab903d62d88078802b0204131801481e7074c6bb40f1808a007a077c01f03b903b62d9808481ab1a3406a405b89de13fc02d40eb86260712074c0a10175038e669842f216902c605881de81c32d2c06fc6cf03bd011e02381de80634f549aa803081bb0fbc06140d781564882067c6d31002016a062c0ab018a0d4c7eb40cd803e35f205bc0b70365032e05b81de81931a340ef40c780ee0012062c353015605f2061c1b508b90306087813e817f042c09f40bb821a04fa02ac055027d014e029813e816f08cc09f4045808a04fa01fc03f027d028e051813e816b128c09f40b3892e04fa058c49d027d02b6081813e80eb01d409f40ab819604fa037c06f027d02a6062813e814f032409f40a1819a04fa04fc0bf027d0276050813e812b030c09f408f818204fa046c223029d014602880028117001c0c0408982c6048a004d1b70011007629c801c810f070c0024085800e4d82041c00702bd01f60038e7880f7001c77a4079800e196a03bc00701bd01ce003865e80e3001c5bb406b800e2d92034c00723ed01961dd839c80b70f741054057871a082a02ac4a10415014e03b820a8097183410540478c12082a022c0790415010e2ff820a80830f64105403f80e2082a01ec519041500ee28e820a8073001c127403586260012019c6a7039900c601f80808013002401987d50e62416a014c18702c1009e0038080804b010c6bb402181d6006e084813e800f001c0a640138d8a0772007c3e10416003c1f0820b002630241e3802680270f041e28c0a802335c402a8c40801f362c60683c31b05001e00980070042003c08180290009003e0128013000e00846698035002202ac6a680510036077c02680d302aa334c01a86fb001e079c2b880a70f224c8200dc01b24a601a2012c011000e01940094021800e004c0088db319a2001403082628023009425184a1000e00440108060804b009400980a3021a00c401d81e68063004c012810d039e028c0078031022e18cc1208361006f01ec0c14031804a00140038029838606a40ac836502d10096003801100c2004c0508103101602cc0a2401180260284003800f004a33dc00887a5001a2074131801e804b004c003800f19a61f1475a87a70612098c08180048023004c051800f0976001c05082711c9e4784056863303cd00361318004800f004c00680a11c82003400980a1000e202c09780b323a500360098007020600ac0558ee1001a16cc8e980792386460c0e78089011a3a6c6da880b001e00443c987971c0e051c27a92f7040212546d54011808a082a006c00f172a145c70387931bb5001e0098e670026004480e8007001a1954055803503ba1b1436480b6801b004c008901d0416003421480f5001a004c05181cf0cae023a006c1df000e0044002801301563aa440c80351bb61e5c03e820b01a64ad42f09160800f004c00380a1001a03fc00980a1001a35340448087011a003c2d981cf19ea4d2407b8e4c801b353400980870142001c0068011203a001400786510d9222e46ed8d89004a004c0508085060a1c8c0f940259e4e13bc04c401180260044217839f006e16c4055808d01123534252804a8023004c7338025002600443bd87790f26376c1df91d2802300942d38013001e00c401a91d321e204ac01e80110bf6073c0508e910c0a069c03580288063003c0028013172a145c097888d041e05a418289c8804b003c00983e121c2040421484a5103200944fd8031002202ea018c54b0eee0e940bb85b3008d009600983e10852129440c90e11cce00943c983a50b66376a012c0130852129440c8b43001e0094008c03d0021009600984a50202003c5ca85171bb622340f3817d24420d4c02b401380720a1c08a8025001e079c2b880130f4e16dc208809502c6386c16581048027079c01c8903050e0094007854b0eee4dec67b8791069a031c70d80131db22f4c085810509de406422a9157048e274c01881a303222a8a01fc04d01a500e6012803f0072195425080218042))) (q (q (ReplayFast.packedGroup 6 0x11402989d50496010400c82e5046e056c0ff812501124eba005c00915d200240018015017a002c91080d914fe3b1c47f885b05a601dc1b34017806a000a005c0010006002c56780bd1586294400380810ede2db40658059017d002e0588049017e00ac233800b02ee152405340158012201c0014009800200240f9400b88ce0802004c1e70012002c00a80ab0c6202c402480c9017e00ac865400b8006002c00b80b101420124318802b003605c444981911daa24244e190cb06561994018401b814202c4061854907ee0b8a00bc0090029002e004800b0142005631480028017000400480bf0162032c56b800b14f61cb4048400b817e02c452684650aa6036409d801701a5002600580af0012041402e80bf019614340b888971f2a0f2c4498ed50006036400a92171211005605780bf019605c444a8ecd0006034c00d80810ee20c1c9638b550dce18d420381c68013000c00580af001202b401a400988d2002405d8d91008a007a005c46900060084065819103ce010c0558c7a8013143405f809b0071000e0f38001038a05a4288800b0382079400184650162032c89881d111260fac01083a3106e21c476a84490cca012c12b8009018a034c0a081310459000e00081c502d21444001809b03ca002c011803903a2028402480150c6200ac0128028807305c444b8f95112a21bc449887108f6154c1f58021207e103c05786650c6a02ec4a880e0804700040e281690a2207942a980030136002c0e0803f03a200e41f59277112a225c437888b081e18d402380d300ce008c704803d04bd011e000801b0012011c134866501bd008e00081c5007e07940b4851103a249dc2a9800b038200b4011804d80ce020201fc003014201240618631005600fc37440238002002c0e0872b03ca07142a980030136074401c83eb24ee3afc84c8893112a176c438886f0816103c1bf8785036603c4011404b9d8e0362001c00103ca001c04081c50006032c9d580d88007071405f8003007202840f340218172112a005c04b01a600dc06c814b0016095c06b822d038a00040f28553027600e423d80a102ee152423280c28017000401b93a127ea00840e2800b000a00e4028404b800207940e2801701b1012605880e8802f000400d8081018e0c3432393ab1aee014c022804700e2452c1258c1f03ce3aac00b80d08073000401c4035800e00d4040401581420052021c9c324be277201cc1f703c9000e00080070452046c49d8002806300c40ef40098012077a012c0d503bd008e06781de8043024c0ef401d8d4e093200dc04d03bd005e0c281de802b05e40ef40138d4e01ca008c6a71235003e3ea81de801b1f440ef400b8d86077a002c6bd03bd000610380070002015405a81df000a092c2f2800b018e12a4056800e800b01dc002800d00260042002c001015a0012009c01301f60412009c075022500360408001016a06dc00980b3001a04346d040138016000405a81df00aa108c21480ad0c82008a008c081000202d40ef86410086017a007c06d01da1fca006cd5f047d002e2ed8001016a077c059805508ca002c00380810c821ae446188cd10e2226c8b88a51159e03ac1d1866d0892148c296400b8222000400b911300c202b40064001801e002c00a800103be009400885a102020422008c0010016009400a810c801f005421b800b000200840278025168900060058015004200440f38001086e194c3268013001e042c00e802f1a76452c03781ef017e027c71680190072022443e810680270054000843700224dac0098b452386006a00ec0150002079c010800f021600bc02080be8017005400e80db000210dc329864d0092002c35e895a8093007400a8001086e079c00480d3004200441a8807724f20a0401682588087036403b808c8083012404f90d900310076021801500420044063804b003a10dc8898041200216e42ae8064803b077c02790b50b66020c8e1801d21ba0394036404f8c4e03b403d80f50215006e716801a8087005400880430097022c08690c71689010e0ef8015004200443e0804300fa000a021c043000e0204243807901d600d403f80f32386029485a4043809e121c2388ace8083488c1434025800e06da010c015002200840008437004a42d471680be804b008400a8001086e19343298011004a2d149b58057016e011437c40259c5a040c90d4021800e020400a801103be0084012804100fe059418980ff1892365410a818d01da34d2020c011002a0084012806b06e6020c31080dd216a02541044025802a10dc889828701c238ec85d81028043077c00380810c82009421b8287000635dc020802121760c4c03c402583be001c04085a700d202140b290b52386001401a80ff0392312200ac015004a016c02580432396004c077405b804a005400380810022077c320805b1b1a01a40b2804e80b7009400881df00b2001c0408641002a027403c86a300d208646994059800e020401a8313008a0332027c007010235cc6c7831301fd009601280771ae5009600a809d01460094000804f0176470c00980e6809f202c0634025800e02040ef8487004a202c0758004804b077c2388487000e02043208015004a0c4c6bb806900b100960ef848703890056008804f03be001c0408641004a0274051805b011e10b421780e3002a) (ReplayFast.packedGroup 4 0x2c01081c48007002c0e883a109fe071400a800504ae05f41a9800311ea00864388893004614440b440118016199427f84eb0102004401587c10bb6067403a81fa803f002c44a8ecd01b240cc85c80808023002c0088020800b00140b4400f801e018a002c1e70016071400a85112262224c76a801f045a0014019802d03a1007e00f80d8806732f406c8ec70381002e004800a802f03f472f8016801b00cc00681c4806703642ad801501a632741608894801b1e0c0068d5e8013001c0048080800703fc001401d81f2000a000c001003a000a018c907000500be48c8002805b3eb4001401180020044001402b9376000a014c393000500969608002804744b400140219bf6000a00fd0070005006e78e8002803318fc0014017800239f400140158902000a009c6b10005003e2f28002801b00cc001400b80020792004c0010006004c09b40058ee60362001c20703ce002c004800d000600141a8800f01a600b407b40058002005c0028b6300560f9a002c01700120014017804107cd001688990b50c4e00147fa80c50419002e6af80028013079c000800915862ba400580af000602840558acf14a20fac1958675006223e447d881310e620b40d0844f0896119427084db00b202845678ae90156294433a832b0152027c05780c100ba)) (q (ReplayFast.packedGroup 3 0x18d42ed8012801b05a42888007001600548988899119222547668553010200ac014839b002e176c0d886e700390006005800f006e001412b91fd0006071400a855307ea118c04b83e9001a40cc040816900323c6444a886f081e026c000400d801600dc0e280150aa60704069800d009a327200dc00d004d003e0088036800700dc001800f0023081c050400f801607142a98037000606d400d88991192225c7ca888b0a1a001412b856f076a13c427584ff23fa443c1d983a1002a07040be81770a76152c0b48207004a003c069824b003e114c34787c102f60042001c00b00420e840e2801503a2000c1f58faa8043) (q (ReplayFast.packedGroup 2 0x95c1a893f5029605f40108665015e434400881d08003001c000808103a207140b48511005e0362000c00b0036002c0028257000219940078003038a05a4288800d1eb200c4040400d801600540b4851122622264464800504ae1cc434a868f0cca03643e0800d0076004c0408f7d0055004e19a88a10ec2) (ReplayFast.packedGroup 0 0x903ce002c0e28001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29847 : (runProg 6 (evenMask 217) (s29847,get4 s29847 0) p29847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1044 22),(R (R Z5042 u76 76) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1956,Z6811,Z1956,Z1956⟩,⟨Z2667,(R Z7848 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z191 u76 76),Z3710,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1316,(R (R Z5134 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2063,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2063,Z2063⟩,Z2817⟩,⟨⟨Z383,(R Z3976 u76 76),Z383,Z383⟩,⟨Z1492,(R Z5242 u112 112),Z1492,Z1492⟩,⟨(R u107 Z2240 107),(R (R Z7489 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2978⟩,⟨⟨(R u16 Z782 16),(R Z4735 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1742,(R (R Z5982 u24 24) u88 88),Z1742,Z1742⟩,⟨(R u49 Z2498 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1115 22),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1981,(R (R Z6855 u64 64) u94 94),Z1981,Z1981⟩,(R u113 Z2708 113)⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1353,(R (R Z5150 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2088,(R (R Z7227 u24 24) u88 88),Z2088,Z2088⟩,Z2837⟩,⟨⟨(R u65 Z449 65),(R Z4088 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1576,(R Z5521 u93 93),Z1576,Z1576⟩,⟨(R u45 Z2298 45),(R Z7551 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2996⟩,⟨⟨Z907,(R (R Z4765 u14 14) u78 78),Z907,Z907⟩,⟨Z1784,(R (R Z6404 u24 24) u88 88),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1188,(R (R Z5102 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2002,(R (R Z6975 u24 24) u88 88),Z2002,Z2002⟩,(R u22 Z2749 22)⟩,⟨⟨Z329,Z3825,Z329,Z329⟩,⟨(R Z1407 u92 92),(R (R Z5166 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2175,(R (R Z7264 u64 64) u94 94),Z2175,Z2175⟩,Z2871⟩,⟨⟨(R u43 Z528 43),(R (R Z4168 u14 14) u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1603,Z5671,Z1603,Z1603⟩,⟨(R u109 Z2322 109),(R Z7589 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3047⟩,⟨⟨Z969,(R (R (R Z4905 u14 14) u76 76) u78 78),Z969,Z969⟩,⟨Z1849,(R (R Z6486 u24 24) u88 88),Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z7735 u92 92) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3246⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z1284,(R (R Z5118 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2047,(R Z7026 u64 64),Z2047,Z2047⟩,(R Z2785 u86 86)⟩,⟨⟨Z349,Z3866,Z349,Z349⟩,⟨Z1428,(R (R Z5182 u14 14) u78 78),Z1428,Z1428⟩,⟨(R u43 Z2223 43),(R (R Z7429 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 Z637 45),(R Z4296 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u16 Z1628 16),(R Z5797 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2363 109),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3099⟩,⟨⟨Z997,(R Z4924 u76 76),Z997,Z997⟩,⟨Z1886,(R Z6739 u94 94),Z1886,Z1886⟩,⟨Z2645,(R Z7776 u94 94),Z2645,Z2645⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R Z5050 u76 76) u112 112),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1964,(R (R Z6822 u24 24) u88 88),Z1964,Z1964⟩,Z2671⟩,⟨⟨(R u65 Z225 65),Z3722,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1320,Z1320⟩,⟨Z2067,Z7158,Z2067,Z2067⟩,Z2821⟩,⟨⟨(R Z402 u88 88),Z4020,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u22 Z1524 22),Z5257,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u43 Z2245 43),(R (R (R Z7503 u24 24) u88 88) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2984⟩,⟨⟨(R u16 Z786 16),(R (R Z4752 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1768,(R (R Z6124 u24 24) u88 88),Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R (R Z5072 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1985,(R (R Z6889 u24 24) u88 88),Z1985,Z1985⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3789,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1358 u94 94),(R (R Z5154 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2099 u112 112),(R (R Z7235 u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2841⟩,⟨⟨Z475,(R (R Z4124 u14 14) u78 78),Z475,Z475⟩,⟨Z1580,(R Z5541 u93 93),Z1580,Z1580⟩,⟨(R u45 Z2306 45),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z4771,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u43 Z1802 43),(R (R (R Z6458 u24 24) u88 88) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z7693 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z5106 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2017,(R (R Z6979 u24 24) u88 88),Z2017,Z2017⟩,Z2755⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨(R Z1411 u92 92),(R (R Z5170 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2196,Z7283,Z2196,Z2196⟩,Z2880⟩,⟨⟨(R u107 Z556 107),(R (R Z4176 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1607,(R Z5729 u93 93),Z1607,Z1607⟩,⟨(R u109 Z2326 109),(R Z7599 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3072⟩,⟨⟨Z979,(R (R (R (R Z4910 u14 14) u76 76) u78 78) u93 93),Z979,Z979⟩,⟨Z1858,(R (R Z6534 u92 92) u94 94),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3261⟩⟩,⟨⟨⟨Z165,Z3656,Z165,Z165⟩,⟨(R Z1304 u81 81),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2051,(R (R Z7070 u24 24) u88 88),Z2051,Z2051⟩,Z2795⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1432,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1432,Z1432⟩,⟨(R u107 Z2227 107),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2947⟩,⟨⟨Z724,(R Z4520 u93 93),Z724,Z724⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R Z5808 u112 112),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3103 u92 92)⟩,⟨⟨Z1004,(R Z4973 u76 76),Z1004,Z1004⟩,⟨Z1890,(R (R Z6781 u24 24) u88 88),Z1890,Z1890⟩,⟨Z2650,(R Z7784 u94 94),Z2650,Z2650⟩,(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1101 22),(R (R Z5060 u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1969,(R (R Z6826 u24 24) u88 88),Z1969,Z1969⟩,Z2675⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1324,(R (R (R Z5142 u14 14) u78 78) u93 93),Z1324,Z1324⟩,⟨Z2073,(R Z7193 u94 94),Z2073,Z2073⟩,Z2828⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,⟨Z1532,Z5276,Z1532,Z1532⟩,⟨(R u43 Z2249 43),(R (R Z7522 u92 92) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2988⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1772,(R (R Z6301 u24 24) u88 88),Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1167,Z1167⟩,⟨Z1989,(R Z6916 u64 64),Z1989,Z1989⟩,(R u113 Z2726 113)⟩,⟨⟨Z308,Z3800,Z308,Z308⟩,⟨Z1381,(R (R Z5158 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7244,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2861 u64 64)⟩,⟨⟨Z505,(R (R Z4144 u14 14) u78 78),Z505,Z505⟩,⟨Z1584,(R Z5577 u112 112),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R (R Z7573 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z4833 u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R u107 Z1819 107),(R (R Z6470 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z7703 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5110 u14 14) u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2022,(R Z6997 u92 92),Z2022,Z2022⟩,Z2771⟩,⟨⟨Z340,Z3854,Z340,Z340⟩,⟨Z1418,(R (R Z5174 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2202,Z7406,Z2202,Z2202⟩,(R Z2890 u88 88)⟩,⟨⟨(R u16 Z566 16),Z4200,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1617,(R Z5751 u93 93),Z1617,Z1617⟩,⟨(R u45 Z2330 45),(R Z7626 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z984 u81 81),(R (R (R Z4914 u14 14) u76 76) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,(R Z6569 u94 94),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z7746 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3292⟩⟩,⟨⟨⟨Z174,Z3680,Z174,Z174⟩,⟨Z1308,(R (R Z5126 u14 14) u78 78),Z1308,Z1308⟩,⟨Z2055,(R (R Z7095 u24 24) u88 88),Z2055,Z2055⟩,Z2804⟩,⟨⟨(R u16 Z358 16),Z3879,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1467,(R (R Z5190 u14 14) u78 78),Z1467,Z1467⟩,⟨(R u107 Z2232 107),(R Z7443 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2959⟩,⟨⟨Z750,Z4640,Z750,Z750⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R Z5830 u112 112),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7653 u24 24) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z1019,(R (R Z4997 u76 76) u112 112),Z1019,Z1019⟩,⟨(R u109 Z1924 109),Z6788,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,(R Z7807 u64 64),Z2659,Z2659⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3464,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u22 Z1105 22),(R (R Z5064 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1975,(R Z6844 u92 92),Z1975,Z1975⟩,Z2679⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨Z1330,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1330,Z1330⟩,⟨Z2081,Z7216,Z2081,Z2081⟩,Z2833⟩,⟨⟨(R u65 Z437 65),(R Z4056 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,(R Z5303 u112 112),Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R Z7533 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2992⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4761 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R (R Z6354 u24 24) u88 88),Z1778,Z1778⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7682 u24 24) u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1174,(R (R (R Z5083 u14 14) u78 78) u112 112),Z1174,Z1174⟩,⟨Z1993,(R (R Z6959 u24 24) u88 88),Z1993,Z1993⟩,(R u22 Z2743 22)⟩,⟨⟨Z321,Z3818,Z321,Z321⟩,⟨Z1385,(R (R Z5162 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7253 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4152 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1588,(R Z5653 u93 93),Z1588,Z1588⟩,⟨(R u109 Z2316 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z959,Z4868,Z959,Z959⟩,⟨Z1833,(R (R Z6479 u24 24) u88 88),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z7726 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1255,(R (R Z5114 u14 14) u78 78),Z1255,Z1255⟩,⟨Z2041,(R Z7007 u94 94),Z2041,Z2041⟩,Z2781⟩,⟨⟨Z345,Z3861,Z345,Z345⟩,⟨Z1422,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1422,Z1422⟩,⟨Z2206,(R (R (R Z7425 u24 24) u88 88) u94 94),Z2206,Z2206⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z582 16),(R Z4236 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1621 u93 93),Z5789,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2335 45),(R (R Z7641 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3083⟩,⟨⟨Z989,(R (R (R Z4918 u14 14) u76 76) u78 78),Z989,Z989⟩,⟨Z1879,(R (R Z6719 u24 24) u88 88),Z1879,Z1879⟩,⟨Z2626,(R (R Z7765 u64 64) u92 92),Z2626,Z2626⟩,Z3299⟩⟩,⟨⟨⟨Z186,Z3691,Z186,Z186⟩,⟨Z1312,(R (R Z5130 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2059,(R (R Z7111 u24 24) u88 88),Z2059,Z2059⟩,Z2810⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨Z1487,(R Z5224 u93 93),Z1487,Z1487⟩,⟨(R u107 Z2236 107),(R (R Z7452 u64 64) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2970⟩,⟨⟨(R Z773 u80 80),Z4712,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5854 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z7657 u24 24) u88 88) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5009 u76 76) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1939,Z6801,Z1939,Z1939⟩,⟨Z2663,(R Z7832 u64 64),Z2663,Z2663⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1084,(R Z5044 u76 76),Z1084,Z1084⟩,⟨Z1959,(R Z6817 u64 64),Z1959,Z1959⟩,⟨Z2668,(R Z7851 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R (R Z5135 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2064,Z7125,Z2064,Z2064⟩,Z2818⟩,⟨⟨Z392,(R (R Z3980 u14 14) u78 78),Z392,Z392⟩,⟨Z1520,(R Z5247 u93 93),Z1520,Z1520⟩,⟨(R u107 Z2241 107),(R Z7492 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2979⟩,⟨⟨(R u16 Z783 16),(R Z4738 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1754,(R Z5994 u94 94),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z5069 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1982,(R Z6862 u64 64),Z1982,Z1982⟩,(R u113 Z2712 113)⟩,⟨⟨Z286,Z3767,Z286,Z286⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5151 u14 14) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2091,(R (R (R Z7228 u24 24) u88 88) u92 92),Z2091,Z2091⟩,Z2838⟩,⟨⟨Z455,(R Z4100 u76 76),Z455,Z455⟩,⟨Z1577,(R Z5532 u93 93),Z1577,Z1577⟩,⟨(R u45 Z2299 45),Z7552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2997⟩,⟨⟨Z923,(R (R Z4766 u14 14) u78 78),Z923,Z923⟩,⟨(R u43 Z1789 43),(R (R Z6450 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1189,(R (R Z5103 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2006,(R (R Z6976 u24 24) u88 88),Z2006,Z2006⟩,(R u22 Z2750 22)⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨(R Z1408 u92 92),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2176,Z7269,Z2176,Z2176⟩,Z2874⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1604,(R Z5701 u112 112),Z1604,Z1604⟩,⟨(R u109 Z2323 109),(R Z7594 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3052⟩,⟨⟨Z970,(R (R (R Z4907 u14 14) u76 76) u78 78),Z970,Z970⟩,⟨Z1850,(R (R Z6488 u24 24) u88 88),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z7736 u92 92) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3252⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z1290,(R (R Z5119 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2048,(R Z7030 u64 64),Z2048,Z2048⟩,(R Z2786 u86 86)⟩,⟨⟨Z350,Z3868,Z350,Z350⟩,⟨Z1429,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1429,Z1429⟩,⟨(R u43 Z2224 43),(R (R Z7430 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z657 109),Z4400,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u16 Z1631 16),Z5798,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (R Z7646 u24 24) u88 88) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3100 u92 92)⟩,⟨⟨Z998,(R Z4931 u76 76),Z998,Z998⟩,⟨Z1887,(R (R Z6752 u24 24) u88 88),Z1887,Z1887⟩,⟨Z2646,(R Z7777 u94 94),Z2646,Z2646⟩,(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5052 u76 76),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1965,(R (R Z6823 u24 24) u88 88),Z1965,Z1965⟩,Z2672⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1321,Z1321⟩,⟨Z2068,(R (R Z7190 u24 24) u88 88),Z2068,Z2068⟩,Z2822⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4032 u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1526,(R Z5258 u93 93),Z1526,Z1526⟩,⟨(R u43 Z2246 43),(R (R Z7507 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2985⟩,⟨⟨(R u16 Z787 16),(R (R Z4754 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1769,(R (R Z6186 u24 24) u88 88),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1162,(R (R Z5074 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1986,(R Z6892 u94 94),Z1986,Z1986⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3793,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5155 u14 14) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2100 u112 112),(R (R Z7236 u24 24) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2843⟩,⟨⟨(R Z480 u14 14),(R (R Z4128 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1581,Z5550,Z1581,Z1581⟩,⟨(R u45 Z2308 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z4780,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1807,(R (R (R Z6460 u24 24) u88 88) u94 94),Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R Z7695 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,(R (R Z5107 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2018,(R (R Z6980 u24 24) u88 88),Z2018,Z2018⟩,Z2762⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1414,(R (R Z5171 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2197,Z7288,Z2197,Z2197⟩,Z2883⟩,⟨⟨(R u107 Z557 107),(R (R Z4180 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1608,(R Z5735 u93 93),Z1608,Z1608⟩,⟨(R u109 Z2327 109),Z7609,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z980,(R (R (R Z4911 u14 14) u76 76) u78 78),Z980,Z980⟩,⟨Z1859,(R Z6541 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z7743 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3262⟩⟩,⟨⟨⟨Z166,Z3663,Z166,Z166⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5123 u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2052,(R (R Z7083 u24 24) u88 88),Z2052,Z2052⟩,Z2796⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1433,(R (R Z5187 u14 14) u78 78),Z1433,Z1433⟩,⟨(R u107 Z2228 107),(R Z7434 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2949⟩,⟨⟨(R u16 Z726 16),(R Z4524 u93 93),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5818 u112 112),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3104 u92 92)⟩,⟨⟨Z1005,(R Z4979 u76 76),Z1005,Z1005⟩,⟨(R u45 Z1892 45),(R Z6783 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R (R Z7786 u64 64) u94 94),Z2651,Z2651⟩,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1102 22),(R (R Z5061 u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1970,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1970,Z1970⟩,Z2676⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1325,(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),Z1325,Z1325⟩,⟨Z2076,Z7200,Z2076,Z2076⟩,Z2829⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4049 u14 14) u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1534 22),(R Z5280 u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u43 Z2250 43),(R Z7526 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2989⟩,⟨⟨(R u16 Z797 16),(R (R Z4758 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1774,(R (R Z6302 u24 24) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),(R (R Z5078 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1990,(R (R Z6934 u24 24) u88 88),Z1990,Z1990⟩,Z2731⟩,⟨⟨Z309,Z3803,Z309,Z309⟩,⟨Z1382,(R (R Z5159 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7246,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z4148 u14 14) u78 78) u93 93),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1585,(R Z5580 u112 112),Z1585,Z1585⟩,⟨(R u109 Z2313 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z936,Z4859,Z936,Z936⟩,⟨(R u107 Z1827 107),(R (R Z6472 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R (R Z5111 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2028,(R (R Z7000 u64 64) u92 92),Z2028,Z2028⟩,Z2772⟩,⟨⟨Z341,Z3858,Z341,Z341⟩,⟨Z1419,(R (R Z5175 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2203,(R (R Z7411 u24 24) u88 88),Z2203,Z2203⟩,(R Z2891 u88 88)⟩,⟨⟨(R u16 Z576 16),Z4208,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1618,(R Z5756 u112 112),Z1618,Z1618⟩,⟨(R u45 Z2331 45),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z985 u81 81),(R (R (R Z4915 u14 14) u76 76) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1873,(R Z6574 u94 94),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R (R Z7747 u64 64) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3294⟩⟩,⟨⟨⟨Z177,Z3684,Z177,Z177⟩,⟨Z1309,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1309,Z1309⟩,⟨Z2056,(R Z7098 u94 94),Z2056,Z2056⟩,Z2805⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1471,(R (R Z5191 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u107 Z2233 107),(R (R Z7444 u92 92) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2962⟩,⟨⟨Z761,Z4680,Z761,Z761⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5838 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u16 Z2450 16),(R (R (R Z7654 u24 24) u88 88) u94 94),(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1031,(R Z4999 u76 76),Z1031,Z1031⟩,⟨(R u109 Z1925 109),Z6791,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2660,(R Z7826 u64 64),Z2660,Z2660⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨(R u22 Z1112 22),(R (R Z5065 u14 14) u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1976,(R Z6849 u94 94),Z1976,Z1976⟩,Z2680⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1341,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1341,Z1341⟩,⟨Z2082,(R Z7217 u92 92),Z2082,Z2082⟩,Z2834⟩,⟨⟨(R u65 Z440 65),(R Z4060 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1573,(R Z5306 u112 112),Z1573,Z1573⟩,⟨(R u107 Z2271 107),(R Z7534 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2993⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4762 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z6385,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R Z7683 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1185,(R (R Z5084 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1994,(R (R (R Z6972 u24 24) u88 88) u92 92),Z1994,Z1994⟩,Z2746⟩,⟨⟨Z323,Z3820,Z323,Z323⟩,⟨Z1397,(R (R Z5163 u14 14) u78 78),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7255 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2867⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4156 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1590,(R (R Z5658 u93 93) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2317 109),(R Z7578 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z960,Z4876,Z960,Z960⟩,⟨Z1837,(R (R Z6480 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7728,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3241⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨Z1266,(R (R Z5115 u14 14) u78 78),Z1266,Z1266⟩,⟨Z2043,Z7013,Z2043,Z2043⟩,(R Z2782 u86 86)⟩,⟨⟨Z346,Z3862,Z346,Z346⟩,⟨Z1423,(R (R Z5179 u14 14) u78 78),Z1423,Z1423⟩,⟨(R u43 Z2212 43),(R (R Z7426 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z589,Z4240,Z589,Z589⟩,⟨(R Z1622 u93 93),(R Z5791 u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3089⟩,⟨⟨Z991,(R (R (R Z4919 u14 14) u76 76) u78 78),Z991,Z991⟩,⟨Z1880,(R Z6722 u94 94),Z1880,Z1880⟩,⟨Z2628,(R (R Z7768 u64 64) u92 92),Z2628,Z2628⟩,Z3301⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3696,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1313,(R (R Z5131 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2060,(R (R Z7112 u24 24) u88 88),Z2060,Z2060⟩,Z2811⟩,⟨⟨(R u16 Z368 16),Z3884,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1488,Z5225,Z1488,Z1488⟩,⟨(R u107 Z2237 107),(R Z7456 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2973⟩,⟨⟨(R Z774 u80 80),Z4716,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5860,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R (R (R Z7658 u24 24) u88 88) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5015 u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1943,Z6802,Z1943,Z1943⟩,⟨Z2664,(R Z7839 u64 64),Z2664,Z2664⟩,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R Z5047 u76 76) u112 112),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1961,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1961,Z1961⟩,⟨Z2669,(R Z7852 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1318,(R (R Z5136 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2065,(R Z7134 u92 92),Z2065,Z2065⟩,Z2819⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3984,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u22 Z1521 22),Z5248,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2242,Z7498,Z2242,Z2242⟩,Z2982⟩,⟨⟨(R u16 Z784 16),(R Z4747 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,(R (R Z6054 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1159,(R (R Z5070 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1983,Z6865,Z1983,Z1983⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3769,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z5152 u14 14) u78 78) u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2094,(R (R (R Z7229 u24 24) u88 88) u94 94),Z2094,Z2094⟩,Z2839⟩,⟨⟨Z459,(R (R Z4104 u76 76) u112 112),Z459,Z459⟩,⟨Z1578,(R (R Z5537 u93 93) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2300 45),(R (R Z7567 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2998⟩,⟨⟨Z924,(R (R Z4767 u14 14) u78 78),Z924,Z924⟩,⟨(R u43 Z1792 43),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R (R Z7688 u92 92) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1190,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1190,Z1190⟩,⟨Z2012,(R (R Z6977 u24 24) u88 88),Z2012,Z2012⟩,(R u22 Z2752 22)⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨(R Z1409 u92 92),(R (R Z5168 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2177,(R Z7271 u64 64),Z2177,Z2177⟩,Z2877⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,(R Z5716 u93 93),Z1605,Z1605⟩,⟨(R u109 Z2324 109),(R Z7595 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3061⟩,⟨⟨Z971,(R (R (R Z4908 u14 14) u76 76) u78 78),Z971,Z971⟩,⟨Z1853,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1853,Z1853⟩,⟨Z2600,(R (R Z7737 u92 92) u94 94),Z2600,Z2600⟩,Z3258⟩⟩,⟨⟨⟨Z162,Z3649,Z162,Z162⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5120 u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2049,(R Z7036 u64 64),Z2049,Z2049⟩,Z2787⟩,⟨⟨Z351,Z3873,Z351,Z351⟩,⟨Z1430,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R (R Z7431 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2942⟩,⟨⟨(R u109 Z659 109),(R Z4404 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u16 Z1637 16),Z5803,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3101 u92 92)⟩,⟨⟨Z999,(R Z4933 u76 76),Z999,Z999⟩,⟨Z1888,(R Z6755 u94 94),Z1888,Z1888⟩,⟨Z2647,(R (R Z7781 u64 64) u94 94),Z2647,Z2647⟩,(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3405,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R Z5057 u14 14) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1966,(R (R Z6824 u24 24) u88 88),Z1966,Z1966⟩,Z2673⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1322,Z1322⟩,⟨Z2069,Z7191,Z2069,Z2069⟩,Z2823⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4036,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u22 Z1528 22),(R (R Z5263 u93 93) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2247 43),(R (R Z7508 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2986⟩,⟨⟨(R u16 Z794 16),(R (R Z4755 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1770,(R (R Z6188 u24 24) u88 88),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R (R Z5075 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1987,(R (R Z6905 u24 24) u88 88),Z1987,Z1987⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3794,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1360,(R (R Z5156 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2101 u112 112),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2846⟩,⟨⟨(R Z485 u14 14),(R (R Z4136 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1582,(R Z5567 u112 112),Z1582,Z1582⟩,⟨(R u45 Z2309 45),(R (R Z7571 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z4791,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R u107 Z1815 107),(R (R Z6466 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3599,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R (R Z5108 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2020,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2020,Z2020⟩,Z2763⟩,⟨⟨Z335,Z3831,Z335,Z335⟩,⟨Z1416,(R (R Z5172 u14 14) u78 78),Z1416,Z1416⟩,⟨Z2200,(R (R Z7399 u24 24) u88 88),Z2200,Z2200⟩,(R Z2888 u88 88)⟩,⟨⟨(R u107 Z558 107),(R (R Z4184 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1615,(R (R Z5746 u93 93) u112 112),Z1615,Z1615⟩,⟨(R u109 Z2328 109),(R Z7611 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z981,(R (R (R Z4912 u14 14) u76 76) u78 78),Z981,Z981⟩,⟨Z1861,(R (R Z6565 u64 64) u92 92),Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R Z7744 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3263⟩⟩,⟨⟨⟨Z167,Z3671,Z167,Z167⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5124 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2053,(R Z7086 u94 94),Z2053,Z2053⟩,Z2797⟩,⟨⟨(R u16 Z355 16),Z3877,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1434,(R (R Z5188 u14 14) u78 78),Z1434,Z1434⟩,⟨(R u107 Z2229 107),(R Z7435 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2957⟩,⟨⟨(R u16 Z729 16),(R Z4532 u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5819,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3105⟩,⟨⟨Z1009,(R (R Z4986 u76 76) u112 112),Z1009,Z1009⟩,⟨Z1913,(R Z6784 u94 94),Z1913,Z1913⟩,⟨Z2653,(R (R Z7790 u64 64) u94 94),Z2653,Z2653⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1103 22),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1972,(R (R Z6839 u92 92) u94 94),Z1972,Z1972⟩,Z2677⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1326,(R (R (R Z5144 u14 14) u78 78) u93 93),Z1326,Z1326⟩,⟨Z2078,(R Z7201 u64 64),Z2078,Z2078⟩,Z2830⟩,⟨⟨(R u1 Z417 1),(R (R (R Z4051 u14 14) u76 76) u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u22 Z1537 22),Z5288,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u43 Z2251 43),(R (R Z7530 u64 64) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2990⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4759 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1775,(R (R Z6304 u24 24) u88 88),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),(R (R Z5080 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1991,(R (R Z6947 u24 24) u88 88),Z1991,Z1991⟩,Z2734⟩,⟨⟨Z310,Z3811,Z310,Z310⟩,⟨Z1383,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4149 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1586,(R Z5602 u93 93),Z1586,Z1586⟩,⟨(R u109 Z2314 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z941,(R Z4863 u112 112),Z941,Z941⟩,⟨(R u107 Z1828 107),(R (R Z6477 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z7709,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R (R Z5112 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(R Z7002 u94 94),Z2035,Z2035⟩,Z2774⟩,⟨⟨Z342,Z3859,Z342,Z342⟩,⟨Z1420,(R (R Z5176 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2204,(R (R Z7423 u24 24) u88 88),Z2204,Z2204⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z577 16),Z4224,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1619 u93 93),Z5757,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7634 u24 24) u88 88) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3079⟩,⟨⟨(R Z986 u81 81),(R (R (R (R Z4916 u14 14) u76 76) u78 78) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1875,(R Z6594 u94 94),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R (R Z7753 u64 64) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3295⟩⟩,⟨⟨⟨Z179,Z3686,Z179,Z179⟩,⟨Z1310,(R (R Z5128 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2057,(R (R (R Z7108 u24 24) u88 88) u92 92),Z2057,Z2057⟩,Z2807⟩,⟨⟨(R u16 Z362 16),Z3881,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1472,(R (R Z5192 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u107 Z2234 107),(R Z7448 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2965⟩,⟨⟨Z764,Z4684,Z764,Z764⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5839,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u16 Z2453 16),(R (R (R Z7655 u24 24) u88 88) u94 94),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5001 u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z6794 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,Z7828,Z2661,Z2661⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3471,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1113 22),(R (R Z5066 u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1979,(R Z6850 u94 94),Z1979,Z1979⟩,(R u49 Z2682 49)⟩,⟨⟨(R u22 Z263 22),Z3763,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1342,(R (R Z5148 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2085,Z7225,Z2085,Z2085⟩,Z2835⟩,⟨⟨(R u65 Z443 65),(R Z4068 u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1574,Z5333,Z1574,Z1574⟩,⟨(R u107 Z2276 107),(R (R Z7538 u64 64) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2994⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R Z6401 u24 24) u88 88),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R (R Z5085 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1995,(R (R (R Z6973 u24 24) u88 88) u94 94),Z1995,Z1995⟩,(R u22 Z2747 22)⟩,⟨⟨Z324,Z3821,Z324,Z324⟩,⟨Z1403,(R (R Z5164 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2171,(R (R Z7256 u64 64) u92 92),Z2171,Z2171⟩,Z2868⟩,⟨⟨(R u43 Z519 43),(R (R Z4160 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1591,(R Z5661 u93 93),Z1591,Z1591⟩,⟨(R u109 Z2320 109),Z7585,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z967,(R Z4894 u112 112),Z967,Z967⟩,⟨Z1838,(R (R Z6482 u24 24) u88 88),Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R (R Z7733 u92 92) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3242⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z1278,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1278,Z1278⟩,⟨Z2044,(R Z7021 u64 64),Z2044,Z2044⟩,(R Z2783 u86 86)⟩,⟨⟨Z347,Z3863,Z347,Z347⟩,⟨Z1425,(R (R Z5180 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u43 Z2213 43),(R (R Z7427 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z618,Z4244,Z618,Z618⟩,⟨(R Z1624 u93 93),Z5792,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7643 u24 24) u88 88) u92 92) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3090⟩,⟨⟨Z992,(R (R (R Z4920 u14 14) u76 76) u78 78),Z992,Z992⟩,⟨Z1884,(R Z6730 u64 64),Z1884,Z1884⟩,⟨Z2633,(R Z7773 u94 94),Z2633,Z2633⟩,Z3303⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3707,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1314,(R (R Z5132 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2061,(R (R Z7114 u24 24) u88 88),Z2061,Z2061⟩,Z2812⟩,⟨⟨(R u16 Z371 16),Z3885,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1489,Z5229,Z1489,Z1489⟩,⟨(R u107 Z2238 107),(R Z7459 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2975⟩,⟨⟨(R Z775 u80 80),Z4724,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5863 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5032 u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1950,(R (R Z6806 u24 24) u88 88),Z1950,Z1950⟩,⟨Z2665,(R Z7841 u64 64),Z2665,Z2665⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z5048 u76 76) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1962,(R (R (R Z6820 u24 24) u88 88) u94 94),Z1962,Z1962⟩,Z2670⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1319,(R (R Z5137 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2066,(R Z7137 u94 94),Z2066,Z2066⟩,Z2820⟩,⟨⟨(R Z401 u80 80),Z3988,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1523,(R Z5253 u112 112),Z1523,Z1523⟩,⟨(R u43 Z2243 43),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2983⟩,⟨⟨(R u16 Z785 16),(R (R Z4751 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1756,(R (R Z6056 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,(R (R Z5071 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1984,(R Z6880 u64 64),Z1984,Z1984⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z296 u86 86),Z3774,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5153 u14 14) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2096 u112 112),(R (R Z7234 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2840⟩,⟨⟨Z474,(R Z4116 u76 76),Z474,Z474⟩,⟨Z1579,(R Z5539 u93 93),Z1579,Z1579⟩,⟨(R u45 Z2301 45),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2999⟩,⟨⟨Z929,Z4768,Z929,Z929⟩,⟨(R u43 Z1793 43),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),(R Z7689 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1191,(R (R Z5105 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2015,(R (R Z6978 u24 24) u88 88),Z2015,Z2015⟩,(R u22 Z2754 22)⟩,⟨⟨Z332,Z3828,Z332,Z332⟩,⟨(R Z1410 u92 92),(R (R Z5169 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2178,(R Z7282 u64 64),Z2178,Z2178⟩,Z2878⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1606,(R Z5722 u93 93),Z1606,Z1606⟩,⟨(R u109 Z2325 109),(R Z7597 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3067⟩,⟨⟨Z972,(R (R (R Z4909 u14 14) u76 76) u78 78),Z972,Z972⟩,⟨Z1856,(R (R Z6533 u92 92) u94 94),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z7739 u92 92) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3260⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5121 u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2050,(R (R Z7041 u24 24) u88 88),Z2050,Z2050⟩,Z2790⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨Z1431,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1431,Z1431⟩,⟨(R u107 Z2226 107),(R (R Z7432 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2946⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4408,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5807 u112 112),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z1003,(R (R Z4947 u76 76) u112 112),Z1003,Z1003⟩,⟨Z1889,Z6760,Z1889,Z1889⟩,⟨Z2648,(R Z7782 u94 94),Z2648,Z2648⟩,(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1100 22),(R (R Z5059 u14 14) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1967,(R (R Z6825 u24 24) u88 88),Z1967,Z1967⟩,Z2674⟩,⟨⟨(R u65 Z231 65),Z3737,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1323,(R (R (R Z5141 u14 14) u78 78) u93 93),Z1323,Z1323⟩,⟨Z2072,(R Z7192 u92 92),Z2072,Z2072⟩,Z2827⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4040,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u22 Z1530 22),(R Z5267 u93 93),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u43 Z2248 43),(R (R Z7509 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2987⟩,⟨⟨(R u16 Z795 16),(R (R Z4756 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1771,(R Z6198 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R (R Z5076 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1988,(R Z6908 u94 94),Z1988,Z1988⟩,(R u113 Z2725 113)⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1362,(R (R Z5157 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7239 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2852⟩,⟨⟨Z495,(R (R Z4140 u14 14) u78 78),Z495,Z495⟩,⟨Z1583,(R Z5572 u112 112),Z1583,Z1583⟩,⟨(R u45 Z2311 45),(R (R Z7572 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z933 u81 81),(R Z4794 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u107 Z1818 107),(R (R Z6468 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z7697 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3604,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R (R Z5109 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2021,(R Z6993 u92 92),Z2021,Z2021⟩,Z2768⟩,⟨⟨Z336,Z3849,Z336,Z336⟩,⟨Z1417,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1417,Z1417⟩,⟨Z2201,(R Z7402 u94 94),Z2201,Z2201⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z559 u76 76),(R (R Z4188 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1616,(R Z5750 u93 93),Z1616,Z1616⟩,⟨Z2329,Z7618,Z2329,Z2329⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z983 u81 81),(R (R (R Z4913 u14 14) u76 76) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1862,(R (R Z6568 u64 64) u92 92),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z7745 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3291⟩⟩,⟨⟨⟨Z173,Z3672,Z173,Z173⟩,⟨Z1307,(R (R Z5125 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2054,Z7092,Z2054,Z2054⟩,Z2801⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨Z1437,(R (R Z5189 u14 14) u78 78),Z1437,Z1437⟩,⟨(R u107 Z2230 107),Z7442,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2958⟩,⟨⟨(R u16 Z732 16),(R Z4544 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5828 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7652 u24 24) u88 88) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1018,(R (R Z4991 u76 76) u93 93),Z1018,Z1018⟩,⟨(R u109 Z1918 109),Z6786,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2654,(R (R Z7796 u64 64) u94 94),Z2654,Z2654⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1104 22),(R (R Z5063 u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1973,(R Z6843 u92 92),Z1973,Z1973⟩,Z2678⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1327,Z1327⟩,⟨Z2079,(R (R Z7215 u24 24) u88 88),Z2079,Z2079⟩,Z2831⟩,⟨⟨Z429,(R (R (R Z4052 u14 14) u76 76) u78 78),Z429,Z429⟩,⟨(R Z1542 u14 14),(R Z5293 u112 112),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u43 Z2252 43),(R Z7531 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2991⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4760 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1777,(R (R Z6353 u24 24) u88 88),Z1777,Z1777⟩,⟨(R u113 Z2518 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),(R (R Z5082 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1992,(R Z6949 u92 92),Z1992,Z1992⟩,Z2737⟩,⟨⟨Z320,Z3816,Z320,Z320⟩,⟨Z1384,(R (R Z5161 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7248 u92 92) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4151 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1587,Z5611,Z1587,Z1587⟩,⟨(R u109 Z2315 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z954,Z4864,Z954,Z954⟩,⟨(R u107 Z1830 107),(R (R Z6478 u24 24) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z7711 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5113 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2038,(R Z7004 u94 94),Z2038,Z2038⟩,Z2777⟩,⟨⟨Z343,Z3860,Z343,Z343⟩,⟨Z1421,(R (R Z5177 u14 14) u78 78),Z1421,Z1421⟩,⟨Z2205,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2205,Z2205⟩,(R u49 Z2902 49)⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨(R Z1620 u93 93),(R Z5779 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 Z2334 45),(R (R Z7639 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3080⟩,⟨⟨(R Z988 u81 81),(R (R (R Z4917 u14 14) u76 76) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1876,(R (R Z6598 u64 64) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R Z7764 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3297⟩⟩,⟨⟨⟨Z180,Z3690,Z180,Z180⟩,⟨Z1311,(R (R Z5129 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2058,(R (R (R Z7109 u24 24) u88 88) u94 94),Z2058,Z2058⟩,Z2809⟩,⟨⟨(R u16 Z364 16),Z3882,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1473,(R Z5203 u112 112),Z1473,Z1473⟩,⟨(R u107 Z2235 107),(R Z7451 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2968⟩,⟨⟨(R Z772 u80 80),Z4688,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5843 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),(R (R (R Z7656 u24 24) u88 88) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5002 u76 76) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1931 109),(R Z6797 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R Z7829 u64 64),Z2662,Z2662⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1114 22),(R (R Z5067 u14 14) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1980,(R Z6851 u94 94),Z1980,Z1980⟩,Z2705⟩,⟨⟨(R Z269 u14 14),Z3764,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1343,(R (R Z5149 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2087,(R Z7226 u64 64),Z2087,Z2087⟩,Z2836⟩,⟨⟨(R u65 Z446 65),(R Z4076 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1575,(R Z5335 u112 112),Z1575,Z1575⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7545 u64 64),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z2995⟩,⟨⟨(R u22 Z894 22),(R (R Z4764 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1782,(R (R Z6402 u24 24) u88 88),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R (R Z7685 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R (R Z5086 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1996,(R (R Z6974 u24 24) u88 88),Z1996,Z1996⟩,Z2748⟩,⟨⟨Z328,Z3823,Z328,Z328⟩,⟨Z1404,(R (R Z5165 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2174,(R Z7263 u94 94),Z2174,Z2174⟩,Z2869⟩,⟨⟨(R u43 Z522 43),(R (R Z4164 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1592,(R Z5662 u93 93),Z1592,Z1592⟩,⟨(R u109 Z2321 109),Z7586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z968,(R (R (R Z4904 u14 14) u76 76) u78 78),Z968,Z968⟩,⟨Z1843,(R (R Z6484 u24 24) u88 88),Z1843,Z1843⟩,⟨(R u49 Z2586 49),(R (R Z7734 u92 92) u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3244⟩⟩,⟨⟨⟨Z159,Z3633,Z159,Z159⟩,⟨Z1283,(R (R Z5117 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2046,Z7022,Z2046,Z2046⟩,(R Z2784 u86 86)⟩,⟨⟨Z348,Z3864,Z348,Z348⟩,⟨Z1426,(R (R Z5181 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u43 Z2222 43),(R (R Z7428 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u45 Z634 45),Z4248,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1625,Z5796,Z1625,Z1625⟩,⟨(R u109 Z2361 109),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3095⟩,⟨⟨Z993,(R Z4921 u76 76),Z993,Z993⟩,⟨Z1885,(R (R Z6736 u24 24) u88 88),Z1885,Z1885⟩,⟨Z2636,(R (R Z7775 u64 64) u94 94),Z2636,Z2636⟩,Z3305⟩⟩,⟨⟨⟨Z190,Z3708,Z190,Z190⟩,⟨Z1315,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1315,Z1315⟩,⟨Z2062,(R (R Z7116 u24 24) u88 88),Z2062,Z2062⟩,Z2815⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨Z1490,(R Z5230 u112 112),Z1490,Z1490⟩,⟨(R u107 Z2239 107),(R (R Z7460 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2976⟩,⟨⟨Z776,(R (R (R Z4733 u14 14) u76 76) u78 78),Z776,Z776⟩,⟨Z1731,(R (R Z5981 u24 24) u88 88),Z1731,Z1731⟩,⟨(R u49 Z2497 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1042,(R Z5034 u76 76),Z1042,Z1042⟩,⟨Z1955,(R Z6808 u92 92),Z1955,Z1955⟩,⟨Z2666,(R Z7845 u64 64),Z2666,Z2666⟩,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29847 ok29847)
