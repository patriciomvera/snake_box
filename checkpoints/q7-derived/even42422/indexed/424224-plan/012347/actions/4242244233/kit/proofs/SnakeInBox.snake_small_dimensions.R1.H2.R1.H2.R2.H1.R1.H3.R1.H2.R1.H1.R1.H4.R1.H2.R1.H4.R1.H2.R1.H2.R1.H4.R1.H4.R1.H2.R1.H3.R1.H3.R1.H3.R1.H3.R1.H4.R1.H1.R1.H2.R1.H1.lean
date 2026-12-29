import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s27041 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218393) (lf 3589) (lf 3589)) (node (lf 10280715588487714) (lf 27429214266) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 16794286645) (lf 6908250634084366) (lf 16794286645) (lf 16794286645)) (lf 117411)) (node (node (lf 27015844487) (lf 218455) (lf 27015844487) (lf 27015844487)) (node (lf 6051088909) (lf 8949361647578164) (lf 6051088909) (lf 6051088909)) (node (lf 35395) (lf 8597103459721252) (lf 35395) (lf 35395)) (lf 121453)) (node (node (lf 23529856651) (lf 102435) (lf 23529856651) (lf 23529856651)) (node (lf 32128196267) (lf 6694669693491208) (lf 32128196267) (lf 32128196267)) (node (lf 27567950477) (lf 8390121199556650) (lf 27567950477) (lf 27567950477)) (lf 125557)) (node (node (lf 28635900563) (lf 27420301336) (lf 28635900563) (lf 28635900563)) (node (lf 10840916898629652) (lf 7328126371634188) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 45639) (lf 16386402865212) (lf 45639) (lf 45639)) (lf 34426189036))) (node (node (node (lf 99975) (lf 207147) (lf 99975) (lf 99975)) (node (lf 48062119) (lf 27702369356) (lf 48062119) (lf 48062119)) (node (lf 8740691487) (lf 6274108103346196) (lf 8740691487) (lf 8740691487)) (lf 28625477)) (node (node (lf 11278859) (lf 216433) (lf 11278859) (lf 11278859)) (node (lf 23801976461) (lf 8881056097806400) (lf 23801976461) (lf 23801976461)) (node (lf 8036632798268098) (lf 8598065532402724) (lf 8036632798268098) (lf 8036632798268098)) (lf 17349179197612)) (node (node (lf 6581132813) (lf 14044992935988) (lf 6581132813) (lf 6581132813)) (node (lf 17064495) (lf 5992631513925640) (lf 17064495) (lf 17064495)) (node (lf 28105873095) (lf 8175854674803760) (lf 28105873095) (lf 28105873095)) (lf 17350255028404)) (node (node (lf 41759383) (lf 24469072926) (lf 41759383) (lf 41759383)) (node (lf 10915272581729302) (lf 11426239368204) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 126615) (lf 9023580830489668) (lf 126615) (lf 126615)) (lf 34290392767))) (node (node (node (lf 37032581) (lf 212283) (lf 37032581) (lf 37032581)) (node (lf 119461) (lf 13767290674206) (lf 119461) (lf 119461)) (node (lf 25954186927) (lf 7330601346556948) (lf 25954186927) (lf 25954186927)) (lf 27577895)) (node (node (lf 9434640309031940) (lf 212349) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 6589011495) (lf 14523470733332) (lf 6589011495) (lf 6589011495)) (node (lf 31327621831) (lf 16240104994854) (lf 31327621831) (lf 31327621831)) (lf 16455422287022)) (node (node (lf 10884489737) (lf 27418204176) (lf 10884489737) (lf 10884489737)) (node (lf 13217941772432) (lf 6908249828777992) (lf 13217941772432) (lf 13217941772432)) (node (lf 10892384785) (lf 8601228238968880) (lf 10892384785) (lf 10892384785)) (lf 25855734114392)) (node (node (lf 15482395) (lf 27693980716) (lf 15482395) (lf 15482395)) (node (lf 98969) (lf 8385994004389900) (lf 98969) (lf 98969)) (lf 63003) (lf 66113))) (node (node (node (lf 37556871) (lf 200005) (lf 37556871) (lf 37556871)) (node (lf 31587130027) (lf 7471891813004332) (lf 31587130027) (lf 31587130027)) (node (lf 8950050334534830) (lf 11429460593700) (lf 8950050334534830) (lf 8950050334534830)) (lf 61197001)) (node (node (lf 10611335695) (lf 51191824) (lf 10611335695) (lf 10611335695)) (node (lf 14910508559) (lf 17620550615082) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 8315766725174314) (lf 54368971) (lf 54368971)) (lf 28615217)) (node (node (lf 14317311564940) (lf 6556269740055568) (lf 14317311564940) (lf 14317311564940)) (node (lf 6556824359486610) (lf 8175849306094600) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 108227) (lf 13494536666172) (lf 108227) (lf 108227)) (lf 65922747)) (node (node (lf 13078081645710) (lf 25817022516) (lf 13078081645710) (lf 13078081645710)) (node (lf 33738815147) (lf 8319473550413836) (lf 33738815147) (lf 33738815147)) (lf 67219664) (lf 201993)))) (node (node (node (node (lf 34311) (lf 199973) (lf 34311) (lf 34311)) (node (lf 47536805) (lf 34140126266) (lf 47536805) (lf 47536805)) (node (lf 5696917197384345644) (lf 9019312975142926) (lf 5696917197384345644) (lf 5696917197384345644)) (lf 118435)) (node (node (lf 20573393541) (lf 207763) (lf 20573393541) (lf 20573393541)) (node (lf 14641550861) (lf 7262023603230772) (lf 14641550861) (lf 14641550861)) (node (lf 100933) (lf 7330603494040612) (lf 100933) (lf 100933)) (lf 32823853)) (node (node (lf 27824823943) (lf 53577292) (lf 27824823943) (lf 27824823943)) (node (lf 32123997839) (lf 8313150821636104) (lf 32123997839) (lf 32123997839)) (node (lf 31864494733) (lf 7330605104653360) (lf 31864494733) (lf 31864494733)) (lf 30714421)) (node (node (lf 12389946041476) (lf 34131213336) (lf 12389946041476) (lf 12389946041476)) (node (lf 64318131) (lf 10189288777740) (lf 64318131) (lf 64318131)) (node (lf 36375) (lf 17623895038012) (lf 36375) (lf 36375)) (lf 17347436095))) (node (node (node (lf 83603) (lf 198961) (lf 83603) (lf 83603)) (node (lf 60640903) (lf 28508203086) (lf 60640903) (lf 60640903)) (node (lf 8471211551) (lf 8596276678510612) (lf 8471211551) (lf 8471211551)) (lf 26511909)) (node (node (lf 44898955) (lf 205173) (lf 44898955) (lf 44898955)) (node (lf 31855040141) (lf 14522662278152) (lf 31855040141) (lf 31855040141)) (node (lf 8036632797480068) (lf 8599302482993188) (lf 8036632797480068) (lf 8036632797480068)) (lf 122479)) (node (node (lf 10876100105) (lf 17480969944128) (lf 10876100105) (lf 10876100105)) (node (lf 17064465) (lf 6907425195051016) (lf 17064465) (lf 17064465)) (node (lf 32132931215) (lf 7331842055243824) (lf 32132931215) (lf 32132931215)) (lf 61043)) (node (node (lf 48049811) (lf 27421874206) (lf 48049811) (lf 48049811)) (node (lf 64843443) (lf 6696731814679564) (lf 64843443) (lf 64843443)) (node (lf 23374361) (lf 8390126299830352) (lf 23374361) (lf 23374361)) (lf 17626476174526))) (node (node (node (lf 43326085) (lf 205117) (lf 43326085) (lf 43326085)) (node (lf 61170313) (lf 6768202486936606) (lf 61170313) (lf 61170313)) (node (lf 34276212383) (lf 13488899520532) (lf 34276212383) (lf 34276212383)) (lf 61198023)) (node (node (lf 23257750149) (lf 219517) (lf 23257750149) (lf 23257750149)) (node (lf 8468586023) (lf 16246159497252) (lf 8468586023) (lf 8468586023)) (node (lf 28104297097) (lf 8599302751428646) (lf 28104297097) (lf 28104297097)) (lf 33873517)) (node (node (lf 23794622093) (lf 34129116176) (lf 23794622093) (lf 23794622093)) (node (lf 15450532403) (lf 8385993467518984) (lf 15450532403) (lf 15450532403)) (node (lf 54894285) (lf 13080607619122) (lf 54894285) (lf 54894285)) (lf 33356411)) (node (node (lf 49100435) (lf 24204830766) (lf 49100435) (lf 49100435)) (node (lf 8471737899) (lf 13075507345420) (lf 8471737899) (lf 8471737899)) (lf 108187) (lf 67500737))) (node (node (node (lf 52240007) (lf 211277) (lf 52240007) (lf 52240007)) (node (lf 31590276779) (lf 7471479764576302) (lf 31590276779) (lf 31590276779)) (node (lf 8740698673) (lf 6696735035905060) (lf 8740698673) (lf 8740698673)) (lf 28628523)) (node (node (lf 4866635141830415366) (lf 42810398) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 23802500751) (lf 16795918460976) (lf 23802500751) (lf 23802500751)) (node (lf 105037) (lf 14316489177130) (lf 105037) (lf 105037)) (lf 12956659814027344)) (node (node (lf 13380115) (lf 6768200607888400) (lf 13380115) (lf 13380115)) (node (lf 8527424342803602) (lf 8388192490790920) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15727897109) (lf 16793084132412) (lf 15727897109) (lf 15727897109)) (lf 17346910781)) (node (node (lf 17052177) (lf 28501387316) (lf 17052177) (lf 17052177)) (node (lf 17205419664554) (lf 6202639041701902) (lf 17205419664554) (lf 17205419664554)) (lf 67219664) (lf 203021)))) (node (node (node (node (lf 69253) (lf 208165) (lf 69253) (lf 69253)) (node (lf 8034429470852228) (lf 28504533056) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 97855) (lf 16236883769358) (lf 97855) (lf 97855)) (lf 124611)) (node (node (lf 52761221) (lf 202083) (lf 52761221) (lf 52761221)) (node (lf 8200149517) (lf 17481638411318) (lf 8200149517) (lf 8200149517)) (node (lf 11406619796866052) (lf 13491047004196) (lf 11406619796866052) (lf 11406619796866052)) (lf 34019333837)) (node (node (lf 7258857692533894) (lf 55674452) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8385998717799566) (lf 5780013451320328) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 16245767640204) (lf 14317294483504) (lf 16245767640204) (lf 16245767640204)) (lf 34021435061)) (node (node (lf 14592727393412) (lf 6768201681630232) (lf 14592727393412) (lf 14592727393412)) (node (lf 64318117) (lf 11288800413708) (lf 64318117) (lf 64318117)) (node (lf 111303) (lf 8319480261300286) (lf 111303) (lf 111303)) (lf 6886012573489609790))) (node (node (node (lf 3412485) (lf 199987) (lf 3412485) (lf 3412485)) (node (lf 61170343) (lf 34146942036) (lf 61170343) (lf 61170343)) (node (lf 17062196767) (lf 6204151675507732) (lf 17062196767) (lf 17062196767)) (lf 64346853)) (node (node (lf 53288587) (lf 213369) (lf 53288587) (lf 53288587)) (node (lf 31855037069) (lf 14521858017292) (lf 31855037069) (lf 31855037069)) (node (lf 54366919) (lf 8601226628356132) (lf 54366919) (lf 54366919)) (lf 17074789935)) (node (node (lf 4463113) (lf 21244165136) (lf 4463113) (lf 4463113)) (node (lf 23802501777) (lf 7329775102217224) (lf 23802501777) (lf 23802501777)) (node (lf 32132402831) (lf 8317829114798128) (lf 32132402831) (lf 32132402831)) (lf 66973427)) (node (node (lf 78361) (lf 34132786206) (lf 78361) (lf 78361)) (node (lf 8668436843023510) (lf 8385581687526412) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 56994457) (lf 8390129521055848) (lf 56994457) (lf 56994457)) (lf 33881725))) (node (node (node (lf 51726981) (lf 209815) (lf 51726981) (lf 51726981)) (node (lf 7931189803) (lf 17481632119838) (lf 7931189803) (lf 7931189803)) (node (lf 25684696735) (lf 16787446986772) (lf 25684696735) (lf 25684696735)) (lf 62770855)) (node (node (lf 11839114384516) (lf 213375) (lf 11839114384516) (lf 11839114384516)) (node (lf 14914708015) (lf 14523744937002) (lf 14914708015) (lf 14914708015)) (node (lf 31329723081) (lf 12117460672554) (lf 31329723081) (lf 31329723081)) (lf 29151825)) (node (node (lf 28097979023) (lf 8947707548285968) (lf 28097979023) (lf 28097979023)) (node (lf 24609384083) (lf 8386130906473480) (lf 24609384083) (lf 24609384083)) (node (lf 54894225) (lf 16791473518642) (lf 54894225) (lf 54894225)) (lf 33355323)) (node (node (lf 16530959) (lf 52517934) (lf 16530959) (lf 16530959)) (node (lf 16524801579) (lf 16236615333900) (lf 16524801579) (lf 16524801579)) (lf 33609585818) (lf 201607))) (node (node (node (lf 70153) (lf 210255) (lf 70153) (lf 70153)) (node (lf 8245948021818506) (lf 6768204634420270) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 17331157553) (lf 8385584908751908) (lf 17331157553) (lf 17331157553)) (lf 65919723)) (node (node (lf 23526186635) (lf 47793718) (lf 23526186635) (lf 23526186635)) (node (lf 32124526247) (lf 32779576892) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283113540) (lf 16790399776810) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 124531)) (node (node (lf 47001235) (lf 21246262296) (lf 47001235) (lf 47001235)) (node (lf 15719492147) (lf 8601222870259720) (lf 15719492147) (lf 15719492147)) (node (lf 29181184661) (lf 16381571008572) (lf 29181184661) (lf 29181184661)) (lf 6849983639570135100)) (node (node (lf 22051) (lf 25817546806) (lf 22051) (lf 22051)) (node (lf 8809174868251802) (lf 6203875992292366) (lf 8809174868251802) (lf 8809174868251802)) (lf 58983) (lf 203023)))) (node (node (node (node (lf 99973) (lf 207143) (lf 99973) (lf 99973)) (node (lf 10351222040579618) (lf 54104142) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 17062723131) (lf 8319473818849294) (lf 17062723131) (lf 17062723131)) (lf 28627557)) (node (node (lf 52769417) (lf 205711) (lf 52769417) (lf 52769417)) (node (lf 14645746213) (lf 8950049647657018) (lf 14645746213) (lf 14645746213)) (node (lf 30791799493) (lf 16377276037156) (lf 30791799493) (lf 30791799493)) (lf 34019330733)) (node (node (lf 7259959083209862) (lf 66684542) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 90673) (lf 6694807132445704) (lf 90673) (lf 90673)) (node (lf 6020685853485732934) (lf 16791205083184) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34021419701)) (node (node (lf 14430743) (lf 17481630546968) (lf 14430743) (lf 14430743)) (node (lf 93751) (lf 8174063136557068) (lf 93751) (lf 93751)) (node (lf 126675) (lf 8599306777960516) (lf 126675) (lf 126675)) (lf 34560929519))) (node (node (node (lf 9705989) (lf 210231) (lf 9705989) (lf 9705989)) (node (lf 90789) (lf 6345165384997918) (lf 90789) (lf 90789)) (node (lf 17062190623) (lf 7330463907602452) (lf 17062190623) (lf 17062190623)) (lf 64342693)) (node (node (lf 10346568203) (lf 221561) (lf 10346568203) (lf 10346568203)) (node (lf 16241464267916) (lf 16246153205772) (lf 16241464267916) (lf 16241464267916)) (node (lf 54365831) (lf 8596691411293222) (lf 54365831) (lf 54365831)) (lf 34288291503)) (node (node (lf 21242381) (lf 24465402896) (lf 21242381) (lf 21242381)) (node (lf 50684589) (lf 8315212405953544) (lf 50684589) (lf 50684589)) (node (lf 16383207115918) (lf 8389847126954032) (lf 16383207115918) (lf 16383207115918)) (lf 64868023)) (node (node (lf 40184457) (lf 25009615916) (lf 40184457) (lf 40184457)) (node (lf 93849) (lf 6697144131543052) (lf 93849) (lf 93849)) (node (lf 47691) (lf 9023586199198828) (lf 47691) (lf 47691)) (lf 33881665))) (node (node (node (lf 10228231) (lf 217409) (lf 10228231) (lf 10228231)) (node (lf 5372024290913567754) (lf 8948810818018348) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34275684015) (lf 8600949602963476) (lf 34275684015) (lf 34275684015)) (lf 119401)) (node (node (lf 14041895736452) (lf 221567) (lf 14041895736452) (lf 14041895736452)) (node (lf 14914706987) (lf 15971283161130) (lf 14914706987) (lf 14914706987)) (node (lf 8177644761352328) (lf 8315629286219818) (lf 8177644761352328) (lf 8177644761352328)) (lf 33872489)) (node (node (lf 28097979017) (lf 7259819748120592) (lf 28097979017) (lf 28097979017)) (node (lf 25146779283) (lf 16236078462984) (lf 25146779283) (lf 25146779283)) (node (lf 54891153) (lf 9020279879662642) (lf 54891153) (lf 54891153)) (lf 66451131)) (node (node (lf 21381065870) (lf 33868544046) (lf 21381065870) (lf 21381065870)) (node (lf 25684698795) (lf 8175849842965516) (lf 25684698795) (lf 25684698795)) (lf 48719) (lf 207763))) (node (node (node (lf 18145165446148) (lf 211285) (lf 18145165446148) (lf 18145165446148)) (node (lf 8200149547) (lf 13768370187316) (lf 8200149547) (lf 8200149547)) (node (lf 50691761) (lf 7330466055086116) (lf 50691761) (lf 50691761)) (lf 62772939)) (node (node (lf 27821153927) (lf 50364451) (lf 27821153927) (lf 27821153927)) (node (lf 25681548967) (lf 5779876012365832) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283110412) (lf 9020278805920810) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 64349875)) (node (node (lf 11422413333) (lf 24467500056) (lf 11422413333) (lf 11422413333)) (node (lf 8201194005) (lf 6202226456402956) (lf 8201194005) (lf 8201194005)) (node (lf 14872050501780) (lf 16383181627452) (lf 14872050501780) (lf 14872050501780)) (lf 34560407277)) (node (node (lf 87715) (lf 33870641206) (lf 87715) (lf 87715)) (node (lf 8202775085) (lf 8315213211259918) (lf 8202775085) (lf 8202775085)) (lf 118501) (lf 202005))))) (node (node (node (node (node (lf 5637) (lf 210207) (lf 5637) (lf 5637)) (node (lf 10280714512909316) (lf 27697650746) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 16794286637) (lf 7330463102296078) (lf 16794286637) (lf 16794286637)) (lf 120551)) (node (node (lf 40178311) (lf 210267) (lf 40178311) (lf 40178311)) (node (lf 14641550885) (lf 13769712369716) (lf 14641550885) (lf 14641550885)) (node (lf 101059) (lf 9019315927932964) (lf 101059) (lf 101059)) (lf 28628557)) (node (node (lf 27824823947) (lf 102563) (lf 27824823947) (lf 27824823947)) (node (lf 32123999887) (lf 6905775927597064) (lf 32123999887) (lf 32123999887)) (node (lf 31863445133) (lf 9023439901874218) (lf 31863445133) (lf 31863445133)) (lf 30729813)) (node (node (lf 28628560517) (lf 27688737816) (lf 28628560517) (lf 28628560517)) (node (lf 10844766129644564) (lf 8172551308057612) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 61017) (lf 16798721298492) (lf 61017) (lf 61017)) (lf 34022746348))) (node (node (node (lf 75403) (lf 208171) (lf 75403) (lf 75403)) (node (lf 45960839) (lf 28507678796) (lf 45960839) (lf 45960839)) (node (lf 17062723119) (lf 11289874155540) (lf 17062723119) (lf 17062723119)) (lf 28625445)) (node (node (lf 11279883) (lf 218023) (lf 11279883) (lf 11279883)) (node (lf 31856089771) (lf 8954173621598272) (lf 31856089771) (lf 31856089771)) (node (lf 7473132551373956) (lf 8387371615160356) (lf 7473132551373956) (lf 7473132551373956)) (lf 16317982808236)) (node (node (lf 10876100109) (lf 26893960768) (lf 10876100109) (lf 10876100109)) (node (lf 12869137) (lf 6203737748031496) (lf 12869137) (lf 12869137)) (node (lf 32132931275) (lf 8316592164207664) (lf 32132931275) (lf 32132931275)) (lf 16868812368052)) (node (node (lf 40185479) (lf 25005945886) (lf 40185479) (lf 40185479)) (node (lf 50163379) (lf 6204150601765900) (lf 50163379) (lf 50163379)) (node (lf 16934037458070) (lf 8319482677219408) (lf 16934037458070) (lf 16934037458070)) (lf 17626477227246))) (node (node (node (lf 39129733) (lf 215355) (lf 39129733) (lf 39129733)) (node (lf 61164169) (lf 6556821374921758) (lf 61164169) (lf 61164169)) (node (lf 25954186911) (lf 8597238751192084) (lf 25954186911) (lf 25954186911)) (lf 29150759)) (node (node (lf 9434640309819908) (lf 213919) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 8468586027) (lf 14522669618212) (lf 8468586027) (lf 8468586027)) (node (lf 28104298121) (lf 16377544472614) (lf 28104298121) (lf 28104298121)) (lf 17486886575278)) (node (node (lf 21258769) (lf 27686640656) (lf 21258769) (lf 21258769)) (node (lf 91699) (lf 7330462296989704) (lf 91699) (lf 91699)) (node (lf 21274129) (lf 9023440707180592) (lf 21274129) (lf 21274129)) (lf 25855734108248)) (node (node (lf 41760403) (lf 28499290156) (lf 41760403) (lf 41760403)) (node (lf 25817606296) (lf 8597100238495756) (lf 25817606296) (lf 25817606296)) (lf 6237280849675981850) (lf 67501821))) (node (node (node (lf 43848327) (lf 204101) (lf 43848327) (lf 43848327)) (node (lf 25144153739) (lf 7190829151060012) (lf 25144153739) (lf 25144153739)) (node (lf 8950050334534814) (lf 6204153822991396) (lf 8950050334534814) (lf 8950050334534814)) (lf 31333140680)) (node (node (lf 10615529999) (lf 11839094937616) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897855681550) (lf 28366108720) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 53843595) (lf 9019454172193834) (lf 53843595) (lf 53843595)) (lf 33870385)) (node (node (lf 14317311564936) (lf 6556682056919056) (lf 14317311564936) (lf 14317311564936)) (node (lf 8527424343074466) (lf 7331836686534664) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 124627) (lf 15968447265852) (lf 124627) (lf 124627)) (lf 65918651)) (node (node (lf 8139281) (lf 52521012) (lf 8139281) (lf 8139281)) (node (lf 25145726619) (lf 8600948529221644) (lf 25145726619) (lf 25145726619)) (lf 110800) (lf 206089)))) (node (node (node (node (lf 9739) (lf 202021) (lf 9739) (lf 9739)) (node (lf 45435525) (lf 52527168) (lf 45435525) (lf 45435525)) (node (lf 11126791401141292) (lf 13488094214158) (lf 11126791401141292) (lf 11126791401141292)) (lf 124651)) (node (node (lf 38081157) (lf 220075) (lf 38081157) (lf 38081157)) (node (lf 8200149541) (lf 6768205708162102) (lf 8200149541) (lf 8200149541)) (node (lf 13578312261) (lf 8597240898675748) (lf 13578312261) (lf 13578312261)) (lf 28613165)) (node (node (lf 27829018247) (lf 54085198) (lf 27829018247) (lf 27829018247)) (node (lf 32128196239) (lf 8383519566338056) (lf 32128196239) (lf 32128196239)) (node (lf 31863442061) (lf 8597242509288496) (lf 31863442061) (lf 31863442061)) (lf 16807930421)) (node (node (lf 14588969297028) (lf 6766277536267288) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930883237) (lf 5992632050796556) (lf 32930883237) (lf 32930883237)) (node (lf 60951) (lf 16799526607932) (lf 60951) (lf 60951)) (lf 6886012574028586078))) (node (node (node (lf 99987) (lf 201009) (lf 99987) (lf 99987)) (node (lf 8104935922943110) (lf 33876932686) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062196791) (lf 9018489146722324) (lf 17062196791) (lf 17062196791)) (lf 62247653)) (node (node (lf 53287563) (lf 207221) (lf 53287563) (lf 53287563)) (node (lf 23801973389) (lf 14311926571016) (lf 23801973389) (lf 23801973389)) (node (lf 101959) (lf 8319476771639332) (lf 101959) (lf 101959)) (lf 33349199)) (node (node (lf 12853775) (lf 33875396220) (lf 12853775) (lf 12853775)) (node (lf 10700453750265872) (lf 7329637663262728) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 32132404935) (lf 8317004481071152) (lf 32132404935) (lf 32132404935)) (lf 65143)) (node (node (lf 41758343) (lf 27690310686) (lf 41758343) (lf 41758343)) (node (lf 50163367) (lf 7330050516997132) (lf 50163367) (lf 50163367)) (node (lf 45593) (lf 8601232533936208) (lf 45593) (lf 45593)) (lf 17557085609150))) (node (node (node (lf 51714693) (lf 197951) (lf 51714693) (lf 51714693)) (node (lf 119433) (lf 8949633572697118) (lf 119433) (lf 119433)) (node (lf 25684700847) (lf 14313536387092) (lf 25684700847) (lf 25684700847)) (lf 61197991)) (node (node (lf 27552717445) (lf 221565) (lf 27552717445) (lf 27552717445)) (node (lf 6589009423) (lf 16383598451748) (lf 6589009423) (lf 6589009423)) (node (lf 31329718981) (lf 8600952018882598) (lf 31329718981) (lf 31329718981)) (lf 29153873)) (node (node (lf 28089589389) (lf 6062589015505936) (lf 28089589389) (lf 28089589389)) (node (lf 15450533427) (lf 8597099701624840) (lf 15450533427) (lf 15450533427)) (node (lf 28105874065) (lf 14317562918962) (lf 28105874065) (lf 28105874065)) (lf 32831091)) (node (node (lf 49100427) (lf 24473267246) (lf 49100427) (lf 49100427)) (node (lf 8202774059) (lf 13487825778700) (lf 8202774059) (lf 8202774059)) (lf 128715) (lf 34560669888))) (node (node (node (lf 43855495) (lf 212301) (lf 43855495) (lf 43855495)) (node (lf 6556273527833738) (lf 8878854658615342) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17071677) (lf 7330053738222628) (lf 17071677) (lf 17071677)) (lf 29152811)) (node (node (lf 4866635143709728262) (lf 51199006) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 32124526251) (lf 28366633010) (lf 32124526251) (lf 32124526251)) (node (lf 14651005509) (lf 15965762910250) (lf 14651005509) (lf 14651005509)) (lf 12956659814015024)) (node (node (lf 39660179) (lf 8949631693648912) (lf 39660179) (lf 39660179)) (node (lf 92725) (lf 8599298724896776) (lf 92725) (lf 92725)) (node (lf 15725791765) (lf 17617720998972) (lf 15725791765) (lf 15725791765)) (lf 16807942717)) (node (node (lf 38662582288) (lf 33870116916) (lf 38662582288) (lf 38662582288)) (node (lf 17205419664538) (lf 5992632319232014) (lf 17205419664538) (lf 17205419664538)) (lf 52837) (lf 204045)))) (node (node (node (node (lf 71301) (lf 197927) (lf 71301) (lf 71301)) (node (lf 85543) (lf 33873262656) (lf 85543) (lf 85543)) (node (lf 8740697655) (lf 16786641680398) (lf 8740697655) (lf 8740697655)) (lf 124579)) (node (node (lf 40182409) (lf 204131) (lf 40182409) (lf 40182409)) (node (lf 14645748269) (lf 8951423500331062) (lf 14645748269) (lf 14645748269)) (node (lf 5840189336935760900) (lf 14315683870756) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 34019333805)) (node (node (lf 7259957204161670) (lf 66143868) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960926004366) (lf 6202225919532040) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 16245767637132) (lf 15966568216624) (lf 16245767637132) (lf 16245767637132)) (lf 32947153589)) (node (node (lf 14592728181380) (lf 8950045084254232) (lf 14592728181380) (lf 14592728181380)) (node (lf 64318101) (lf 6696319497816076) (lf 64318101) (lf 64318101)) (node (lf 126681) (lf 8389849006002238) (lf 126681) (lf 126681)) (lf 6885977045520137278))) (node (node (node (lf 9703941) (lf 202035) (lf 9703941) (lf 9703941)) (node (lf 85641) (lf 34157427836) (lf 85641) (lf 85641)) (node (lf 8470158879) (lf 11702191019028) (lf 8470158879) (lf 8470158879)) (lf 62245573)) (node (node (lf 44906123) (lf 214393) (lf 44906123) (lf 44906123)) (node (lf 12117892221068) (lf 14522663326732) (lf 12117892221068) (lf 12117892221068)) (node (lf 60658375) (lf 9023439096567844) (lf 60658375) (lf 60658375)) (lf 34288293583)) (node (node (lf 6581131785) (lf 23123220496) (lf 6581131785) (lf 6581131785)) (node (lf 50684591) (lf 6204150064894984) (lf 50684591) (lf 50684591)) (node (lf 16383207118022) (lf 8388197859500080) (lf 16383207118022) (lf 16383207118022)) (lf 64874167)) (node (node (lf 6564361) (lf 23398997036) (lf 6564361) (lf 6564361)) (node (lf 93877) (lf 9018900389843980) (lf 93877) (lf 93877)) (node (lf 111305) (lf 9023448223373416) (lf 111305) (lf 111305)) (lf 17347443265))) (node (node (node (lf 6907426824589445) (lf 211265) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5370334616419582986) (lf 6345167264046124) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34275686063) (lf 17612083853332) (lf 34275686063) (lf 34275686063)) (lf 64868007)) (node (node (lf 14038137640068) (lf 215423) (lf 14038137640068) (lf 14038137640068)) (node (lf 8468059687) (lf 28364535850) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663940) (lf 6697148158074922) (lf 8177645701663940) (lf 8177645701663940)) (lf 29151793)) (node (node (lf 23794621065) (lf 6345026066995216) (lf 23794621065) (lf 23794621065)) (node (lf 32662973107) (lf 8597237140579336) (lf 32662973107) (lf 32662973107)) (node (lf 54893257) (lf 17616110385202) (lf 54893257) (lf 54893257)) (lf 66976507)) (node (node (lf 5155429569463331854) (lf 27426068526) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471209515) (lf 16374054811660) (lf 8471209515) (lf 8471209515)) (lf 24422989) (lf 203659))) (node (node (node (lf 9290325648739332) (lf 213327) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 8245948290253962) (lf 13769710796846) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 33849917) (lf 9018903611069476) (lf 33849917) (lf 33849917)) (lf 62248651)) (node (node (lf 27821153931) (lf 51211318) (lf 27821153931) (lf 27821153931)) (node (lf 25682075279) (lf 34415116348) (lf 25682075279) (lf 25682075279)) (node (lf 5984585725245949964) (lf 17615036643370) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 30729779)) (node (node (lf 47003283) (lf 23125317656) (lf 47003283) (lf 47003283)) (node (lf 7126927893) (lf 5217064030575628) (lf 7126927893) (lf 7126927893)) (node (lf 32940337813) (lf 16793889441852) (lf 32940337813) (lf 32940337813)) (lf 6849983639568037948)) (node (node (lf 26147) (lf 52522038) (lf 26147) (lf 26147)) (node (lf 8740173365) (lf 11426507803662) (lf 8740173365) (lf 8740173365)) (lf 58987) (lf 206095)))) (node (node (node (node (lf 71303) (lf 197931) (lf 71303) (lf 71303)) (node (lf 10351220965000198) (lf 55677012) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740695599) (lf 9023436143777806) (lf 8740695599) (lf 8740695599)) (lf 30724709)) (node (node (lf 7047339141565572) (lf 211313) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14641547789) (lf 17481639459898) (lf 14641547789) (lf 14641547789)) (node (lf 28641168005) (lf 16789594470436) (lf 28641168005) (lf 28641168005)) (lf 31869737645)) (node (node (lf 74257) (lf 14041901471788) (lf 74257) (lf 74257)) (node (lf 8737021485) (lf 7328125834763272) (lf 8737021485) (lf 8737021485)) (node (lf 6020121941324106766) (lf 17615841949744) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32943483573)) (node (node (lf 14433815) (lf 23126890526) (lf 14433815) (lf 14433815)) (node (lf 8470160935) (lf 8314800625960972) (lf 8470160935) (lf 8470160935)) (node (lf 108183) (lf 8600956045414468) (lf 108183) (lf 108183)) (lf 34560929471))) (node (node (node (lf 9710085) (lf 213303) (lf 9710085) (lf 9710085)) (node (lf 46484105) (lf 6415534129699870) (lf 46484105) (lf 46484105)) (node (lf 5730834862954798110) (lf 8597101312237588) (lf 5730834862954798110) (lf 5730834862954798110)) (lf 60132005)) (node (node (lf 10346570253) (lf 199555) (lf 10346570253) (lf 10346570253)) (node (lf 16241060825228) (lf 16383592160268) (lf 16241060825228) (lf 16241060825228)) (node (lf 8106588688450694) (lf 7330466323521574) (lf 8106588688450694) (lf 8106588688450694)) (lf 34288279215)) (node (node (lf 10884489741) (lf 25002275856) (lf 10884489741) (lf 10884489741)) (node (lf 46488209) (lf 6274931126460424) (lf 46488209) (lf 46488209)) (node (lf 16383071587470) (lf 8600953361059888) (lf 16383071587470) (lf 16383071587470)) (lf 17487962426550)) (node (node (lf 56963733) (lf 25814925356) (lf 56963733) (lf 56963733)) (node (lf 98997) (lf 7330462833860620) (lf 98997) (lf 98997)) (node (lf 63069) (lf 9023998516062316) (lf 63069) (lf 63069)) (lf 66173))) (node (node (node (lf 18616839) (lf 220481) (lf 18616839) (lf 18616839)) (node (lf 5372024291182003210) (lf 6767792049121324) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34275683999) (lf 8601224480872468) (lf 34275683999) (lf 34275683999)) (lf 53863)) (node (node (lf 14041896524420) (lf 37766672) (lf 14041896524420) (lf 14041896524420)) (node (lf 14910510607) (lf 16246161070122) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701663880) (lf 8385998030921770) (lf 8177645701663880) (lf 8177645701663880)) (lf 28627537)) (node (node (lf 12114126772360) (lf 8948669620967440) (lf 12114126772360) (lf 12114126772360)) (node (lf 32664022707) (lf 16373517940744) (lf 32664022707) (lf 32664022707)) (node (lf 14390073069712) (lf 8600953629495346) (lf 14390073069712) (lf 14390073069712)) (lf 66975475)) (node (node (lf 25543128214) (lf 34136980526) (lf 25543128214) (lf 25543128214)) (node (lf 25684698779) (lf 8316587332369420) (lf 25684698779) (lf 25684698779)) (lf 65119) (lf 209815))) (node (node (node (lf 18145167282694) (lf 212309) (lf 18145167282694) (lf 18145167282694)) (node (lf 6588487181) (lf 7190143030029364) (lf 6588487181) (lf 6588487181)) (node (lf 67470015) (lf 8174890991509540) (lf 67470015) (lf 67470015)) (lf 62772907)) (node (node (lf 23529857679) (lf 50415168) (lf 23529857679) (lf 23529857679)) (node (lf 23533014671) (lf 5990982246471688) (lf 23533014671) (lf 23533014671)) (node (lf 31864494795) (lf 8317828309491754) (lf 31864494795) (lf 31864494795)) (lf 64874163)) (node (node (lf 9714463336047620) (lf 25004373016) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15719492133) (lf 6272595201104908) (lf 15719492133) (lf 15719492133)) (node (lf 16796599297172) (lf 16795500060732) (lf 16796599297172) (lf 16796599297172)) (lf 34023009005)) (node (node (lf 91811) (lf 34139077686) (lf 91811) (lf 91811)) (node (lf 16793237045) (lf 6274931931766798) (lf 16793237045) (lf 16793237045)) (lf 120549) (lf 205077))))) (node (node (node (node (node (lf 5639) (lf 203041) (lf 5639) (lf 5639)) (node (lf 10280715586651140) (lf 28502960186) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16793233965) (lf 8315625528123406) (lf 16793233965) (lf 16793233965)) (lf 124647)) (node (node (lf 27017941639) (lf 212315) (lf 27017941639) (lf 27017941639)) (node (lf 8199099917) (lf 7472305203609652) (lf 8199099917) (lf 8199099917)) (node (lf 102083) (lf 12254094320676) (lf 102083) (lf 102083)) (lf 32823909)) (node (node (lf 27829018251) (lf 102467) (lf 27829018251) (lf 27829018251)) (node (lf 25681546895) (lf 7327988395808776) (lf 25681546895) (lf 25681546895)) (node (lf 31864494789) (lf 8601364872617002) (lf 31864494789) (lf 31864494789)) (lf 32827989)) (node (node (lf 28635902613) (lf 28494047256) (lf 28635902613) (lf 28635902613)) (node (lf 47539877) (lf 8313288797461516) (lf 47539877) (lf 47539877)) (node (lf 45591) (lf 17623358165052) (lf 45591) (lf 45591)) (lf 34426185964))) (node (node (node (lf 83595) (lf 210223) (lf 83595) (lf 83595)) (node (lf 60645031) (lf 33876408396) (lf 60645031) (lf 60645031)) (node (lf 17062723103) (lf 7329639273875476) (lf 17062723103) (lf 17062723103)) (lf 30722629)) (node (node (lf 37558923) (lf 219505) (lf 37558923) (lf 37558923)) (node (lf 23264578189) (lf 14183645092940) (lf 23264578189) (lf 23264578189)) (node (lf 8036082504795268) (lf 8317827504185380) (lf 8036082504795268) (lf 8036082504795268)) (lf 17349179185324)) (node (node (lf 4464137) (lf 14594751899712) (lf 4464137) (lf 4464137)) (node (lf 17064493) (lf 6274106492733448) (lf 17064493) (lf 17064493)) (node (lf 28105873039) (lf 8386960908909616) (lf 28105873039) (lf 28105873039)) (lf 8883330578753716)) (node (node (lf 48050839) (lf 25811255326) (lf 48050839) (lf 48050839)) (node (lf 48064167) (lf 6274519346467852) (lf 48064167) (lf 48064167)) (node (lf 111193) (lf 8389851421921360) (lf 111193) (lf 111193)) (lf 17626477227198))) (node (node (node (lf 51712645) (lf 198973) (lf 51712645) (lf 51712645)) (node (lf 90761) (lf 6767927609027614) (lf 90761) (lf 90761)) (node (lf 34276212411) (lf 9019451219403796) (lf 34276212411) (lf 34276212411)) (lf 62771943)) (node (node (lf 23257750155) (lf 215421) (lf 23257750155) (lf 23257750155)) (node (lf 6589011471) (lf 14523474927652) (lf 6589011471) (lf 6589011471)) (node (lf 29180138181) (lf 16789862905894) (lf 29180138181) (lf 29180138181)) (lf 17486885526702)) (node (node (lf 4902734445166467080) (lf 28491950096) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 7933291059) (lf 8174887233413128) (lf 7933291059) (lf 7933291059)) (node (lf 21273105) (lf 8601365677923376) (lf 21273105) (lf 21273105)) (lf 25855733583960)) (node (node (lf 41760395) (lf 33868019756) (lf 41760395) (lf 41760395)) (node (lf 95803) (lf 12250873095180) (lf 95803) (lf 95803)) (lf 108235) (lf 34560932545))) (node (node (node (lf 39657095) (lf 206149) (lf 39657095) (lf 39657095)) (node (lf 31590275755) (lf 6556686083450926) (lf 31590275755) (lf 31590275755)) (node (lf 8950050333482142) (lf 6274522567693348) (lf 8950050333482142) (lf 8950050333482142)) (lf 120427)) (node (node (lf 10615537167) (lf 42807320) (lf 10615537167) (lf 10615537167)) (node (lf 23802500775) (lf 14526162438192) (lf 23802500775) (lf 23802500775)) (node (lf 54367883) (lf 13079533877290) (lf 54367883) (lf 54367883)) (lf 27566641)) (node (node (lf 14317311563912) (lf 7260369503938576) (lf 14317311563912) (lf 14317311563912)) (node (lf 8527149196461202) (lf 8177086256685064) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 108179) (lf 16243326221372) (lf 108179) (lf 108179)) (lf 129661)) (node (node (lf 17055257) (lf 27427641396) (lf 17055257) (lf 17055257)) (node (lf 33737762475) (lf 8390117173024780) (lf 33737762475) (lf 33737762475)) (lf 131288) (lf 208137)))) (node (node (node (node (lf 34315) (lf 204069) (lf 34315) (lf 34315)) (node (lf 60119717) (lf 27430787136) (lf 60119717) (lf 60119717)) (node (lf 11126790997698604) (lf 14312731080718) (lf 11126790997698604) (lf 11126790997698604)) (lf 120515)) (node (node (lf 40178309) (lf 197987) (lf 40178309) (lf 40178309)) (node (lf 6588484109) (lf 8949636793922614) (lf 6588484109) (lf 6588484109)) (node (lf 11428727301) (lf 9019453366887460) (lf 11428727301) (lf 11428727301)) (lf 16805829165)) (node (node (lf 27829026447) (lf 54101582) (lf 27829026447) (lf 27829026447)) (node (lf 6697148857535630) (lf 8594625800443912) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 16245767640260) (lf 13080339183664) (lf 16245767640260) (lf 16245767640260)) (lf 6705727163172169780)) (node (node (lf 14592728181394) (lf 7260370577680408) (lf 14592728181394) (lf 14592728181394)) (node (lf 32930883221) (lf 6203738284902412) (lf 32930883221) (lf 32930883221)) (node (lf 6165082517612825622) (lf 17624163474492) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6886012574028577854))) (node (node (node (lf 6836920372497540) (lf 203057) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 85669) (lf 34145369166) (lf 85669) (lf 85669)) (node (lf 8471207455) (lf 11427313110036) (lf 8471207455) (lf 8471207455)) (lf 64344805)) (node (node (lf 40705675) (lf 203659) (lf 40705675) (lf 40705675)) (node (lf 31856089765) (lf 14527762571272) (lf 31856089765) (lf 31856089765)) (node (lf 27041351) (lf 8600951750447140) (lf 27041351) (lf 27041351)) (lf 33349167)) (node (node (lf 21242383) (lf 17488621141116) (lf 21242383) (lf 21242383)) (node (lf 46489261) (lf 8314800089090056) (lf 46489261) (lf 46489261)) (node (lf 27836386959) (lf 8598479459878960) (lf 27836386959) (lf 27836386959)) (lf 60983)) (node (node (lf 48053911) (lf 28495620126) (lf 48053911) (lf 48053911)) (node (lf 50163351) (lf 8174475453420556) (lf 50163351) (lf 50163351)) (node (lf 111317) (lf 9023445002147920) (lf 111317) (lf 111317)) (lf 131713))) (node (node (node (lf 43330181) (lf 201023) (lf 43330181) (lf 43330181)) (node (lf 15966584522888) (lf 13769706602526) (lf 15966584522888) (lf 15966584522888)) (node (lf 25684700831) (lf 15962810120212) (lf 25684700831) (lf 25684700831)) (lf 64872167)) (node (node (lf 27560059533) (lf 210303) (lf 27560059533) (lf 27560059533)) (node (lf 14911036967) (lf 14522670142502) (lf 14911036967) (lf 14911036967)) (node (lf 29178038921) (lf 9023439365003302) (lf 29178038921) (lf 29178038921)) (lf 29153841)) (node (node (lf 23794622089) (lf 6555170228419600) (lf 23794622089) (lf 23794622089)) (node (lf 5516420955041973266) (lf 12250336224264) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 54894281) (lf 15966836652082) (lf 54894281) (lf 54894281)) (lf 32831083)) (node (node (lf 12803069781130) (lf 25010140206) (lf 12803069781130) (lf 12803069781130)) (node (lf 8202774043) (lf 14312462645260) (lf 8202774043) (lf 8202774043)) (lf 104091) (lf 199555))) (node (node (node (lf 52252295) (lf 215373) (lf 52252295) (lf 52252295)) (node (lf 8245948290520738) (lf 6556823522405422) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17071665) (lf 8174478674646052) (lf 17071665) (lf 17071665)) (lf 28087851)) (node (node (lf 4866635143709463558) (lf 47269428) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 25682075303) (lf 31193878588) (lf 25682075303) (lf 25682075303)) (node (lf 10891856397) (lf 16240641865770) (lf 10891856397) (lf 10891856397)) (lf 12956659812966448)) (node (node (lf 40708755) (lf 8879675265810448) (lf 40708755) (lf 40708755)) (node (lf 8201201189) (lf 9021511193108488) (lf 8201201189) (lf 8201201189)) (node (lf 6128983214411523140) (lf 15969252575292) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6849983639570143324)) (node (node (lf 18979) (lf 34138553396) (lf 18979) (lf 18979)) (node (lf 17205419660442) (lf 11289068849166) (lf 17205419660442) (lf 17205419660442)) (lf 54885) (lf 197903)))) (node (node (node (node (lf 75397) (lf 200999) (lf 75397) (lf 75397)) (node (lf 7394315783) (lf 34141699136) (lf 7394315783) (lf 7394315783)) (node (lf 8740697647) (lf 8386956345506830) (lf 8740697647) (lf 8740697647)) (lf 8530729332999330)) (node (node (lf 27017945737) (lf 209251) (lf 27017945737) (lf 27017945737)) (node (lf 14642600461) (lf 7261199774810170) (lf 14642600461) (lf 14642600461)) (node (lf 28642218693) (lf 15964957603876) (lf 28642218693) (lf 28642218693)) (lf 31871310509)) (node (node (lf 7259959083474570) (lf 66160252) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8386960926002318) (lf 6272594664233992) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 106063) (lf 16241447172144) (lf 106063) (lf 106063)) (lf 34021427925)) (node (node (lf 77335) (lf 14045656684568) (lf 77335) (lf 77335)) (node (lf 32930876053) (lf 6907425731921932) (lf 32930876053) (lf 32930876053)) (node (lf 111255) (lf 8390123883911230) (lf 111255) (lf 111255)) (lf 34560931567))) (node (node (node (lf 18092549) (lf 205107) (lf 18092549) (lf 18092549)) (node (lf 119463) (lf 6133921711937566) (lf 119463) (lf 119463)) (node (lf 17062194735) (lf 12114507882516) (lf 17062194735) (lf 17062194735)) (lf 62245541)) (node (node (lf 53302923) (lf 215971) (lf 53302923) (lf 53302923)) (node (lf 16241464267940) (lf 14523468636172) (lf 16241464267940) (lf 16241464267940)) (node (lf 52792967) (lf 9023988852385828) (lf 52792967) (lf 52792967)) (lf 34288293551)) (node (node (lf 10876099081) (lf 23391656976) (lf 10876099081) (lf 10876099081)) (node (lf 46489233) (lf 11700580406280) (lf 46489233) (lf 46489233)) (node (lf 14321487285390) (lf 8599304093605936) (lf 14321487285390) (lf 14321487285390)) (lf 66973415)) (node (node (lf 9857674860046344) (lf 24204306476) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 98999) (lf 6274931663331340) (lf 98999) (lf 98999)) (node (lf 111257) (lf 8601373194116200) (lf 111257) (lf 111257)) (lf 66175))) (node (node (node (lf 69127) (lf 213313) (lf 69127) (lf 69127)) (node (lf 5372024291182269986) (lf 6556273498151980) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275686047) (lf 7331838297147412) (lf 34275686047) (lf 34275686047)) (lf 60657319)) (node (node (lf 7189451020506244) (lf 217471) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6319525391) (lf 14526160865322) (lf 6319525391) (lf 6319525391)) (node (lf 7614145052117128) (lf 7330466860392490) (lf 7614145052117128) (lf 7614145052117128)) (lf 33873457)) (node (node (lf 28089588361) (lf 6415394811697168) (lf 28089588361) (lf 28089588361)) (node (lf 25146254995) (lf 14311925774344) (lf 25146254995) (lf 25146254995)) (node (lf 28105347729) (lf 8316592432643122) (lf 28105347729) (lf 28105347729)) (lf 66451187)) (node (node (lf 21381328527) (lf 27694505006) (lf 21381328527) (lf 21381328527)) (node (lf 5660817894048293914) (lf 16786373244940) (lf 5660817894048293914) (lf 5660817894048293914)) (lf 32815701) (lf 204035))) (node (node (node (lf 9290325648739332) (lf 216399) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 88621) (lf 7190829419495470) (lf 88621) (lf 88621)) (node (lf 33849905) (lf 12116655366180) (lf 33849905) (lf 33849905)) (lf 62248619)) (node (node (lf 21378702983) (lf 48842298) (lf 21378702983) (lf 21378702983)) (node (lf 32128197295) (lf 16799258171487) (lf 32128197295) (lf 32128197295)) (node (lf 5984586550283113484) (lf 8316591358901290) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 64875251)) (node (node (lf 7400970914441363) (lf 23393754136) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393957) (lf 5780013988191244) (lf 15717393957) (lf 15717393957)) (node (lf 32939281045) (lf 15970863194172) (lf 32939281045) (lf 32939281045)) (lf 6849983638762731580)) (node (node (lf 84643) (lf 27428165686) (lf 84643) (lf 84643)) (node (lf 8740173357) (lf 6204150870201358) (lf 8740173357) (lf 8740173357)) (lf 54851) (lf 211217)))) (node (node (node (node (lf 75399) (lf 199979) (lf 75399) (lf 75399)) (node (lf 10351222038742022) (lf 66162812) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740695583) (lf 5992633124538388) (lf 8740695583) (lf 8740695583)) (lf 27576901)) (node (node (lf 71179) (lf 213361) (lf 71179) (lf 71179)) (node (lf 14645746189) (lf 14183106124864) (lf 14645746189) (lf 14645746189)) (node (lf 30791801541) (lf 17614231336996) (lf 30791801541) (lf 30791801541)) (lf 34019318445)) (node (node (lf 2285640201) (lf 12392877287470) (lf 2285640201) (lf 2285640201)) (node (lf 12869165) (lf 8594763239398408) (lf 12869165) (lf 12869165)) (node (lf 6020685853485732878) (lf 6909217270168624) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17350255036628)) (node (node (lf 14429703) (lf 23395327006) (lf 14429703) (lf 14429703)) (node (lf 10915272581735446) (lf 8385169370662924) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 126663) (lf 8390124689217604) (lf 126663) (lf 126663)) (lf 34560925375))) (node (node (node (lf 18098693) (lf 214327) (lf 18098693) (lf 18098693)) (node (lf 61170341) (lf 6556271619103774) (lf 61170341) (lf 61170341)) (node (lf 5733016363415923758) (lf 9019313780449300) (lf 5733016363415923758) (lf 5733016363415923758)) (lf 118375)) (node (node (lf 9432437527680004) (lf 201607) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 16241464264844) (lf 14522663851022) (lf 16241464264844) (lf 16241464264844)) (node (lf 28104298181) (lf 8597103728156710) (lf 28104298181) (lf 28104298181)) (lf 17486886587598)) (node (node (lf 12853769) (lf 25807585296) (lf 12853769) (lf 12853769)) (node (lf 25950509713) (lf 12112897269768) (lf 25950509713) (lf 25950509713)) (node (lf 107089) (lf 9023165829271600) (lf 107089) (lf 107089)) (lf 33876585)) (node (node (lf 14863981684872) (lf 52516908) (lf 14863981684872) (lf 14863981684872)) (node (lf 50686617) (lf 8174887770284044) (lf 50686617) (lf 50686617)) (node (lf 47643) (lf 9023998784497774) (lf 47643) (lf 47643)) (lf 33880641))) (node (node (node (lf 10231303) (lf 222127) (lf 10231303) (lf 10231303)) (node (lf 25144679083) (lf 7190004517333036) (lf 25144679083) (lf 25144679083)) (node (lf 34275679903) (lf 9023574388038676) (lf 34275679903) (lf 34275679903)) (lf 53861)) (node (node (lf 73231) (lf 42803216) (lf 73231) (lf 73231)) (node (lf 8468057615) (lf 16383600024618) (lf 8468057615) (lf 8468057615)) (node (lf 8177645701662856) (lf 8597104265027626) (lf 8177645701662856) (lf 8177645701662856)) (lf 28627505)) (node (node (lf 14313150027912) (lf 6345163505949712) (lf 14313150027912) (lf 14313150027912)) (node (lf 32662972051) (lf 16785836374024) (lf 32662972051) (lf 32662972051)) (node (lf 43603) (lf 8601228507404338) (lf 43603) (lf 43603)) (lf 66975467)) (node (node (lf 25543128206) (lf 24474840116) (lf 25543128206) (lf 25543128206)) (node (lf 33738815155) (lf 8317824282959884) (lf 33738815155) (lf 33738815155)) (lf 48671) (lf 220075))) (node (node (node (lf 18145167282692) (lf 214357) (lf 18145167282692) (lf 18145167282692)) (node (lf 14642600491) (lf 7260511774731316) (lf 14642600491) (lf 14642600491)) (node (lf 67470001) (lf 8315628480913444) (lf 67470001) (lf 67470001)) (lf 65918635)) (node (node (lf 27824824975) (lf 50366016) (lf 27824824975) (lf 27824824975)) (node (lf 32123999911) (lf 6202088480577544) (lf 32123999911) (lf 32123999911)) (node (lf 28105348749) (lf 8599303288299562) (lf 28105348749) (lf 28105348749)) (lf 65922739)) (node (node (lf 9716666117399556) (lf 25809682456) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 15719492117) (lf 9776971914252) (lf 15719492117) (lf 15719492117)) (node (lf 8599858840176788) (lf 17620136927292) (lf 8599858840176788) (lf 8599858840176788)) (lf 34560404205)) (node (node (lf 84517) (lf 25818595386) (lf 84517) (lf 84517)) (node (lf 16793237037) (lf 12113702576142) (lf 16793237037) (lf 16793237037)) (lf 124645) (lf 206101))))) (node (node (node (node (node (lf 9735) (lf 198949) (lf 9735) (lf 9735)) (node (lf 5263726381305709572) (lf 33871689786) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11122667829094444) (lf 8597100506931214) (lf 11122667829094444) (lf 11122667829094444)) (lf 118467)) (node (node (lf 52761223) (lf 218459) (lf 52761223) (lf 52761223)) (node (lf 14645746219) (lf 8879680097648692) (lf 14645746219) (lf 14645746219)) (node (lf 104131) (lf 6697284791723044) (lf 104131) (lf 104131)) (lf 32823885)) (node (node (lf 23529856647) (lf 102595) (lf 23529856647) (lf 23529856647)) (node (lf 32128196263) (lf 8172413332232200) (lf 32128196263) (lf 32128196263)) (node (lf 28105345677) (lf 12255704933424) (lf 28105345677) (lf 28105345677)) (lf 32827957)) (node (node (lf 28635900549) (lf 33862776856) (lf 28635900549) (lf 28635900549)) (node (lf 47539861) (lf 8383657542163468) (lf 47539861) (lf 47539861)) (node (lf 60999) (lf 16386939738172) (lf 60999) (lf 60999)) (lf 130687))) (node (node (node (lf 99979) (lf 216367) (lf 99979) (lf 99979)) (node (lf 48057991) (lf 34144844876) (lf 48057991) (lf 48057991)) (node (lf 8471211567) (lf 8174064210298900) (lf 8471211567) (lf 8471211567)) (lf 30722597)) (node (node (lf 40704651) (lf 199029) (lf 40704651) (lf 40704651)) (node (lf 31855040165) (lf 17482180000844) (lf 31855040165) (lf 31855040165)) (node (lf 8036632260609156) (lf 8388196248887332) (lf 8036632260609156) (lf 8036632260609156)) (lf 17349177612460)) (node (node (lf 6581132809) (lf 17343530989632) (lf 6581132809) (lf 6581132809)) (node (lf 12868113) (lf 11288263542792) (lf 12868113) (lf 12868113)) (node (lf 28105870991) (lf 8598067143015472) (lf 28105870991) (lf 28105870991)) (lf 17350251358388)) (node (node (lf 41758355) (lf 52509726) (lf 41758355) (lf 41758355)) (node (lf 48064151) (lf 11701117277196) (lf 48064151) (lf 48064151)) (node (lf 45653) (lf 8600957656027216) (lf 45653) (lf 45653)) (lf 17626477223102))) (node (node (node (lf 39131781) (lf 203069) (lf 39131781) (lf 39131781)) (node (lf 119473) (lf 8949358694788126) (lf 119473) (lf 119473)) (node (lf 25954180767) (lf 13076581087252) (lf 25954180767) (lf 25954180767)) (lf 64869095)) (node (node (lf 27552717451) (lf 217469) (lf 27552717451) (lf 27552717451)) (node (lf 14911036971) (lf 28362962980) (lf 14911036971) (lf 14911036971)) (node (lf 31327621829) (lf 17614499772454) (lf 31327621829) (lf 31327621829)) (lf 29153897)) (node (node (lf 19499129481) (lf 33860679696) (lf 19499129481) (lf 19499129481)) (node (lf 15449483827) (lf 8315624722817032) (lf 15449483827) (lf 15449483827)) (node (lf 28105874121) (lf 9023578146135088) (lf 28105874121) (lf 28105874121)) (lf 128635)) (node (node (lf 49102491) (lf 34136456236) (lf 49102491) (lf 49102491)) (node (lf 8471737907) (lf 8386131443344396) (lf 8471737907) (lf 8471737907)) (lf 128723) (lf 67501761))) (node (node (node (lf 43851399) (lf 209221) (lf 43851399) (lf 43851399)) (node (lf 25144678027) (lf 7190004785768494) (lf 25144678027) (lf 25144678027)) (node (lf 98881) (lf 11704338502692) (lf 98881) (lf 98881)) (lf 29153899)) (node (node (lf 4865508142411944966) (lf 51195928) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 25682075307) (lf 16246162642992) (lf 25682075307) (lf 25682075307)) (node (lf 8247326714725514) (lf 13491852310570) (lf 8247326714725514) (lf 8247326714725514)) (lf 33858097)) (node (node (lf 75283) (lf 6556819495873552) (lf 75283) (lf 75283)) (node (lf 8527424074368146) (lf 8317823746088968) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 109141) (lf 16380765699132) (lf 109141) (lf 109141)) (lf 17346914877)) (node (node (lf 17055249) (lf 27696077876) (lf 17055249) (lf 17055249)) (node (lf 13081846043802) (lf 9023435875342348) (lf 13081846043802) (lf 13081846043802)) (lf 131280) (lf 198925)))) (node (node (node (node (lf 4650039322884967428) (lf 207141) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 47532677) (lf 27699223616) (lf 47532677) (lf 47532677)) (node (lf 11126791401138220) (lf 15962004813838) (lf 11126791401138220) (lf 11126791401138220)) (lf 120483)) (node (node (lf 27017941637) (lf 200035) (lf 27017941637) (lf 27017941637)) (node (lf 14642600485) (lf 8950049110786102) (lf 14642600485) (lf 14642600485)) (node (lf 11406618723124228) (lf 13078728570916) (lf 11406618723124228) (lf 11406618723124228)) (lf 6561611424266754092)) (node (node (lf 6132957785691270) (lf 55658068) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8386960926004390) (lf 5217063493704712) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14321218848908) (lf 13492657616944) (lf 14321218848908) (lf 14321218848908)) (lf 34021435093)) (node (node (lf 7471476828873860) (lf 6767926803721240) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 47532693) (lf 6274107029604364) (lf 47532693) (lf 47532693)) (node (lf 111315) (lf 17624968783932) (lf 111315) (lf 111315)) (lf 6886012574026480702))) (node (node (node (lf 68101) (lf 197939) (lf 68101) (lf 68101)) (node (lf 90791) (lf 33878505556) (lf 90791) (lf 90791)) (node (lf 17062196783) (lf 7329776712829972) (lf 17062196783) (lf 17062196783)) (lf 61196997)) (node (node (lf 44899979) (lf 211321) (lf 44899979) (lf 44899979)) (node (lf 31856089741) (lf 14311929716744) (lf 31856089741) (lf 31856089741)) (node (lf 20745735) (lf 8390120394250276) (lf 20745735) (lf 20745735)) (lf 29138479)) (node (node (lf 10884489743) (lf 20438855696) (lf 10884489743) (lf 10884489743)) (node (lf 25950510765) (lf 8596275067897864) (lf 25950510765) (lf 25950510765)) (node (lf 32132404879) (lf 8177091625394224) (lf 32132404879) (lf 32132404879)) (lf 33353271)) (node (node (lf 48049799) (lf 33864349726) (lf 48049799) (lf 48049799)) (node (lf 64847543) (lf 8315212942824460) (lf 64847543) (lf 64847543)) (node (lf 56994505) (lf 8601369972890704) (lf 56994505) (lf 56994505)) (lf 33881725))) (node (node (node (lf 51718789) (lf 203071) (lf 51718789) (lf 51718789)) (node (lf 87595) (lf 8950045889560606) (lf 87595) (lf 87595)) (node (lf 34275686071) (lf 16237689075732) (lf 34275686071) (lf 34275686071)) (lf 62770887)) (node (node (lf 27560057477) (lf 211867) (lf 27560057477) (lf 27560057477)) (node (lf 8468585999) (lf 14523476500522) (lf 8468585999) (lf 8468585999)) (node (lf 31325522569) (lf 8601364335746086) (lf 31325522569) (lf 31325522569)) (lf 33873513)) (node (node (lf 28089589385) (lf 6766276462525456) (lf 28089589385) (lf 28089589385)) (node (lf 25146780339) (lf 7330599735944200) (lf 25146780339) (lf 25146780339)) (node (lf 28105872017) (lf 16241715607602) (lf 28105872017) (lf 28105872017)) (lf 32831035)) (node (node (lf 81439) (lf 25815449646) (lf 81439) (lf 81439)) (node (lf 8202769947) (lf 15961736378380) (lf 8202769947) (lf 8202769947)) (lf 128667) (lf 199939))) (node (node (node (lf 6977933276680327) (lf 218445) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8245123388097674) (lf 6767929756511278) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17070641) (lf 8315216164049956) (lf 17070641) (lf 17070641)) (lf 62773995)) (node (node (lf 21378702987) (lf 51210292) (lf 21378702987) (lf 21378702987)) (node (lf 23802498703) (lf 31730751548) (lf 23802498703) (lf 23802498703)) (node (lf 14649952781) (lf 16378081343530) (lf 14649952781) (lf 14649952781)) (lf 12956659544530992)) (node (node (lf 47000211) (lf 8950044010512400) (lf 47000211) (lf 47000211)) (node (lf 8201201173) (lf 8600947992350728) (lf 8201201173) (lf 8201201173)) (node (lf 6128983214411523092) (lf 16244131530812) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 6849983639570143292)) (node (node (lf 20003) (lf 25012237366) (lf 20003) (lf 20003)) (node (lf 17205014647962) (lf 8314800894396430) (lf 17205014647962) (lf 17205014647962)) (lf 54887) (lf 200975)))) (node (node (node (node (lf 83589) (lf 202023) (lf 83589) (lf 83589)) (node (lf 10347922430116870) (lf 53579852) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8740697631) (lf 8599299530203150) (lf 8740697631) (lf 8740697631)) (lf 117349)) (node (node (lf 52765321) (lf 203117) (lf 52765321) (lf 52765321)) (node (lf 8199096845) (lf 7472306008916026) (lf 8199096845) (lf 8199096845)) (node (lf 27567426181) (lf 16239836559396) (lf 27567426181) (lf 27567426181)) (lf 34019330765)) (node (node (lf 7259959083474566) (lf 66668158) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8386960790473870) (lf 9776435043336) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14919441935) (lf 16378886649904) (lf 14919441935) (lf 14919441935)) (lf 34021427893)) (node (node (lf 8139287) (lf 14183095639064) (lf 8139287) (lf 8139287)) (node (lf 16791892478100) (lf 7329638200133644) (lf 16791892478100) (lf 16791892478100)) (node (lf 108231) (lf 8601367556971582) (lf 108231) (lf 108231)) (lf 34560931519))) (node (node (node (lf 5511685) (lf 212277) (lf 5511685) (lf 5511685)) (node (lf 61165193) (lf 8948671500015646) (lf 61165193) (lf 61165193)) (node (lf 17062194719) (lf 6697145205284884) (lf 17062194719) (lf 17062194719)) (lf 64342725)) (node (node (lf 72205) (lf 219513) (lf 72205) (lf 72205)) (node (lf 8315629705185420) (lf 28356671500) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 60661447) (lf 11704606938150) (lf 60661447) (lf 60661447)) (lf 34288291535)) (node (node (lf 12853773) (lf 24196966416) (lf 12853773) (lf 12853773)) (node (lf 25950510737) (lf 7330049980126216) (lf 25950510737) (lf 25950510737)) (node (lf 16383207117966) (lf 8319478382252080) (lf 16383207117966) (lf 16383207117966)) (lf 66973367)) (node (node (lf 40185493) (lf 24472742956) (lf 40185493) (lf 40185493)) (node (lf 50687641) (lf 12113434140684) (lf 50687641) (lf 50687641)) (node (lf 56988313) (lf 9023585662327912) (lf 56988313) (lf 56988313)) (lf 33881665))) (node (node (node (lf 3936775) (lf 215361) (lf 3936775) (lf 3936775)) (node (lf 5372023466279846922) (lf 7189592200469548) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25683648159) (lf 8177087867297812) (lf 25683648159) (lf 25683648159)) (lf 8671741968485542)) (node (node (lf 14041896524426) (lf 219519) (lf 14041896524426) (lf 14041896524426)) (node (lf 14910510631) (lf 14527771484202) (lf 14910510631) (lf 14910510631)) (node (lf 8177095005538440) (lf 8174891796815914) (lf 8177095005538440) (lf 8177095005538440)) (lf 29139505)) (node (node (lf 28097979021) (lf 7189451003418640) (lf 28097979021) (lf 28097979021)) (node (lf 32664021683) (lf 15961199507464) (lf 32664021683) (lf 32664021683)) (node (lf 54893201) (lf 8598067411450930) (lf 54893201) (lf 54893201)) (lf 66451179)) (node (node (lf 25677346447) (lf 28499814446) (lf 25677346447) (lf 25677346447)) (node (lf 5660817894048289818) (lf 17611010111500) (lf 5660817894048289818) (lf 5660817894048289818)) (lf 32815693) (lf 205711))) (node (node (node (lf 18144091704324) (lf 218447) (lf 18144091704324) (lf 18144091704324)) (node (lf 6588487205) (lf 17481636314158) (lf 6588487205) (lf 6588487205)) (node (lf 11267803901884464) (lf 6697147352768548) (lf 11267803901884464) (lf 11267803901884464)) (lf 65920747)) (node (node (lf 23526186631) (lf 51213370) (lf 23526186631) (lf 23526186631)) (node (lf 32124526223) (lf 5005819820644360) (lf 32124526223) (lf 32124526223)) (node (lf 5984586549879670796) (lf 8598066337709098) (lf 5984586549879670796) (lf 5984586549879670796)) (lf 65923827)) (node (node (lf 76309) (lf 24199063576) (lf 76309) (lf 76309)) (node (lf 15717393941) (lf 5991120222297100) (lf 15717393941) (lf 15717393941)) (node (lf 16796599297220) (lf 16245742149692) (lf 16796599297220) (lf 16796599297220)) (lf 34560407285)) (node (node (lf 85667) (lf 28501911606) (lf 85667) (lf 85667)) (node (lf 16794286651) (lf 11701385712654) (lf 16794286651) (lf 16794286651)) (lf 6381115388755739682) (lf 198933)))) (node (node (node (node (lf 83591) (lf 203051) (lf 83591) (lf 83591)) (node (lf 5299825684776764422) (lf 66687102) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062723127) (lf 6203739358644244) (lf 17062723127) (lf 17062723127)) (lf 27576869)) (node (node (lf 3938827) (lf 215409) (lf 3938827) (lf 3938827)) (node (lf 23801976485) (lf 17481641032768) (lf 23801976485) (lf 23801976485)) (node (lf 28642216581) (lf 8316590553594916) (lf 28642216581) (lf 28642216581)) (lf 17349179197644)) (node (node (lf 4464141) (lf 13424502794286) (lf 4464141) (lf 4464141)) (node (lf 8737021457) (lf 7328538151626760) (lf 8737021457) (lf 8737021457)) (node (lf 6020685853485730830) (lf 7331429738380336) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 17350255036596)) (node (node (lf 40185491) (lf 24200636446) (lf 40185491) (lf 40185491)) (node (lf 10915271640894486) (lf 9018488072980492) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 102039) (lf 8601230923323460) (lf 102039) (lf 102039)) (lf 34291441343))) (node (node (node (lf 18106885) (lf 210235) (lf 18106885) (lf 18106885)) (node (lf 84617) (lf 6767377853209630) (lf 84617) (lf 84617)) (node (lf 5733016363415919646) (lf 12251946837012) (lf 5733016363415919646) (lf 5733016363415919646)) (lf 29151847)) (node (node (lf 4830535838627795972) (lf 211325) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 89647) (lf 14522665423892) (lf 89647) (lf 89647)) (node (lf 31325523653) (lf 15965226039334) (lf 31325523653) (lf 31325523653)) (lf 17486886587566)) (node (node (lf 21242377) (lf 52502544) (lf 21242377) (lf 21242377)) (node (lf 50684561) (lf 6697143594672136) (lf 50684561) (lf 50684561)) (node (lf 21274189) (lf 8390122004863024) (lf 21274189) (lf 21274189)) (lf 25855734114408)) (node (node (lf 79387) (lf 27425544236) (lf 79387) (lf 79387)) (node (lf 92825) (lf 8315625259687948) (lf 92825) (lf 92825)) (lf 63051) (lf 33880641))) (node (node (node (lf 10235399) (lf 198981) (lf 10235399) (lf 10235399)) (node (lf 23533541003) (lf 8878854390179884) (lf 23533541003) (lf 23533541003)) (node (lf 6768549873409182) (lf 9023986704902164) (lf 6768549873409182) (lf 6768549873409182)) (lf 61198025)) (node (node (lf 6316368399) (lf 37783056) (lf 6316368399) (lf 6316368399)) (node (lf 14914706983) (lf 16795916888106) (lf 14914706983) (lf 14914706983)) (node (lf 20748875) (lf 12254899627050) (lf 20748875) (lf 20748875)) (lf 33872433)) (node (node (lf 7330463521249416) (lf 6415532250651664) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32664020627) (lf 7331424369671176) (lf 32664020627) (lf 32664020627)) (node (lf 109267) (lf 9023990731434034) (lf 109267) (lf 109267)) (lf 66975419)) (node (node (lf 25543126158) (lf 25011713076) (lf 25543126158) (lf 25543126158)) (node (lf 25684694683) (lf 8388193027661836) (lf 25684694683) (lf 25684694683)) (lf 67482321) (lf 198921))) (node (node (node (lf 38081159) (lf 218453) (lf 38081159) (lf 38081159)) (node (lf 8199099941) (lf 8878992902876212) (lf 8199099941) (lf 8199099941)) (node (lf 34410429616) (lf 8385997225615396) (lf 34410429616) (lf 34410429616)) (lf 61707947)) (node (node (lf 27829019279) (lf 51216448) (lf 27829019279) (lf 27829019279)) (node (lf 25681548943) (lf 9638996088840) (lf 25681548943) (lf 25681548943)) (node (lf 31863445189) (lf 8319477576945706) (lf 31863445189) (lf 31863445189)) (lf 8813030826419378)) (node (node (lf 28628560531) (lf 52506648) (lf 28628560531) (lf 28628560531)) (node (lf 15717386773) (lf 6694807669316620) (lf 15717386773) (lf 15717386773)) (node (lf 16796195850388) (lf 16248963387452) (lf 16796195850388) (lf 16796195850388)) (lf 34426189044)) (node (node (lf 10277415978025988) (lf 52524090) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740170285) (lf 6697144399978510) (lf 8740170285) (lf 8740170285)) (lf 117443) (lf 214297))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14996ce13c966e33a83ea148960a024842205484e21e29cce5b19cd205f845a120870a1c7966226b969e58f83de7198de60b4869a4178f9a3fb82f9734c07a1c7963d733c09228581b1732ccfa2e85cc72b38ad65b19cc32419cbf285895172ec9023128ad62495cb327f8ba1725d1764175c873ce88c1455cb962884fb338682fa3ec915570ace1a2749c2971fc60e5af5c7b09b817970acace2b589525b15b870348b4548dc9d234f4fcf2418951238cf3a35f469315f84725a183ea16685965b496360578d8505fcfce238817e1e286d60fa869231c842200a809a715963e70a969d1a4c4825b28fce238817e0fa96d61a4969e5aa92361be966e6e1963d1a4c4825b28c3611696623208fce238817e1b584720fa86921a286ee58f809a1088c6a31d96ce5b189026e1966e7028cd210c9c272fb902a45e911d6e1c6d66e1809a238817e1e283ea138815272c9045708c3ea7084fcf238817e0fa9c9259b8fce5a796aa48dc78a1b587925af87461b186c237c82de5b586fa58f4fcf724966e238817e3edc7965aa4c3345d9025238c3de116966105fc4725a184825b2923605f868f1539c2505fd23671f84825b2845a5988c827259c7a5a7966e7219c821a3903a3e8902a10d801205f96ce30c8fb505fc45a59884825b28c82725923659b9c8240e8fa240a8436004800a000903e3e9912240d8f9a71e969e721868e105841a71f86d611c968615896aa58286de1b8963e5b5817e5b18cf22ba8d3a393417f3f38c3a2fb8cca238826e05f48e342289d22388d3d48ddc7a5a79236026963e70ac6de5aa523712096ca1b584725a183ea70a512b3e9902d411c3ea1088c765b18c6a5b384725a1960a28989de48d4fb772b8cd24118bee3ed912971fc4ea1b584725a183ea71f842272dcc6a5b385265aa5cb313a84725a183ea0098152108960a31a852a5b35c9711c9c961169c09725c57e11c96860fa845a120966216685965b4963633d815e137854e5b29c265a15c8b24280d22988c9e25d5c7b1b583ea71e963e0269c961088bfa5ca82de1b59c8972bccd212a5cab1d196bd725dc7a58f82de02686d611c96860fa9c9259b9c961168482721966270296ca1cc9c82320972a40e903e3028c163088de237c8ec23e88fa65b5902a4488c3610d900600480aa58d8bee0168cd60e596d21f68616729cdc635f8f3a5b65ca334f9c9f3389c9b3398ba1720c4ea11c9c825a15c977249c7a58f82de1b583ea1b08732721d66e13a84727219685724c54e5b384727249685722c7720c45c7b11c968671e966e722854e5b39c931208dba5b25c8f3b28e3d722dc8a31c9c8d722c6d60fa8422009802a72286ce30584e1722c3ea1b5842271f84725a187b25af96aa1be88d25b59c8a1da937571fc09258284725a185225aa5c7b71f873271e86d67229c8f5b586fa5aa5c8b0fa8c7237c842200a86c971ec49e11c9686106845a1209c0a5b29c2613a86d611c968615896aa58286fa71e96d640d8df23e6908a38f88e33b28efa20588e25b65c7f12784725a19c7e13a9c8711684825989c0a5b28c8210c902a3e8903a720dc7a12a960a33485625b35c7f1b5849e11c96860fa845a120966270296ca320843240a8fa240e9c7a58280921088c6a5b38cd213e84a971ec14213d84a571dd02a71cd17a40e5c37169966e15f85be16e9c3571bc142142880e1299c624225c6b24180a231d8949719cace2b596c63fec9060288c762534fb33ec8ff9718d17640d5c5f40a917a4185c5b00e896a0c78b6e26d5c5737c86cd714c0920685c4f4569015712cc4601d840d711ccfe05a84e148dd23670adc2a1085c433e991222fb5c3f36996d170ec5961669c3758d96d270cc15e70bccf61375c2b31a9c2736e96cd708c6c21b1802a2fe8421353cb5a2f14d4b3528bf635350070f880ba16a843508bd19e401422b08a803608b5c1f59596aa1bc963d613dc1e61386fa64a5c1f1bd86fe6265c1b02c8c8210d5c17240807e2475c1305a8ba1703c15e33a84e542bd16645a90ad52ac4f21e594a9702d6625a1858259b5c072d99c032ac8bc56ffca922708a696fec15215081a1265c5fa6fd497f265897e2d15bf733d8d816fcccfa1375bef33b8d796fac7de6f9cec63b08c296f8dbba0f090f70e2805926ecc8210e49af26e8b2226b4cf32418aea31b895133bccf233b8ba143bd18643d4fbb3ee90ed6f7c9622708a8e29a5bdb3ac9bd712e87d96f4ca9a6f3c96229c5bcb2588a9a29a5bc73af8f4d6f0caa62f05bbf3ac8f05362ce6e3af8f5618187d9361ccf613947d33628c0636147cf1f48b9e1f35bbb0d383860f05bb718484556eccc5a3315baf3488d2e30a5bab3498d3230a5ba70e383b56e8c68a1ce5b9f04c89b16e6c68a1f987056e5cb563a05b933688d966bf5b8f5b496ce36696856e2c14e0558ba16e1cc1e2fd809a1085b830f885b21e484a95cac2de1b256530f68405581d65201c806658156535ca80625945b7f02381a5) (ReplayFast.packedGroup 6 0x3e8c7925aa4737403800e59580720f687360ff4cf31c4874e0b886c91cdccf2598903a3e8902a403800e59580725af86d600396560f68fa65b596522f584321cc87365a783f637c972a7074fb72d78b453e9c00e59586f65aa4f9f0f683fd33cccf23e6c46a5b24cf3403800e59580720f68c3e2fa840d30dc09e33c4beb1b583ee00396565aa9c1e1b686f65a796d61d28df25ca400f116800d1a3c4ae0068bed0e4ccde350417f0e58392016400f11c96865aa88de5aa8fee1a3966e598847270284825b28c822fa9c663e690525a186563698dba5b496ce00385625828c360908fb658d86165af400f12096ca11c96863fb868e59b96627028c822fa9c663e68da65b48dba5b38cde31a908a003870a05f94b6350876a4909c212fac00e1c2868e11c9c0a59b8fee05f96860fa8cd25b38c6a2fa84225298092418960a5af96aa0f88fa52fac68e59b8cd65b48cd25b38bea003966212096ca320847270283e215896aa582814230d8fb65af861658d80ba401902a4488fa20b382de3e792393edc68e11c9c0a59b83e205f96863e9c7922349c6d30dd60a003870a1a38472702817e4ae9685003d6625a7868e59b83e211c9c0a12096ca3208fb640e8fa240a84321cd96be40196365a191267178412105841a1a38472702966e0f8966212096ca320969e3ed903a3e8902a10d80aa003903e3e9906630d817e0fa923e5aa805a1e5869a5328de237983925b587de3ac8e3d449cfb640f8fa6419868e11c9c0a3fb817e72094a64a9878a4495c83598868e59b83e211c9c0a12096ca3208fb640e8fa240a84321cd96be40196365a19c5f1859c3d3edd66212096ca320868e11c9c0a59b8fee05f8fb671750631a3966e0fa8cd233596ce5b48c6a4185c5f0f884aa1298be6002801610d9c5e1a6506310886160249061719c3e2409903610d800a12b54ab09b960948ec01e01b963d30dd23a30d969e52a8046009868e11c9c0a598966e0f883ea120870a5b284223208bfa10c87321b2523b30d969e52a813a009868e11c9c0a59b83e23fb83ea40a8fa240e84ae33496ce31a870a1084c3704e868e11c9c0a59b83e23fb8c3640a8fa240e8fb61294c3748e8c361a384727029ccd52ad662719868e11c9c0a52a969e720903a3e8902a30d9ccf598966e0f8968610c90061cd96365af84821859cab70f96c9729d19e4575c831a3966e0f88fb672054ab48e96aa10480461a38472702966259b83e20fa955a4488432401873258d86c21b281620568ec22e85123104868e59b83e20fa902a3e8903a448523b719966130dd6aa73394aa10480461a38472702966e0f883ea30d9123720878a1e49caa1b04c37733966212096ca320868e11c9c0a05f94aa104923a011966e0f896860fa903a40f8fa23e9902a4488432401873258d86c21b2815a3028c163788ec237c87da5b58c362fb8cd672996d1733d66212096ca32094aa104841a04e804e1a38472702966e0f88fee05f83ea5a796aa1e594ca12983966fa903a40f87de3028fa23e98eb240a906610d800e1a68de638f96d572dccd65b45c6732084825b254ab11c868e7028fee4d952a73fb817e529868e59b84725a1870a5aa94aa5a752433b28fee05f878a20496a9418d60a3fb817e11c968658d82be09092a5417d60a5b389065b18a262779241411c3921f5469332288e11a3cfee11c96860fa845a12096625b283de320868e1e286924188cf6411854a5aa960a41784e618086065af963623480ba0908436471d02645d9052195505f411854a4188cf6417845a59884be0579c65411d06233d905e1a3878a12096ca3fb83ea13880260549045417d6aa1a3870a5a7878e5af871e58f82d2104878a12096ca116966232083de3fb84725a183ea13684e241785fe04e815240a96360af960a3e880ba09091c601b9c933e7801d4b1cdf25b5468f1a3906312096ca11c9c3e5a1468f1a3969e1c284825b2845a5988c820f78fee05f84725a18cf6724963602e859610d90263e6908a41886025af92c65aa88d22048dba3b296ce31a8d414b1d63605f84725a1854a12e960a0af82424b15063418854a7195c9333d870a116966205f84725a183ea05786061378d8615287b258296be16492bb0b2826e4ae5c67582817e11c968658d82be09085964ae5c3b456908d418cfee05f84725a183ea70e94a51a3c68e4499c92418512711696620f7817e1c8871e5b5963e37982d21a650633fb817e4da468f116966212096ca32090623e8902a41784725a183ea1a3859616696365b4815e33d9c6541ac2f620383623ebc8ce1e1468f116966212096ca32090623e8902a4178fee05f84725a18fae5b587221a394a53ebc45a59890623e8902a0f784825b28c8210d80ba58d815e004905e41a8fae44984725a183ea30d8de62fb8cca719c68e137505f0f7857e10c84361cd80ba5af85fe58d4fef11c968672d84ea11c96860fa96aa148960a02484223fb87225b54fef13a96aa11c9686)) (q (ReplayFast.packedGroup 6 0x4568d8e5b48c824238fd240391764469026206881e1a380120028bee34181811a3cc8200396560f689ba10d882615f88e25af458b25a805910bd60a59b814206043ff3b396d9076c9022b58921035d68610b874a076878a234857e25f966e0358a6200396563028ca232596d25b28c3e16240d71e2955a008803a03680d603383fe58d8df637c86ae2d1868e5b5497f5a1842e07688d217e96d23698f99234c74a0fd897e0ff8c7d162c3f600396560f684ee1638cd612a903e456901610084061b580765ca963d0ffc78a1d283f60039656008803600e80ce1b296361b587125aa96d60ff900e404901645d917a4569036415908e234966e16281463fb48d3003965614587b25af859e2348bda19596ce08d82425828552068497f1e2874a0fd955a30286be37d8df21ab84565b5802203680d60338b4658d868e59b87b21f18bea5af83c216783a251c468f003965631383da16284ee05184a640f915a40584021bf963e0dd8311076c42e1d296860fd800e59583da25f8be22f98cf244984e659b8fa23028de237c84565b5803a02a80ce11a8c4e1b096365b286d61dd814610096aa403917640d8fda4468fee1a387925b496be22f8d820e78a2a0764fa30fd874a1b4803a31fcc7e1154cf30fd8c06305845600e86d12f9c42e33c84462f94cf35a1842e31fcca23259ca92f9d68610b874a25f846a2f9966e298ca625aa468f3358c7e1a34a63003965613b874a0fd83fe403917640d8a6205196366ed860a5b496be336ccd66e04be75b2968610b85fa70f4be31d2897e0fd800e5958036011813a1b086d21c38c0a58f96aa115807614583fe403901645d915a40d8fd2298966e17d815258d91225824a63003965614583da12b8fee335879271f96d125fc3f615f897e00d80461158c0a1b4497f15f83f625f845600e80ce1b49636305858a3e8497f15f8c0632884e65b4858e59b442f5a183f6598842e15f8596702859a16496365b496be0578cf61ec84e510bd68610b917640396aa0ffc00e59583da1458a625b5871237c83fe5b38c461008406707807e5b18c6e2ba8e450ffc3f637c8cf21c4800e59583da5568c622f883fe1019c1e3148c3e5ca96c65b28752241809e2ba897e2534be3318800e595805e01f807601c96c658f960a2418aea72f4a630f68c4e1bd840110bd6625a186860fd800e59583da409903610b8a621b5870e1c4963e5aa96d61458fa6418966e49087a21e4879e5af923602f8eca3b396da2f896d23218cd67194be323d8ad33ce8f9502fc00e59583da01d83fe40691324548c4e55795562f884ae2f78be6336843210d8e1a02f8e5a2b4873a2e1907646191092f8c00e5958c4e0f6800a05084365828be23208e1a5b28ad6315923f5b18096731523700396565a185160f696ce3349b8e12b8dbe05196da58d88f648d50634188cf633a9b8d418c00e59583da5a196aa14580760ff9016456908e3f4923e582912258d815e13884e615e86065b48c8610d8da600296ca315906148fc00e59583da5a1851601d83fe40691324549016456912e404917a4158c4e05484e213985525b38ed66e3860218196be58d88d202e865610d82362f78be23478e1a2748ad606980965b1512304f824205e4fa700396560f69686145963e01d83fe405915a42396621e2924248f966d10bd09640d90260fd800e59583da1cc8fa61d1842e31e8bde32196be00280ba5b4963644884ae59b8cf6181815e139878a5aa88d221e8f0e35f512300391225954a6359896860fd800e5958a621b086ca2fe8c1637c96d6448800e5958c4e1e290360f6924259b87b25af96aa23486f61009012405917a456905642386562f688125b38eca350855252a524340d902612a84a62f7800a10d523f1e287b25af88d22034bdb1e2800e59583da72b966e1ec96be5aa88d23b58811298d0365a183f600396560f6804600a80560b382e60b7963e01d8a622f686c62fe8c163788dfa37c96d631386fe1029016406915a44c912e3fd915244996aa00396561bf8c4e48f96ce3b59c2a347523f00396561bf807655682fa2b38ad648ed6c672c895148dc6167215127003965613a84ee138966d2f6c00e5958bda448c5165aa4bdb1e2800e595963e01d83da12a966e1ec96be5aa9c1e23491220ff4a6300396560b7963e01d903640996625a183da2f68bde10d800a02e9636298878a3fb966e1ec96be5aa9c1e14588d21029123405915a423880d3fbc3da13b84a5298c00e0b7963e0b880465a183f61b18bfa3028df637c96d63fb96ce29884993fbccca3348fee3e8c4e659b4a6300396561bf8cca5568fa2139966e33596d23608a622d18cc625f8b5e5b18ad65344fa3003965601d83da2f6840a405915a4238fd2332906259b8cd613b96d212986163e896bd418c00e595807617f84e215496be13a960a5aa88d220781823b292353fbccd2333966e18196d13e9c00e59583da1cc874a10c96611cdc14200396565af83da1cd84a6) (ReplayFast.packedGroup 6 0x5aa966e5af8e06334801a10384aa718900d02fc00e595868e2f996d631380121e280d60f687ba02f83961f1838e1ed96aa59b96be38184fe0068c7e103900e45d903633684a65b48142051960a58d855e0a485ee06880220874c7f0039656017807e01c96c65828a1615781b12f9c3f61c48df21b247bb1a380121e280d60fd800e59583da3388dfa1f28eb21ee86ca5aa966e5af86d61c3871213f963e5b58076313840e403901e45d911240d90ca31f855e5828be600684a531fc00e59596d63138d423528c662749c165b140bf1a380d60fd800e595955a02f89d272c88d25b1960a314807e2f98c9631f4ccb44490c9325c00e595852e5aa4c7f00396560f681823f4915a405840e38196a92f9c13a050813e59b96361518cea0ffc5d213740bf1a380121e280d600396560f680be13a854615796aa1f6966e58280720508c7e32584b23328cd65b48de25b28be6405915a42383fe2068e070fd800e59586d61bd92c61b243ff3b28d3e2fc8c6235f96d63ce83fd378c48e0354c7f003965601c80d640f915a4058be902fc3f655680be33a8c7e33cdc121374c7f33a868e03583f600396560f6857e17285d617496625b4963632180ba3518bfa30b8c661b296c61b5807e10284362f6cc3240340bf003965659b80be2f6805e59b80121e280d600396560f687da23c845e5988c7e403901645d915a40d8fd2325868208d924216a96360a4960a0508179325c00e59583da15f85ea72d84a931fc0d62fac8e22f9c00e5958be330f96512f6cbda03580121f688f22f8960a59b800e59596aa13f8be61a085e658d823e4994be755682ba0588ba12f8d55a6e24bdb59b8bda06c96092f6cd4a003965601c96aa13f955a3b28bda7268d452f6c68e004878a0fd800e59583da2fe8c2e1b286d6298c40e405915a423881926ecbfa3058d451a3c04600a82e61a396aa13a80120039656556852e13f8532582966e5b387ca25fc1b2234ca062e8479f00396565568c525b186bf72c8d451a3c00e59582de58f807600486be1aa82e60b3805600a878a0f6955a5aa9c1e1a396ce1e796d63188e3e3b28eb2206908e45690163fc840e0be8c522b392391e7c00e59580760f68c4e1039016406915a44c908e3fd90691a3c2de0039c1e58f80121aa82ce03583f61a383621e188f2117866619c96be5989c36529468f00396560f69c4a40691323fd80760bd401b169845e59840135aa800e59583da00483f61e786c637c96d6313801a1b082de58f80761bf840e405915a42380d61a388ce23e96da3b3881d1a3c68e1e7c74a59887465af8732006801203583f600396565aa88d25b59c5601182de58f9c1e01d879e238c48e5b2479f00396560f68c3e320840e1e7917640348d35aa87465af875200480d600396561bd876a4ef93c21e488321fb882a59b93da4f593923a985d63d547a302383111e7c00e59583da409903610c842e15f85be59b8d865b4468f00680120fd800e59583da1b186c237c82ce0b796d658f8c4e01d86fe103901a44c8ff60bd83621e1401b03583f60039656006966e02fc4fe5aa401b5aa800e595852e14c801a582401303583f600396565aa801214b84fe14c960a59b801b5b3815233a868d004c00e59587125b58c4e1c3963e01d96aa1b580d60fd83da103900e45d902640d80be004801a1b487321d1874a5af966210b966e15081521a384d670d8cf61a9c5d25b496361a8cc8602e843d10bc5a61e484aa1298bde002843d006c00e59583da31386d601d840e40691323fd83f60b382e61a882fa011955a10b801a59b442f150868e7119cc9006cad65b1800e59583da31380761039016456908e44b801a3178c665b296ce3b5881a2078d8e36c879223396d25b696be17a9c85006cad65b18ace015802a0039656313895273189d25b38ed63348d1d004d60a1c3963e5aa80be00396560f687125b58c4e1b58076103901a44c8ff6405915a3f4900e45d911a03583f6123845e1d996ca59886d2320802a01582ce0be8ace2b596c60048bf6332895227481820068e062fb40132b596c62b38c8200396560f68c4e01d840e405915a3f4900e45d902625f818227489522fc8c665b38e7a3b58e0600496d902fc00e59583da1c496d631386d61c3963e01d840e405915a3f496aa03583f62fe8c0a3058c223788dfa123845e5b2966239e96da23496ce02f8eca34f8d422748546157842d02fc3f603586d61c3963e5aa87125b58bfa3028c163088de237e848e5b2845e5988e7a5b688d25b3800e59583da313807610390164568c821dd86a64069132454908e3f4900e45d9036409868638688e2582881a25f81822748d46151865a59b87a21e4879e5af80be23085ae3ce96d125fc00e59583da04e800a050843659b857e13948e32b5923d234c00e59583da31380761039016456912e4069132454955a3b58e1a2b38ad65b18012582809625489d23479b8a334966e1a3c542138401300396560f680761039016))) (q (q (ReplayFast.packedGroup 6 0x6f2474f05485fa70b473703b86bf40991763ef46a732a8ca62d146a333d8d7d1a7cebe1a3ce6e3d2467b1c98e3d19bd116400465f05481a1169c08e6e281a112ccc6e2ba8e4d12acc56351443333a815215484e106dc1662e841af06b802606d442f70e9015006c3f6006440331b8e3d060ccd616d814612b40d70328b4502ad132424401b0b7871a715401305185aa12b40070358012006869e1d387461d286b25af9662001876e6e98182100865e19e80aa16985ba59b9636131821e008831102ac0d6001840219e865e06080aa0068746004874e6e988fa5b6876e23396aa1d296625af86b21a787321e2842e59b854613196ce3b48816422831245d8022425821e21d83a258d442f5af800e59583da10b91761cd87a2582440302a801a1d18012035800623e96da23396aa1d296625af87321e283f670d840259b936612c903a45e909a21d887a0e88f1258d85ee5b444030fd801a1d296621d196be70d80aa004874e03580066e988fa5b687521f28f4a10c83a258d85d20ff94b233d840110cd46a51b85d6100cf125b443ff05783fd060c0aa035800623396aa006874a59887465af8732004878a00396560f6963e7078076203908e422915a45d901610b9c4a103966e5b38c2e1f187ca1518cea1e740ab03580065aa80120fd800e595955a13a8c9614c84fe58296ce59b815233a87c61f284de234866e06b40075aa801a1d296621d196be00486b21ad869e1cc80d60fd800e59583da001963e7078076060966e12a80aa13a8c9614c9c3658296ce0548cea13785d617496d258d8c8602e843e4099176403840902ac18259b800e70796aa1e296560f68402403901645d915a409908e02a96d610c9c3652985d61a9443315196ce3b5881902ac78a00396560f6848e5b28c8210c843a70d80aa1518542131905e01680a62068c6e72344ab003965630f88e1100c00e595963e01d8be9060c00e595963e01d96aa0f684fe10b91764038be9001d6aa006874a59887465af8732035800e59583da060800613a8546157966e58285a610b91761cd400706096aa004800e595955a12a96c61a3966e13f955a035801206084aa5b1868e59b83f6006874a59887465af9c365aa87321e2800e59583da10b91764038bea00396560f6800601c84a6582903a285917a42684011a3cc661f187ca33a86bd12ad6aa006874a59887465af873200396560f68c5201f84aa59b84fe1a3900e45d842f409903610b468f003965259544b3003965613f83da33684a65b4814617b963512ac3f6006874a59887465af9c3606096aa00487321e280d600396560f6955a1f187ca33a84aa325960a234808e054840206a84de4278292175915a58d96d240b86a112accea5af9c365568cf2003965601f8c520f685d617496d258d8c8602e843e40991764038405060d6aa006874a59887465af80121ac869e1cc80d60fd800e59583da5b38c4614c868e403901645d915a409903644b84aa10b960a59b87ca0609c3612c96c628989de52b94c652e85d620096d23338d1d12cc8125aa800e59596ce14c8aea5b58f061bd8ed652f418300396560fd8012006869e1d387461ac874a59896ce1a3900e45d902612a960a01c83da1cc96aa14c90365af842e59b901e44490ca311875255684c61ee85ba58d81822b384b25b189060278ae26e18059060c00e59583da00687325aa85321a3900e45d90361d296621d196be409842e59b801213183f6035869e1ac84aa58290164568fd206089d227796c6241809e25489460168c5e7164183003965601c83da060800a10e8c8223847bb00396560f6801a1cc96aa5b385321a3900e45d90361d296621d196be409842e59b801212e87ca1a786b212a960a01c901e44490ca405915a3f4912e31187ba20496c628989de53a94ce06088020028d1e2f7843d204c09e0c847bb003965601c96ce31196aa2b384b25b18aea5b58f061bd8ed6535468f003965600680121ac869e1a3807212a96091a3d6aa003965614c8c4659444b324089de24944ab0238d4e0c8440302384aa06a814a10044ab0a4840358d88d60e8887502fdb8a06c401b003965602f96ce00685325aa401b5aa800e595801a582807202f96ce1a38be65b58c4e004878a0f68e063b58a61006c0be5b3800e595868e2f996d631380121e283da5aa8e063b58a6202f96ce035801a150966e334868e2f996d65aa8e06003965631380121e283da00184b240f915a4058401006c0be5b3868e2f996d60fd800e595801a01d963e1c3972a37e96aa3818ed63c194bd006c68e2f996d60fd800e595955a12a801a1b586fe1b2963e37e808e0c883120dd8ba26e28aee28081b1006c0be5b3800e595868e2f996d631380121e283da1039016456908e006966e1ec96aa5af8ed62358811006d00e45d903602f96ce0039656004878a03583da3349cae12c857e00681465af963623c82921a044ab02f96ce00396561a38be65b58c4e004878a03583da1f187b6) (ReplayFast.packedGroup 6 0x2df89e9749c6066fd5d232c98b420de5d1f2538c662885d1b0f09d17080820e01644af03384ad744cc763f35d0f3378d45742c9123808d715b6cf865b65d0722d83b5740d09246a8f2173fd46e2b75cfb025894973ddcaa46a5cf328c909a3c55cef05281a973acb662f15ce727a8b7e3b65ce339b88b63d55cdf0308135736cf763a49cbf3959cbd735c8aa7335cd300e8311733cebe3d25cc73568f1d2c5cb163a05cbf3558f1572eca1a025894d72dc08e0685cb32df8f1572bcb5a2f05cab4248a391f2c7ca2e85ca72b890ca6e55c9b0118311724c03604d4a5f33b8a5e2735c8f0228945445cc62350476f0d79115079c1e61db5c8741c9069720cb8646b5c7f2d690553eecfba4525c6f0d38059719ce563a48bb5717c3b20e388c1716cd0e3755c5731b8949712c1ba0ae523b48e8ad9393c9c22994e433938bfa3905c47328845570fccee3605bb73a98f4d2bdcb5a2bd517b3e1917952bcf861a7519f3178949461c0a231d842145ece6e42251773a98f4545ac9be28c51674388a31456c09e2525133356886a3c8511f27d8ba1329ce92329511b021808a2bc51170d48059444c9e228c910f43890d13c6cf6a52b469b0f192f9101cc5210140130f7801112bc3ee6ed43e70f9869910dc3de10d443f0f7843d0f8c3e212b44a70f884a512dc3e212d491f240891d248c90224849272408925103c3da1034a372ec8a352b7caba2b74adb2ae8ad92edcbb63c643a72ee83a53c7cbb63c74f172ed8f153c9cbb63c94a3f2ec8a3d28ccbb228c4a3b2ec8a39102c3da1024b874458b852c6d1162c64ff34568ff13f0d15a3f0510745e9105442d17a72450c345e90c1404d17a404510345a91653ead1863ea50d746190d541bd18641b50cf467910141fd19e41f504b4679049428d0a24334fe74448fe53f1d1123f14ff744c8ff52fbd1762fb509745d90953f6d1763f64bef4468bed441d11e2fb4b874438b85440d1062e14fab4428b852c6d1022c6401f3ea801d10ec3de10e4de32d78de170ec3420ed4f232ed8f216e5ce5a6e54cf30fd8cf170dc07a72e41830f881810ffc3f20ff474f0fc874d703c3f27035c330fd9c55265cca22655bf30fc9bf1361c3f236144230fa8421250c906250494f241894d37fcac637f42eb2b282e9115c3ee11544d70fc84d52bfcabe2bf4af32af8af12becabe2be49cf24389cd251c9062515c2f0539b7d252c90625249772428975139c3f213944db0fc84d9138c3f213844df0fc84dd1b3c3f61b346d30fd86d11b2c3f61b246c30fd86c11b1c3f61b1572b0fd97295a7cb665a7546b22694693b3ce623b344330fc843170ac3f27115bc32d99bc1708c33e0de5c1f2d98bc9705c9662d15c0b2708a216f2c1f66e8c38e22883b96e3d0ca3a05b8703883696e0c3321d04aef2af8e2a2bb48e339a88e15b6cea653a56cf2588b455b2cad657456c72a68bc55afd192437d11643741df07781ea016569f2a98bc559bce5a3a050af42b88ed598c87a23b565722b83bd58dcbb63958f193abceae3aa8c29582cb9e3c1519b3a1915e4678bb64668f19419d15a419555f3a88bb62158e5e3c6555b3e194b9555ce5a3a1503b2d8903953ac8b61a354d705b89e9534c19601654cf44d8dd9532ccde42e54c7377913f459916a44f503b38c903952fcb6e04a82ca0b1814a06c809602389aa2cf837943fd11643f54bb2da8bc952dc0d208950e346790e152cc08206854af2ed8e5652b4c7f0fc8c7d52bcd5a3768f22451cbea44d4de32af8de11e7cabe1e7514345191412bbc9322bb4d8b39b8d8a39e54ab22a8811529d1aa413d14641352a73a091834a9918151cc9de42a4d8b3af889e0e3946a1f68d8a70c546f48e8e8151ac35a4b1c38e0f052bb2708ba14a9d18645852433a78e0e1fd8ee13e2cf8a4224af72af8e322bd523f07b82c51a7c89e1a7523b43b916148dce123a051530e0912f1ce91271ea9076420d18642050fb3a48ae141cd19e41c4d6b35a90b943adca641c50cb2fa915d42ece6239a8c2942dcb662f0509f42e90b5426d1aa424d14643a508b3a98f4941ece0e3a0506b3969ba1418cf922f2505f22a9ba5415cf862f2503b2af830a2bd4ca72ed887232950376e2805940bc8866e950272ab8bc5405c6f664650031ce8fff45a90793fbd16a3ff4fa73439b753e8ceb23bf487b21e91993e6d0a623b4f132248f4a2e783b53b4ceba3ad8c293b3cac63ad8dfd39ecebe22a8f55381cabe2bd4de324a8aed2a5ca962708a1d35ccabe2bb4d1f33784a933cc2de1b04cdb0d5896a2d14cd335a8d7230a4ccf3a787ee3b84cab1a29a91329cd5a3c74c970d683b531fccea1374beb46791992bacbb6397883e3c64ae32ed8e5e21b8f19298c96226d49df4619181272d0fa3b8916a46247071a28705254c89a0d69ba521dcbb63a48f6621d8f1a460918646848e33228f4521ed19e42948773d988173a48ee1204c3426e947bb0e283b5101c07e101479f24a8af11dbc9ca)) (q (ReplayFast.packedGroup 6 0x5d2578b13f85025e2571f632990a142971d7a2de8a64985025e65e8b14284fe5cb5e87674975614b98d579ade8679a974e141972179ac51279a5e875e8992e14099d97a0de82142852e6375e835d784fe5cd5e7f1449aed79ec2920ab8a6979dc026011831500fc03e01090b963bd9a663b84fe6865e732a48bc179bd9265e6851a6885e6b14d98cd799c02e0684f8b3e28b264185e631758cf61365e5f0118321796db8a78381a1795c08e0c844af32884ad3d4cb5a2f242133d38f5239a8ed1081c2120818059794c096793c14a0695e4b3808de1791c1520695d9f0fb83ea1265d0b32c9d9d544c09a0288af1540cc0200b8c260c48e3e38154f73228cc653ccbf636052cb1dd822e2d68bca3e393da08b8d4e1dd87822d690622f28f8e1da94f24b2931b2a693c54b2cb5a2f28f5a3538a7a4f1969e2ac93d653d91a246990d64408fee540931a54492ca0cc8b566e58bae3438e0235c8e0624482ee27c82620da55034f294ff2eb9d0953ecb7e28c54f773693cd53cd4fe54094f253e9e462eb94f553ccd4e2a694f1791dd0a53dd4f65a794f1790c3be2e68b3e29d5d0b3a48d0e2d68bca3d68d4e29e89be73691a243589de2789d0a3b651af26f8d5627a91ae3c55e332d69e2e37c972a78c5e3f3188e3d78ecb5a78acd7278a8e0578dcbe678b5e3338f8c6e2bc5e2f3818d720b79e2b0278311789c4ba15a5e233d78e92432ce824328f15787ceae7505e1b00881a51a9c6a6115479f2d7879d785cce62735e133018cc5783c08e0258af1077d5260775e0b59983666185e071118619077c1de43dd5260ef83ba0d590f5780d0ba3d441e307881ee016411704580fe0165dbf0249dbd77fce9e3b85de7052822535acf4a35a8f4d776ceda05d9d2976bc38e0ee5d9f2ca8b3e26c41f325c81f229a5c6f30f96522f68435549c3860d383b5449ce5e1ce5023408891d43cc4ee683432b0e087f63a78329221c8860ee506b0d3902d3c4ce824608ee92e0c3862e84ae302081a5268c9be28e488312e87cd1cfceb21f543a737e86c90cbc35671b432b1a288524499dd908bdde60cb87824c28e122d3876a4bc822e0ca83364b8902e4bd83a64c486673e38f110e9ce5a268422f1e0832e1da92f23969de64c28e122d3906a4c48f6a3a0915e458822e41c8bea2779d9a4bd83a64b8902e221838e2ca83ba418930e2ea9dae2058e9273686de3c58bb64c1873e16f821a4ba43a71da87824bc886e2b887423c88b821098d5235683a64ba81ba199888218a506b3e3888b70792fd0cbc76a77995260cb9c1e50d432f1da9de6549832e3969c1e4f9432f1da9de65498e120bc9dfe7678f122f38bca7078b260cb8ba64d3942e2ab83c649f432f0bc8e122d58ade73f90f23dd907250e934e4f9920e481888a3e2832e4ff882241a5dff2f39c1e3958b563da9cfe3a08b762e9915e2fa8f16355942e2a49431767dc1e50f55273d688f63e38f925498e120bc9d9e77ece5a39593f5767cb5673f9d9e2e99df7512969e50e55272d593ee549946251783323838e923a09ca6457935a41c8bea7669cda3c5940a5148d5a0e39dea4eb4f132f28b262ca8f1177ccb662ac89b562fcf7662f4bd32d98ab22f45de7779877670793c577bcaae2f34ee73a78d0e3b95de71dd8f923909de64f45deb08683b9779c7761da93ba2d38f923e388fa3d6877639693da7798baa3828e923a0915e4588bea2778f163b68d0e7368d9636693ca4f38a9269a5de71dd93d5776c3367765de32738ba1777c68a21487f66a45ddb2149069775cb864645dd33969d9d773dc4e3f45dcb2ca8bc9490ce0e4905d7b75e9dce77299a214b9745773c4ee14685165d35dcb13f85025db5d7b75e98ea5c6850a6315d7b75e971614898cd771c4ee14785166765dc313f850668a5d7b13d84f25c85b1f3028e456afc09a108cc72108596b0278fcd323c1fe0b149a33da9d79260c9a22608b45207cc923238b4510bc42e207501765a9abe4059aa56afc6e21ba993965ad96a6af9b1d76fcc6a158842176ecb4e76dce122e99cfd76cce0e6e3ce926e38bb5549ce56396952576bce0a73f5dab1548c7d6afc6da6af5da719c8579768c4ca30a5d9f2d38e0a2ea9cfd766c85641a47071fd8705765db964a9d0ca55752434a99241400ce5e4005d930cc9d8f396955e215868a400d0024695d7b6e3955d0c9dd7a269431b0c9802a0c654cb3828e81222cea622294ca3e841370098135762cd5a3c85d870578059760c10e0165d7f05484dd75ec08a3f35d772438ba175ccb420f05cc72179cc575bced23d15d6b3958e81759ccbe3308c29532cf023188f8a5328f4d758cebe1f55d5f1848d81134c4d21f65d5b1039023428902135bcd6e3598c29755cc662525d5306e83b1753cd5e3755d4b45f8ed9443d10e27a51af43791ad433ce9e4335c43710908d6eccc5a6ec9d473028e3d750cdee38f5d3f05281a174ecebe3d55d372ce89b574cc9622995d2f04183460de5d2b) (ReplayFast.packedGroup 6 0x39d9f91304cc023048cc5207c81e3315cff2d39cfd087c14a087603f1518d49087c0c20875d130289d1180eccea13960373188f65703c5fe7036033052821d80bc2de1b3602b3008c1e351602771a9f25808d19e6ec9f25715cb5a3819c567d0601f264911a252601b345864e05d977d805c16a139601325a8fb52dcccea13849f30fa83f215949e72798b7227c600f07b8446188600b10485657cfdf3e463519f263919d801c2de1c386c9800c2de1f55fff2928ba17fecc663398d3d7fdccea34f5ff33158cc67fbcc0634f5feb25a810e26c5fe72fd8c1638f5fe37f09e3d719ce927195fdf1588d497f6cbf63058e397f5c55a3525f2331b80963f35d4b7f09fb1433ce9e4339d49719df227195fd31578d497f3dc2a0548ba23ae84e17f2cdf27e75fc73188c662bf5fc32fe8c1634f50cf2ee90cd7efccea13641ab05481a97eec4c61f65fb7340857976cce5676c5fb33188e397ebc2d20f95fab3a98f017e9c2160165fa331999697e7cc7238f5f9b1f3874a1875ddb3af9c121f64d1b27790d62eb8d1a7765f9712887ad773d11a0de551b2008e0e67a91822c1549720e882e546548f773948e5254ee32008e0e3b85d8323b94723b74fbb3579aaa3ee8dd574aca8a3579aaa3ee8ee96aacd5e2684a632d98a9a29854c75318e852edd13644e8bea4358b772ed8b7674a5a9f2d98a9a25889a626d808a76059eb3838d0e3b7517b22c9179452d0de452508b3e19089550cbc62c88a71543d8fa77099b1542d50e3838e0a542550f5438e1255057f360897de13f97f1670d9c267a9aaa1e59ac9670da9e676878e6705a9f1e987926a75f932428ac22d15f8f3458dd57e2cabe3a99b89708c18a06480596b0cb620bf9c2148ecb4e48e5a3b0d180dd61bd86e23688d6687da1e68c8ad661a586f6b088de693986e2b59a396b0d88e6b08ad66b45f8725a80dd523c82e5235f8326d89aa7dfcc5e3f3521f2db81320de4fab2d392353a2d6363a887e61a291a242087a939fcaba2e98fa903ed21e488805903dd1e64788059000c0f600080f92c1ce7e2c18e897ded15e2fa96357ddce567dccd567dbcf2242689a148ed23a3a250cf0e090cd742cb4e3828ada3a289127425f6b0d1810a0de5f632f28b267d8487720c87ee21d5f672289ba5772ddca0ef5f633a988ba3d25cf33958ea23559cf17d7c7ea19288ed21dce562e98e0a21d5f5b2d996c576dcb560bc9db57d5c3be2ca8bc57d4c83220993f5595c35a5955c272c88bc5257cd5629f8dd5256c9be3558f2246991aa4408ffe424914228c8dda3758b122c0895a2578cba341873a1d08e823799c2610d5f4f2a88bc62c88b2a29a8b9a0ec548f20988325235e233959e213b9cbae3b94f6733a8f657b8c83e7b8513339791317d2c34e0ec5dc313b9dc1329cf623295f472d595551a6c3ce1a656373db96352bace922ba5e8f33d9e8d7a4c1527a45d070d69d05101c3da1015f432d68af16afcb6a418472b1ca9abd2bbcb5e2bb56373a8883258d4ecf1ab8ecd53ecd5653e8f1d7cfd1423774fb72af8fb551bce0a51b8ad9297cba20588a5d444c9be4445f3b0e39f117cdc38e0ec5f331fb8ee57cbcf923d449cb38589ca2b75f2b3829b757c8d1a22778ed946bca7e46b5e8b7c889063088bfe7ca9f2e38e8e3e2d69e8a2bc5f2f2419f2608b5f2b7c7920d7c9cb5a35c5f1f241890a2d98ab204b89a90c2c9063088bfe2d88af235c830a38f5e8b0c29f1d6d2c1327a25b476d19a5e3669b497c8d0622d6822d7c7d1ce0f191c17a2c9062428b6e26c5e877a29e857c6c4fe57d5f170fe9e6a14c9e811efc7be2e850f343c9909716ce6e7165f133ac8ba1716c34a2d14f671518d453baca8a7164aeb3d98ae93b7cede2dd8ee97b0c15e33d9ec14a9cb564a995557c3c94e2865dab00d81a1730c0963199cc1706c15276a43df0f79c197c2c02e06c5f0737983e54b5c0724b55f0303b9eff3f1901d7becc063515ed721593114b5c17a10352a34a8882e4b5549f7b5949d7bdc8625455ef302b80ed7bbc23a02b80e57bacbda7b35ee717e8761773c84a20f8832521417b77381797b8c86e21594917b7c3a20735edb02c9b2d7b5c85254c443b02c84397b4c2360695ecf02e85c26cbcc8610d59ef34a8c2916cc14a08845a30578d8508cc0ce08c45871619a4e66e85b26a245871619b2e16399ed161c5861689a090ffccea15183fd757ccde3288a527575ecb01c96517b1c99271a5ec318184dd7afd0a23f25ebb2da90257adcd623c75eb33958f6a3c55eaf08694697aacdf21b25e4f020828e7935ea73378d3d719cf5e719499f2678c5e022894d7a8c2da0568059731cea273141132d881120c183797a7d76e63a853668a5e9b0228c5e26789497a5ccea31a854e3515e93152809206c50cb39590c97a3c5d613759af31c872239158f700a81a5632d8ca675992a13b9a25632d8ca13c851663658cb63d84fe66b578b33d9d7d5d2cd2e3c0571f5c7978a66f852e)))) (q (q (q (ReplayFast.packedGroup 6 0x622572b64e98a61b99aa51c6c71a5ca618f3168e3d862c03a0118225861cda636e9b717ddc02200e83227da5d0329f9d011b0ca7e7dd42e31b08cf20b88379860c2da0e6617f7bf840585ec15e139617703184557afdebe24761734629102532616f05784d585acaca2af8321859ca0a15c5dcf2d88306773612f02b806208e80ed5c6cc3a0f7891e4309029147c51e5c65c1722a838e3af9c1575cca5e75c60bf2d7a0bd72cd0e22fa9cb17a7cf8e3d4573702e859610d451f1479736145851a5e85737147977e14b9e9d147c53214d851e5db571b5cda12e5c6853a7a7612f149a12d5cdd8fa5cd852264b61633a98f863bf615f3978741856ccfa13661570b68311762c84676261530d09c5e84f614f04c8a61852d2ca1e1614739b8f5572cca3e28e8b0e72c61431ac874a01684161265f4f07e9f4d84fc3420ef44a705184a5032c0ca0348b460dd878584eccfe13761373b4a0b954ccd5654c5f6308b87856aacf867d8549729f9aa9523d4965235ffb3df9f3127fc9fe7fe5f6b2db9f697d2c3867d2601733fa015796cabe796550301495017cccbae7cc61332299d3984bc52a5c8612b3188e495c0d7020999805849caca2b186c953ecf222c394f96f7ce923c74a8f6f785ee2a3612331a841235155173268e75216c85a5455d772b09d75847c9c229b5b9f2db9b9d431cff643144471119a3924fc93e2bc5fa719181be21c8d5a171420b0829fa57e3c64e7e3611b2c48a3d2a3c9c22a39d31845c8a635a523f19a923d83bc66a07882b540dcb360d19035789c6627895d033559d0245a60eb32c8dd1836cd565075c8334e819a839553700b80520c454db3809d69482ce062bf8b5e71a52033198fcd466c12683a4e8b20e94d92eecb2229a495b20b884a50441cb3959199049e0da2da8772049a0ee2f18aa229e9c065569eba2ee8eb24839202482920650f942e50ca1164f98e567dd8d560cd81ba0728f224e8895a46991aa19a864a3ff90920ad937a1d0873a45a819212e84261a189561f79a3a05f4bbb1dc8bba3a293fe50f942e50c94360e089be2e98aba7204e8b54d903a4ff943e4f193e60e08e89845c83a21293f5844cb6e0c1a0bd843c5ee81a5497212949554dc82e2129535836c3ca836610b4158b2642261071139f85840c3f60fc87cd83fce323c160fb6b0805983dcc663188d7183cc08e0c560ef04aa0eb7019415839c41219d85791e7c79e1c98de1539c87253960c7202a0c5272cbaa27240d703480d5838c0c201660df377913e2c1412b837877e04a60df0f283ce497a0db70192fd12dc5b612d5d1f7478a1d453caae3534bef2fb914d835ce0a33354db21094d9220c8a622054cb2d394c9834c4124b960cf314840d832db8a27360c73448edd830de0e0696063278a0623b660bf24d911a783951202960bb334a06982ccf9652e60a724a89ad04ae0a604a83ce82c969e7aea0b70f3927d82cd282701942d829e0a63eb60af2ea8ccd829e0a61dc83ca82ad69e4bf60a704a83ca1dc9301393ca927098e4d828ca922f1609f2ac8d4d821cb6a2f1493b24e9f25760d286546ca9a49f44032bc8402381412b04a91670f390ff49b9c064f14a33450918d04ad0fe04a83ce0f288023838bae3538a7a28ca09e2ac8a9a49c9286396883a343a08654689be3c49d8245f8b023699165827c802383a09e343951a36993e620e9d81827ca7a383a08645f918a4f9927e43891022a8966e50c8b0245a4a333538a322ac9d0b1dc925d2c5cb0a2c5545f7228b4543fc12a0f3928e2b6cd4e2ac943928cc7724bf412b04a943604a8a320f292fd28cc12a50e93c63828ba62d388021dc93e63968d0e3c4412b04a8a320f2930928cc12a28c8e0a0f383ca49792ee2aca086546919232c90fe2b6812e24489ad28cc3ca4c3412b742945e0f3928a4f4812a200a086546877245f919632c93ee438909e2989df220e88ee514895628c545f5179d0b82783ce7429c0649b5d0b04c8e0a2e98b4e821919246290fe4408ade74282ee487609f0f39c064a35ef721b9ef5821c80267a4adb2d38ba62b660130d1a011705e0862e84e7339c9c15826ce6e2279d3951cd47223b60973968f1121ed63621e9f5d81bd4a61714a3726f81c228d43272588a9a2d983262698c6e81b8f05824c64a7e3608f1108499822cb662a68bc1535c56a1598d0253560873af9dda820c7da81fccfe2734b174408b1528dca8228d607b2d68e0581dcb662588a9a26a458b242858981cceda2df89ed739d0d62779ce53eeca8a1918fb9279c9122795f837e0809626a5c572d69e0e715604f3aba04d0c9ca9a2588b660c98a6181bcc6631589a581ace6e22c8f5528cc9be29f8da628c60672a2817634589e9818c912817ce027c949cb0bc89c9331cc563314e7f26f8e7d816c3de815c0b21cd605338b8e223345c833a89c8258d604f3c08efe3879ba9812c12e26d60473008c2638f5d472fc9d45810cbfe3088e3d7fbcbf27fb5f933038c22) (ReplayFast.packedGroup 6 0x82b8b8648c918a0df937e440966e74180f53e6cf9a0f491cd3e6ca861948f82556923220c8f1635591363768cb26d2467b47f921a24192224709f2619e87e61fb91de38c922919ec9067c99f423088bfe19e86523e094be556923220c8f163e6490b2d989062428aa626989aa1249a2152fc90600c80567d09f2638c831121dce9e2ec89be52f481758d91a22778f6e2418032015804e01087ee21d8bae205a05e03e538b20a9f954e1cea687953837d0872a7c94613184822505cdf1605c537f0e091d54dec3ce470525b3dc8f7e4964f1f3a88d563c753732d48802272536f7d087267c9514b3dd89c9438cefa34f4a3b3438bae26f8a7e4528a3a43990e2435913627a826e375514b3438bae08f82563ba914a27a536b28381a54cdcb6641852e759e92b7095962d4acc14a7869de54abcf5e76c48f723da1c94aacf5e6e3529722aa109386cb9a2864bef2fb8e19499c8ba07da13d3c5cbea4388d562a194f91dec5ee1a041274de92e63c5877a4dd81260f3933652a881273d89524e3882206e936e397969e4dfa1d2431a1d5049c77a4dda1d24a5812649952974a594aa2049cf6254882206e9c065a7a1d24ab92b64aa8e5e43192b14a5dc064a5477b4da92665a79abe352a1d24df938a3439f5a4e09d9a4e38f8e7a7877a4e18e427ca4f174de92e64dc8f15766ce9277553735a79abe8749366766937e4dc938a4e38e9e775a1d77d69381775cbae3438a8a26f8d567ba9e8209b90d227a5d9b4da926552fddd63b9536b5a78ab22f488fa52f53673e39c1d3c5d37a5a792e64dd9c063c5955a352926606b937e4dc938a34387ee5e8826204c96b13c5dc064dd969e49983ce4df93724dd9f5a4998b6a2f18a7a874938e4e09336395963620c8ea226f9d024318f164698b1206e93663ff96564db9d9a1df93694b9d2e64de5cab0869ba14b9dcaa4b960972d38e0a8255cab72a9376701a1d5736cbda0f75cab72a93794acdf5a4ac5cab5a7937e87c8b66418938a199938e3958d0e3a48bae2d9a1d27d68bc6701938229e926673689be35591ae7ba91aa0909ca987cd33687c9c0649961f30f192e5108d512108471b37c871987bc14a6df491f01a891d87ac3760db8b45879c04e015839a75d61e30f1928932ac82632a5153397833620e87e63a8868a45461df7a7822d876cf527d861d33d6a1ca87461d70f49265874cf824dd61cf3d694b9872cf5208b45ab16a80ba401a1c70738fe640c519f283919d870c2ae28381ad86fcb6235c41db01a8d165c6407b01e81d986ed0a23f280f1755c5ea45d4fb30229d551bbd26e383928d0b4cad601e82d237986ee3ec5f971fa9f9586dcf8246661b37418b9e73861af07d96556e3ce0a3959b8d574d5c63b595d186ac8a2204511b3d68f51293c1f60779e0e44682b51f2d05e22a8ebe2d08a4e0ee47c71f187c982fc30e82f61a73e48bcd2e1ce9e2ae8e0a2e1919282b61a32839e51867ca521f4619b3e18a621f4491f30e891d73fc38e3af88aa1f6591b3218cd616b9919721cc3271890062f7801170acf6e3958f21581c06a581512f3158d3d29dc8ba0868f562e58b9e29d8b3e0f0412b3b28129421dd1617f95253b8ce1273f4b7b70a8cea06d84e11f8c3f60fc87e12c5c48a0de4b0b0d083b11eace9e38388021a28e5a1ea8b7a3b8924245f8b0a72147ab39687aa44b8b164215a473ce8621521d782098969151ec16208954775e182625a54e8b3a2947a521882a51d547b209883651e5a436909a4a3639a455dec24a08f95f95a2d77a0989689832ce6e2d14e8b20b8e897f6e0ca2e854e37f69115537d62609896f1214d4e251f885253750370cf9035291ccee29189cd865ce563ea5fff0eb9ffd864c82623b49433198a0a3529d56250809e3d48efa81e617f85f9b936e49aea3639aed85fdaf26c08db66c35dc385f9dc677099a185fd8ea64b84fa6335fc70e283b1756c07e756891d7eec05a05f9fb910ec06610e8bda5945cf70d09f353c5cd620719cf63c55eeb3558a863a48eea44d9e834388bea45a8b0e3c554b70e394b579ad4ea73ecb9e7415bdb2d9905552dc8a26f64a4f2978f551eecb6a0d68e6e22d9d0684f87ba2e48bc62d18a4e52d5c5f20088ed6a8db1264e85066794e0742e91752bfdfc62bf8e062858b5e73e59173ce86161f45887317894d61fc9d6247585313a8d45610deea102571771788c9249d28e04acf7a04a42fb5c582fa24986f61b698855c5d71661099361bb9909610c6de1be99155c5d84261186e261449270be987e1ba98a10bec6fe1bc86e66a8417379a9e8214e850e5c5401f1bf8ad60f68c4a240a192103817285f801d05cc17224982f9864cad6406a17f3fd82f97dccc4e1bf80761025deb01aa17e03b5cb330f8409646c43600283e1426c88e77a4f8b4269eb5224c8923e258a72fa90e23559cb20e894f9622c0c277958570869655431ca7e7dc492743189250bdc2d20bd572b5ca988a61586de646588b1bc86da)) (q (ReplayFast.packedGroup 6 0x3f5912255e837a01b807a567807656183ea2b08aca030805a04e9c791f0c61201d871e56146132e48b8e2b18aca18487da1f787461b24613184956601d9586120807a56780765619dbe56d8dba56c461301d9586184847e5544613569816e2b18aca1b395a201d95862af86121b899ae56f461301e80e256980765618abe2cb8b1e184822e1f09d123fe918685989b51f0c07a56780e22cb8b1e26c88de541461301d8482561456f3f180ed01ec07611c958501dc07655f95ba184407757095b2184807601e957a15b959e1f0900e30c83fa566456f12286110fecc825cd407b01e861248883fa122856615a8a12793407b15b95aa01e95be57086122e28b2e2c795ae26989d6020956628789da50b49d70fe922218499b213a8ac62af9cde1df8fa639189d631895b515bc61201d848a18487c215b959b119959966cc29a0a38565332c08a480407b48884ea01d95c256c8c3e1bf840e184807a56a8cca566848a15bd5c256c8c82184808a4038c3248883fa2af959e5cd957a15b894e264991737295ad15bcc0231999b215b4ccb119861101ed22213a807657095b230f86fe103901e3328079570c49618455bb2af8aca0dc8f9f021831536cd01e3329c35184d55201983fa36c959e1f0901e3f18f9e57095b266d957a126991618495b9645d59e48883fa15b9d5e56ecda656e55c356780661f0901e3f1846a56680b209e80ed52fc59a7b64f9f56b8dca56c828201987c24078fc603b80b211a959936cd5520199222123865a19d845e1f095b2566901e02c8fc636c95ae36d94be56d855e5594db336c80661f0901e3f192223e795b62e48b8e2e280ee363824a56e957a2949916303822936cc0661f0901e3f192225708db256d8f9f157956609880ed1f0d22213a96523e78c4e30f86d656f87c256c5abf0ac8bc5488dabe48880661229551668c0b203b52236af81266de9566668848a554848e48895b1668cb1e0ab8bc5488db4a6688c4e6af8682117922215f959a73684096dec52e5695b4b6af8b1e23e8bc9668d9a256f8abe2c78bca3be94e16d0cac62af8e45668c12666895a51f0cac62af87c16afdabe56752232af86d61ba86fe568957e488a1256afd5a6145812567accde36059b702b824e03b4907165890566cc0822b08aca052a0e166ad9a2564850e56159a314c84fe56d58bb2c78ba161fd0323f981d15c6c4f25e845135c685125d1850e5db451314e8512668571b5df99b21429a2935fcbf22fd8d7d581cb3a3d08a6553ecb2e2968ba11f0cc5a39143e333585ae7b69c760f847bf1f087bd52fc06209a80ed51bd46e69c8db269f546f3648d9e69b53870e39d6110bc42e1034613052829629480ce184537f3d89ee94decebe84548533a28851007c07600747ab3de87a94cdc06a5c65213191921147fcbaa47f4fa701f8fa5312c0627bb4c1b1858c19243c27e24344473da9cbd0b4cc4a0b4410704184454aac8ce86d4c43310987d496c51a7b252573dc9d89494cdc6861524f0389605492c296868421f0a3821d01ecc4a01e523f37aa18d470c35e470523305aa07d48ac16a84e52231dc8319225c8967e6521b3da9cf1484c1c674a51ff2d3946d47bca8a7e3507b2d590793eec1c63ee51df0e59dd9475cf5e71946c33da86c1473cf7667a40ff03f923d470c10e841505b2129ef5408c08274f4fa731490221014f9b23d88c1306cf3a8674c0f2e88b360ed4bd70fc8026013815e43d4a7785b84d60e283b9243c27a0989775241c256195905a713912a5948bd65cd45a318185a1221d14e5a79f0d03ecd7629d40f72ab9f55010e1ce466403301091fe00c88ce86d9379015cb2645d40437a2803303d91ee475895248691d63e991de2ca838e2438886199890648a91ce2d58032015804e010923203e8d562ffce0a788490724191c1221d1fe3e991d60e3890e221925a233921a24180323068c220158c0e2ff87864db8e3a35e8f960c592324888d566de8f9a6d04887475838e22151df475905e475838e2439f922d28b5a477902e6e9924e492925220892a9477d1d67e48b5a2d98b4a0e3890e6e9925620892323de8032015804e0109b8e03e4fa7475834247792122da8fa5484d1d652a91df03d91ed470cafa470890635c51c31c98af12bec90600c80560c4a0422be4fa72549f913e6cad662e4b8739e8b42417490f2438ac27c448933558f723c848873af9d750c2c38e22140f703d830a1e28f763da922a22492310c2c0f64868032015804e0108b860c280fa52f9e9e48a8b5a48c8bc653f92122a9920d0c2dabe0c292212e1cace3088bfe4708eca38e8e0a3a78b4e03d921a3e68f8e2e14f9b3b28c1a2ff8f9a4848d3e3e951c303d922a4cd920d3e6dbc24834b8748c8d5643248932249385242d9de66d8516638481767499aa14598d519ee17283540f74839f1e48391fe486867a47080f61fb8f9a48a40f74708a861948f822d38bb200c80560138042242921226f8ba63e6922a2058e0a) (ReplayFast.packedGroup 6 0x111c4464b2467f0b58311111c44619f8e562b68e0e3a4a09e4538d4e2a88a7a3d48f5a1e08dee2eb86c63b6918a440907a4cb4def3838e924ca8b564328d565104447827914e3d48f5a3538aa219f8ada3838d0e1118d8e7888b561e09329111cd0e3838e922c1915e2fa8446552467f1da8ada7a7914e827867e343954d19fe09e7a795221e0a09e7a793323d487822b68e0e1b58f5a7a79b9645889de3b7a0c61fd941219f938d1b1cd563a48bae34389be7a090d245fa0611a9d2322e8467f19f9f2e45386c682794fa3538b5a2af9da6789819271582aa8088312126803a0b5876a1a946c73538aa22d6a09e2af9c6a54486c67d09f263058dee5204adb7cb8ad953ecb5a7f8a0f641f48672da886551ec0d22cb8ba253e947956bcac24f055ab1b282f9569c3f60fa82f92b5c8022b54ac32b093d507cc1f227095a555ed59a68c84ee67846fb60f86fa64055672af9e0e02f4817205957a13f956555ed57a6494f433d08dea39d55a7008803606c55a359e84fe599559f61a84ee619559b13f85161bc9861561cb222c98cad55fceb21f7557b20584f263c556767484ee688550f770950e55984f214998dd559d8fa14398c5543ddc2771853254346af1ab9f6139fc6aa4114bb305484e114ac04a7c245132ec8e7d13ec51213e852a13d971914ac4fa67685225d744fb149852a13e974d554c04600a81b1399cabe2e846bb3098e6601686ba37f552f00b80520c8550b00e80220c8550774590f5108cb62108497f05983b1108d1861088d710b9c02a0b9897d53bc04600a81a1530c02679754a30218311524c6320a0824e5c054831eba15677840570158bc93adceb637a8f554e1c38e1f6537707194954d9ca7a821522301198f5452cf520c8514744d8dd50e9c7ce0e987d93a2d1463ba4dd33e58bcd219c3420de485b4518dd1136c4de48a84da0e58ba1214ce8a214885a2138866524485b2169489448cb3275c507f7c9915a81e4ff722a93853fcc6060308a520a78fd705782253ebcfae211884a5204faf53b884252846bf03986be7b64f3f140850a5634f2f2fc9ef90f8c14214083e13cac0628164ebb17d82b5385de2a0c64cd33ad8eba3349e0120edad620e9aa5323dd3e0089de5222c022734483b1e999e520bc3720ad47af0099c991b1df9e80943830e08f8e52e86c622243831b187ae0e08ebe2e793fa4f092fa20e8f2e32393e20ca882d323c3821b187724be483b0e086c652e92f920bdc3a4d246c70e086c64b293c11b1c6c619986c60d887ae3a98ebe20b831a3908c8e4d183c620e9275323cea620b8e420d8831a1b187ae3a387f62d58c8e4529359323cb561fd8e8e20e914a878483b3838f8e70198be0bc943520bde9e1b1c3621eb83823a98ebe4fe87f61b18b5a1e19cfa4d283c62f28c8e49e46c70d8831a1b182f250847af3a9943a3a983824d994251b1ce4254298a10e0cea60e093d61b183822e794ba3cb812a70e933d1b1cfae2e79d060e0812a4cf43830e08b9e74187ae3eb43830e086c63cb8e8e52e8f5204a92e24d68f7a4dc46c71b183822008ea63ad8f7a3838f2a6b49ace3908e3e2d6a0f63169aca3639ac51b1ce162e786c6741883a0e08ebe20b812a0f48d4e4988ab24d34e172e786c6741883a0e08ea63af831a3cf8e422008e1662882f220bd2f620b92e13f4cc9e25d4f3f502882e4d6483b1dc86c720883822008ebe3ad8b9e1b1883a3cf8caa3eb9c3a4d04f3f20e8ebe2e7934620883b60d08fad20ecebe20e882e4f74f2b3cf8f2a6b547af0d094ba3cb83b50e0cebe3a98ad63ad940e0e086c64fc88261a29a923cb94ba87643833a98ebe3f48ad63e08ea64ec8ea63af940e20a8e8e19088ee429907e3f59ad622d87563cf935e6639b1a0e085ae1eb4fd73a988ce2e78f2e325935e0f3919a4a34fd33a98b9e22c87724c383ca325935d323cf5a4664ad71f9940d2b0c7ee4ef49d72a489c272e9c09267cd0e7cf9ff91f0caa232346132289d1915ccd32049441f2649c8d103e05652f42d315e8125099ccde3188efa350407b15c812501dcc4e103406f01d9586184871e01b861256980765618b922e38abe55f82d201e88061fb870a1c887de56f8ed656d856273094c22b595a901ec2d2099957e01b8612569807a56780765618b922e38abe104937614987fa56d9cc256a870a1c887de56f8ad654b42d301d9586184807a56795a60b495b614982f710481250b4d57e01b861201d95862af9cc256a870a1c895a20b495bd01bc06e099cabe08b418752f859a471406f1848076561841e2af8aca1f08316569957e2e4861201e959e01d95862e38abe1c2872256887de56f89d656a8ffa01b899e264991656c406f2af807656195a655f8b9255986121c295a22e387de1c895be27595aa74489d201b807a56785221b5955209981863f48ff20d982f5275cad60b4940a1fb94211f0c07a56795a6559852218486d601d95862cd8b1e0d887c255f806e1c295a20bd8ff6))) (ReplayFast.packedGroup 1 0x432c53214d979d37bd7c2655852e6bf4adb2b68d4a14781252b6c57a159a0f67fd46c748c87bd)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35439779849),(1,14317711826952),(3,14315832778760),(4,10492233063878159),(6,32932193941),(7,2110114892727458310),(12,105667),(15,17556679805063),(16,25809986079),(21,34426714862),(27,55399466),(29,10281883819592196),(30,16241463466028),(42,204605),(47,8810551537900164),(50,2272739312683850210951),(53,16934037429895),(61,14113035854478),(62,17556538482335),(63,27963236999),(65,13629984676999),(68,14657823253125),(69,6836920374334601),(73,88108),(74,32801311),(77,7047339142091398),(92,16240656586797),(94,10312046829900804),(95,6838640511356036),(96,20493313791503),(97,2001853407536357385),(106,7189454645172868),(107,27425579149),(109,17208107947659),(114,4512343402786878),(118,1967268544432590345),(119,6838846670840452),(120,3500961728144154244),(121,27835835019),(124,7332597449693831),(129,3735817413582200452),(130,3735818307338051204),(132,4620674419198098594),(135,11978432912009),(138,14179607584911),(139,108737),(140,7259960295104138),(153,17693851638444),(180,16241461893164),(184,3897666902407590536),(185,2310119822702490229386),(186,12252775786643),(189,47532588),(190,16791486146613),(194,25953123982),(198,28501422229),(201,4566454887348279497),(202,8597867883039),(203,6836922120737924),(224,66975412),(228,17349448419500),(233,3429327725530789010),(247,20217631100425),(248,3908425483557385),(249,10774259677816338),(254,20217631886863),(255,31856088719),(256,8883120926714004),(257,39209687077),(258,20079522630148),(259,3908837794910724),(263,14596634151561),(264,14661452909209),(267,1145501828419633039876),(268,31858448013),(269,20217228447238),(270,1840990801943611913),(271,10351222040579590),(273,55935633),(277,15829952974470),(297,10488934797694479),(298,16317984118956),(299,32125832847),(300,17350243215509),(301,5372203513187933706),(308,8812267649719962),(309,12805221734026),(310,8812201611188395),(311,16103756617354),(312,16105367230090),(313,16105367754378),(318,16241463466029),(324,14680278366460442),(327,16241461893165),(330,27425588877),(347,27833537924100),(348,34019330604),(353,4403900197238269999),(354,7085755747341444),(360,32126883471),(361,8810547236905101),(362,1838984260057308682),(364,7258857692535430),(388,917867026478157557998724),(407,11842739051140),(409,66945695),(411,219929),(414,2310249176993399355),(415,12389946567300),(419,17626477198519),(420,9058839049895598),(422,25809665553),(423,34426681015),(424,17486885510315),(425,8810551814739610),(427,8564396093171352),(430,2310247085608601717892),(431,1024624332264245038084),(432,8737996962830),(433,7402901781444267),(434,16654588274322),(435,16655125145234),(436,16655125669522),(443,17341505137168),(446,2253679091545940451364),(449,5552840766824147476),(454,32931145365),(458,32928516757),(461,20274395483140),(463,17411578094746),(467,16447085301389),(475,6838365632402564),(478,8422282870464655),(487,28642218677),(488,12389946041485),(490,4402521614085685),(491,24199113355),(494,8984613942538896),(495,14458252261035),(496,14248599954056),(497,14458251208363),(498,8986473402285722),(499,25550480554),(500,34154060974),(504,17205419656858),(516,25550470809),(517,7330466882428973),(519,8213655783575702),(523,6202983604100236),(526,4618383304041723963),(532,6768205737049151),(534,13484425395359824),(537,21380802696),(541,605617491527142007141914),(542,4512335741351469),(544,17548612034221),(545,4259434406292824708),(546,24199113351),(548,13449173369913918),(549,8386755707362986),(564,8812407777735821),(568,17626477220583),(573,99007),(577,1154648567740374532),(578,4293630999095958058),(579,14317310190089),(583,22279223282185),(584,22278554290692),(585,17336652545552),(590,32809265869),(591,14872049166469),(592,16314620021420),(593,14595962014340),(594,15695473642116),(595,15696547383940),(596,49114783),(598,17479728659999),(599,6633810993006549552),(605,15833181032070),(607,11772410535051),(608,8671395412546198),(613,32132126375),(615,1182847085213703763504),(616,11759150178277902),(619,15970888681608),(622,32677140652),(626,1182847719083229604377),(627,16108059989642),(629,8319208362187464),(631,213885),(633,11694763786934796),(636,23667754636),(639,33885099717),(652,195441),(653,11757019469463057),(654,4512204346661393),(655,11759150178274318),(657,4312844351709197450),(659,1021999240034153128345233),(663,8812545216427151),(664,31192879752),(669,6697835918612127),(675,14252499100335),(677,14252497773196),(688,8879267765320244),(692,17694791139519),(693,17342289705525),(694,4547242913435830412),(695,11970670340647444),(696,14038137640073),(698,26267918565943),(699,34017225417),(700,29046966420),(701,34013014676),(702,8881333812947096),(703,16799417837709),(705,50499479656),(706,21381067406),(709,14867203697812),(710,7732335187937758230),(732,16311525660298),(733,925188334741497928169585676),(734,8812407772764331),(736,17208107941523),(737,34288006815),(748,16105367230093),(749,1743736115787415566973964),(750,14940098106510),(756,67211921),(757,25546276491),(758,151333),(760,20080191621636),(761,32931145362),(762,211839),(763,300367173520457916459018274),(767,8744179642453),(771,17207031053978),(772,61182115),(774,17693038444175),(780,199463),(781,32936921749),(784,22279761463812),(786,18145167022601),(799,16309915047562),(803,7259960962522765),(805,25549422234),(809,26267918556703),(810,3429003009867935285),(817,31870799048),(818,16315023723145),(819,6849983638758523451),(820,2365785760026263641762),(822,8670227179323015),(827,32139748506),(828,12806297577109),(838,3848456388406383237649),(839,16455825725612),(850,33885100204),(851,109264),(858,2365785724841891552930),(859,4602202692574348450),(860,32805857988),(863,34154072750),(865,16448965138058),(866,8984890031817887),(876,20150530116117),(884,34157469888),(888,32805067465),(891,4259572111375388717),(895,17212950832818),(897,2365785831087581267106),(901,8599854395763346),(902,16245767637147),(912,33887201460),(915,62496461),(921,33610372250),(924,8142461598002838),(926,17556546614943),(927,17205419666067),(930,6904026833477722129),(939,8918925657080994),(941,17556413734078),(942,3176703176267339912),(947,17556279490229),(948,8989294401258658),(951,13378874294458428),(952,4511720895965716),(953,13378874284210235),(954,6633810855835492369),(964,1182847580272982011964),(965,14539958832102417),(966,4475572834557999),(967,13449243297348667),(968,13449243307596862),(969,13449173917031486),(970,3697525403949577),(971,31870261420),(975,14521833117197),(976,8707408316169910),(980,131285),(985,16317171196587),(994,6039335844072684591),(998,17480431529134),(999,14588969297033),(1000,34426185915),(1001,10218657829),(1002,25855734098485),(1003,8950597801247295),(1004,16313948932745),(1005,16933632445590),(1006,4511031954267665),(1008,203529),(1009,207625),(1011,15696548432516),(1012,16451656322694),(1013,7259960828305030),(1014,199439),(1017,207631),(1019,215833),(1020,16452051345033),(1021,34274632863),(1022,28506688165),(1023,215863),(1024,13484350219510806),(1025,20217227660815),(1028,201509),(1029,9023990740877365),(1032,11839114910345),(1033,56728209),(1035,25953123990),(1037,4510436548685929092),(1038,34013014681),(1041,17205419664531),(1042,211759),(1043,217903),(1045,66976472),(1046,6768205724679711),(1047,34274623126),(1048,66433217),(1049,203571),(1050,25953123987),(1051,213813),(1052,211767),(1054,13238136806599193),(1055,16798209906888),(1056,213819),(1057,3500962348770598532),(1058,34291969214),(1060,217935),(1061,199487),(1062,14250881662618),(1063,222017),(1064,208709),(1067,13273313110947888),(1069,67215561),(1070,8989020060222626),(1072,201541),(1073,2310319543990647822),(1074,8172409708370469),(1075,605617924788393936975391),(1077,213837),(1079,219981),(1080,9059251769690316),(1082,193335),(1083,213845),(1084,3212766662235806251),(1085,6838846670838916),(1086,13449243309403679),(1087,47212560),(1088,215929),(1089,7083676930625537058),(1090,7081983121665035268),(1091,6038629745811559436),(1092,1016519721563463126084),(1093,17350253728940),(1094,109185),(1095,8812407778810522),(1096,4512306618661682842),(1097,10915891057026070),(1098,203559),(1099,17349179200204),(1100,26268053302831),(1103,193393),(1104,217969),(1105,14504772185923632),(1106,17616384369796),(1107,55941777),(1108,4472889954560543),(1109,17280318675596),(1110,15695473642133),(1113,24176257055),(1114,11759150178277958),(1117,17626478013678),(1118,34291936943),(1120,195449),(1121,26488166565),(1126,25807880223),(1127,16039741299332),(1131,605636479971803279432204),(1136,27025808519),(1137,10383794401466384),(1139,26130198591541),(1141,4477020787488830),(1143,17551702193803),(1147,12956659805870609),(1151,8812901214788),(1152,16315023723140),(1154,16796194261652),(1156,4512200185372177),(1158,4473923436055611),(1159,27017948308),(1160,27419025549),(1162,27291900075),(1164,27702433451),(1165,13238135859227189),(1166,4511585069476420),(1167,17350524261044),(1168,2310249176994182709),(1170,28103220877),(1171,13491065852421),(1172,17624191783473),(1173,26267916730927),(1174,20079521843725),(1177,17546996429457),(1189,34291938975),(1192,2346092744527199895056),(1193,4512340975054361),(1194,38044191),(1195,8744173861941),(1196,7262022815260301),(1197,5005534751367688),(1198,17208109275802),(1201,13081841052814),(1202,98868),(1205,1803272466924050954),(1209,6202225922679304),(1222,28105861172),(1229,3699591022661129),(1241,78417),(1242,7367090867868804),(1243,55937205),(1244,2310249450926533145),(1245,22962928639505),(1246,4620673727438085794),(1247,4477015813283857),(1248,28639844517),(1249,17205419660447),(1250,5660818100069358106),(1303,4439965969907002511),(1306,25146769038),(1307,8390129538368048),(1308,13414050599303216),(1309,4401715324812025873),(1310,8809791592407183),(1312,1182753680059745934846596),(1313,4293628933753561105),(1315,8949636802314815),(1316,7328126363509257),(1317,22962928639502),(1319,2346201817042747686455),(1320,12389946041481),(1321,196399),(1322,34274623129),(1323,34291938999),(1324,11839114384521),(1325,17411172293279),(1326,131225),(1327,20218437193225),(1328,28501420683),(1329,2310002200805417008),(1330,25855735950421),(1331,14504772184875056),(1332,1894291770786889143430),(1333,1569452108274776410200650),(1334,25871440215640),(1335,3175539957498389006),(1336,17350253717676),(1337,3609647075588865567),(1338,17626477194911),(1339,23124058253),(1340,16454885153966),(1341,16455281774766),(1343,14654327004749),(1344,8881333809006232),(1345,3501490389229839492),(1346,28501420679),(1347,16241463478317),(1348,29046950533),(1349,17487962431158),(1350,28105842704),(1353,49888915),(1355,28501427861),(1356,4582425417591062586),(1357,24201998485),(1360,31998451342),(1364,27425580685),(1365,25855730430007),(1366,66976409),(1367,26268053304887),(1369,8810965071124621),(1374,2253679302659554957861),(1375,17411173078170),(1377,16386434642598),(1382,3176525659607685669),(1383,3176525659471366676),(1384,3176524833227033096),(1385,32791930933),(1386,2254868677379136496693),(1387,8879680917633588),(1396,8599510254410288),(1409,8989016565060799),(1410,34021169307),(1421,51304497723),(1428,20079520532996),(1429,24607800974),(1432,13484419343480880),(1435,25855733575735),(1442,4185542542695096337),(1447,105161),(1455,195405),(1457,56729289),(1458,4402949244878872597),(1459,8670227180917398),(1462,34291936927),(1472,1921636923615767436297),(1477,4582425770742852750),(1479,6274522591290413),(1482,9019453372170293),(1490,17626208783053),(1502,6202088480580111),(1506,16447354001037),(1532,4257390680574286350),(1552,2003120250418372100),(1555,8174064213741621),(1556,16317982808109),(1557,27831131807),(1563,4402422453604756033),(1567,5316995104567464966),(1569,16040144767620),(1570,7259957204163209),(1577,14539958832373279),(1582,33611420826),(1586,8174891812573229),(1595,3428939870628241453),(1606,10505161318356519),(1626,15696548432533),(1640,18147180548612),(1642,8318034482592301),(1645,18148522463748),(1648,8316592448919611),(1658,16455824940206),(1659,2236333553466789681826),(1671,4402421487757457456),(1678,6977933679333511),(1680,4295746325535816752),(1681,2375007017424824913038),(1703,4186637457917813898),(1704,4620001234596689965),(1706,34291932831),(1711,29037503113),(1712,28628559496),(1735,16867335973044),(1739,20218436406790),(1744,32943220404),(1745,4295746327951757392),(1759,14038809516682),(1760,10915272581729305),(1761,9861050570910740),(1762,33609554571),(1764,16248989605436),(1765,25855733558809),(1766,5552520602782034452),(1767,15969948371097),(1768,25144671886),(1769,25550470806),(1770,4566173758381447842),(1771,4566173758384342178),(1772,17350252662964),(1773,17626478009534),(1774,25543124622),(1775,34021169339),(1776,67214025),(1777,17626474052795),(1778,25144671889),(1779,16383207117454),(1780,31998186126),(1781,8809174867466906),(1782,66976457),(1783,13449243309431870),(1784,1792762621681473227908),(1785,8847113526539938),(1786,2125489689979423114394),(1787,8953285390736538),(1788,17271987721866),(1789,16454879108267),(1790,12186336434820),(1791,27836910734),(1792,56726161),(1793,103057),(1795,16312200418959),(1796,17208099812491),(1797,8986473675191967),(1798,31855302285),(1799,131273),(1800,3500891359399975558),(1801,106695),(1802,26267914633790),(1803,14039616135309),(1804,16861283575442),(1806,25543128217),(1807,8424898648693914),(1808,5714582643904906274),(1809,16448428265094),(1810,14313149501455),(1811,203557),(1812,11841933744778),(1814,8986886527348377),(1815,5769119721336629808),(1816,199467),(1818,27432946341),(1819,970293154027735878660),(1820,201515),(1823,66976469),(1824,17413589785233),(1825,26737793322511),(1826,32130567823),(1828,7047339142091396),(1829,199475),(1831,31871313050),(1832,8882778939168922),(1833,2310319823828827673),(1834,27832180383),(1835,67218128),(1836,20080193718788),(1837,11839786261130),(1840,31865277069),(1841,26268053304879),(1842,16177315796634),(1843,17626476149947),(1845,17626476148383),(1847,7047339143139972),(1848,17557083483807),(1849,1970409670865994385496588),(1850,106697),(1851,7189451021032068),(1853,25140474510),(1855,34274628767),(1856,2310319543990651966),(1857,34273574554),(1858,24599605264),(1859,16455824414892),(1860,28507736741),(1861,3500961729889246852),(1862,917894696594268122326148),(1863,3826384948061870212),(1864,33191962760),(1865,16454879106703),(1867,29031213191),(1868,16383207118025),(1869,8706511870202504),(1870,17556546616507),(1871,11839114910340),(1872,17351061129396),(1873,33887211188),(1874,17350253717708),(1875,6633809683578380335),(1876,21381065743),(1877,4620675452405375663),(1878,3523669163792421),(1881,8530729728574626),(1882,25855736473688),(1883,2365785584796439774370),(1886,12117487982637),(1887,16103756617357),(1888,28089293840),(1889,3500820990655270020),(1891,4512334934206998),(1892,4512334934207001),(1893,4512342585667097),(1895,31184733832),(1896,2236207379969595496098),(1897,16243745966220),(1898,11839114382980),(1899,25550470798),(1901,4511719954344473),(1902,4511719954344468),(1906,34409627278),(1907,28628561029),(1908,8812892548628),(1911,3429007132901272095),(1913,7259957204163206),(1914,2430750301360646),(1915,67213969),(1916,15969948344968),(1917,66123852),(1918,66677879),(1919,6849983638758520891),(1921,6697148857523335),(1922,3176525669672703001),(1923,29046938245),(1924,31602362568),(1925,16314218419850),(1927,4530250033173981346),(1928,8744181226584),(1930,8599858832289938),(1931,8599858832303768),(1932,8881123489834648),(1933,3898616880453988498),(1934,16796187963538),(1935,17350255041204),(1936,8388131031955086),(1937,14041762306692),(1938,28642218613),(1939,27417975433),(1940,14045251968653),(1941,14592727393421),(1942,8810965062721677),(1944,16448965925035),(1945,11841665309322),(1946,34426678943),(1947,3753198628265556013),(1948,34416467661),(1949,28494080651),(1950,7297072978272909),(1951,4258721903255246349),(1953,7330053753970733),(1955,16447756654218),(1956,27425327757),(1957,31863166629),(1958,31326309001),(1959,66955969),(1960,3500503850672786564),(1961,17349448419532),(1962,16860746704530),(1963,14250078461599),(1964,51304526958),(1965,6886012574018337839),(1966,53818001),(1967,18224103066116),(1968,32123213455),(1969,14389802781321),(1971,39489129999),(1972,14037734197265),(1973,8947284342238744),(1974,20218436406793),(1975,4866107376249082886),(1976,6768202503454263),(1977,2273261659940338882198),(1980,18144093278724),(1983,150281),(1984,20136956529668),(1985,10774465836246546),(1990,1570500051329181030408),(1992,16864779537037),(1993,64072388),(1995,66431681),(1996,13378874284212795),(1997,25140472974),(1998,17414266386079),(2000,55937172),(2001,25855730413081),(2002,41756302),(2003,54345361),(2004,17479191789115),(2005,27967176334),(2006,106185),(2007,11267803901883949),(2008,28501960856),(2009,25144671894),(2010,27017947271),(2011,605636407630808374082574),(2012,39222266389),(2013,14595554095751),(2014,50633409083),(2015,16040145816196),(2016,1996074744839839226504),(2017,7083486392946823),(2018,17557479561867),(2023,17350255012005),(2024,16315023723157),(2025,10634414063631889),(2026,34426714860),(2027,10774259677816341),(2028,17350255041236),(2029,12117890635885),(2030,1182384384219665763208324),(2031,16311526185131),(2032,33886689996),(2033,21380013195),(2034,17350238758565),(2035,4601073143009588365),(2036,17349171307149),(2037,17349171307173),(2038,4511847229231805581),(2039,17349171301005),(2040,17350253713588),(2041,33887213236),(2042,15971962423431),(2043,33885114060),(2044,17349178923208),(2045,17349177612459),(2046,26130198594107),(2047,4511002735713009295),(2048,8809174861949587),(2049,32528492181),(2050,12461893047436),(2051,8385998717788807),(2052,16933632422535),(2053,27295046827),(2054,8315625251559953),(2055,4114897349886708361),(2058,31863167139),(2059,16655125145237),(2060,6132957785692806),(2061,16868134970027),(2062,16311526184586),(2063,17349171307179),(2065,33887185059),(2066,8177645701663889),(2067,2365748992359981996706),(2068,2356526148842069253794),(2073,11687544079538705),(2074,17557083483823),(2075,6903389177123722254),(2076,920352631426940247318235148),(2077,27835861128),(2078,64072340),(2080,2309561166894157608074),(2081,106649),(2082,67215049),(2083,8175373657131144),(2084,6633809821016818221),(2085,2310248489798629431),(2086,34288006839),(2087,55939729),(2088,56729293),(2089,8177439544283784),(2090,53817368),(2092,34157461657),(2093,26881327647),(2094,2356471999337510821538),(2095,28641159813),(2096,7614489037970058),(2098,8986886527348374),(2099,10278585284708868),(2100,12460411082776),(2101,6849983635535462971),(2102,14182015360576),(2103,4511585609490480),(2105,16242135343756),(2106,12963877775530064),(2107,1792492404809806188676),(2108,14588969297037),(2109,31869743317),(2110,1968078747561822850180),(2111,17419644021429),(2112,49903267),(2115,8989219360169615),(2116,28641145477),(2118,11759150178250254),(2119,16383207119502),(2120,16317976504997),(2122,8883330581113012),(2123,35437419017),(2124,17556546614959),(2125,2356327461936969899682),(2127,25543127694),(2128,287672037105858860957395652742),(2129,17557083487415),(2130,24474890292),(2131,31192879769),(2132,4582425151189889678),(2133,12390349482628),(2134,17273598859435),(2135,10915891057019926),(2136,66976500),(2138,28367202948),(2141,15829952974473),(2142,16105367754383),(2143,16386971770940),(2144,12803069782666),(2146,14179604701327),(2148,5769115597496151600),(2149,25855736457781),(2150,4638618518221577352),(2151,17486880005263),(2153,66429121),(2154,25144671897),(2155,24607800977),(2156,34288004767),(2158,22337053527044),(2159,32805062809),(2160,14388858017933),(2161,5315868105148994566),(2162,131265),(2167,130753),(2170,16933228982933),(2171,14038809517709)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27041,get4 s27041 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27041 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc826259f531f0ab86814b7d322215931d416d05a527951d4a7d2de218c8624a7505b41694897dbca865075ee37b09dad541d526541548b7b894897d4caa68295b833969b817cfcd564c15f2b4a183ce4d55f1f26f9f1d4a6c84a4a65f1f5af89e121ec83221e5f174bf9f130f4927d7c2df0a70194397c2df0a4c352d32d989a9218c8624b45f0f243968609c95f97c2c3d24a35eff2eb944509dc25e09d95ed5bcc26a5bc5efb21293397bdd30e7bbc12a4b851c747184357a2c04a7a25eeb00a808e56a47436ea8741791d9325f685b66335db35fb85025f6588b7ba95fd248c06a248579b5e682727914c9f32789b50a3c28e6224d7735d80320fc9db15e6d79a09896a937fceae37f9ba97bad66a140964d7b2d7425e795fe4cd9795675d9d61409929581ccea5819fbd04dc03604d5d6f2929231146d58e571851a55b56073ac84d9299ca66581896e75b5e8b01483993cfc06e3cf956d1d0c7426eb81ad7a0d92a5e785026755cfb64799ca140979145dca1273e4d3334c91755ebc5365eb5e7f37a9f9d76acca217e86a1168c5a212b5c530089da94b9c1521529c51361cba21ef816636152b74b992b609297f9799d9d279f97996fdcc8a2949bf5323c2ae17b8a523235e5f13a81a1018c0b20185e1b78696fa09295fd790d22a1f486a27b09e41791c27e57f5e433278a6978dc0ce3f559df64c85066775ddb7769afd789d64e5ac850659a5dc37709aed786c23e098962d780d8225be85365f65de314d979176fddbe6605ddb64a85066755dd75f685065fb5dcb6bb992614d9799771d92214199cd770d9d2141992576fd8c2141996d76cc6023345d9b32286a1723d2321b19c8d762dc7a5095d7f04a92614b6cf52391469f3dd92d9168c69e16858976a599261b9989575dc54a5e25d730cb83c1758d33a06f9269018c06203b591b71899194adc27a4ad5d5f0a19aed6cbc59a6cb5d2b1758cf674941d302b82520745d271509d7d73ec2ae15781ad73cc00a03b587f721900e10154e704f83fa02e987d526d49a539953d736ca527495cd707d88ba7725cd33559405732e0da50a5cbf72f9f52504883e4f75cbf4fe942a21593e172ec1c65075ca372e9ca24e688264e55cbb4fe939e21393e1720dc8272e882a211941172ed39a20c93b5728c82a20d93dd726dc9a4e7865249a5c9b191864249e545b5168d5635693a933eccfa85e41bf06f81c24ea545b4ed8d5e5165c9314097ad723c1b6139495b25693fa2189429720d39e4fe885e50a5c7b38294214a6c8324a6469b1a6934a49883d24b8469b1a6927a0f2925d71dd28e4d783c64c35c678059cc9716df262828d4d2dccbd62dc53174669315715c312855a00170fc08272481a16e3cce674c59af64c97a614099dd54cdb8e78b552b2af99ad534cd565344d6354c95290b5c2d678a4a833588a820719f6d70dcb2a78d509b254878535ac3427738d69223c88e426821a7905c2f1e0a0b1525c44608b4f8b3e29495702ce5a0cc88361ce52c320a94714afc06603c9efe6f54d7f5329289271d2c24af4113044a0f91d0c04a799442b00989c50cec42a0ce8741275cd7e2755b1f20f889156cdc2e0ec50af42b966d271c9c6747536b190925621196614ccc6424958d5a81b4f430d287ba22d93312e2c0964da467b2ea8679291cb8a29147bb56c87b930ecc9a3d04ad72fc9b1d2b0cad62b0492330e89216b1cbaa6b140573e180556f5c0662f850230a390216e3c7167f24c4301a8c41496cc3e496542308b9421467c0964675b7b767a141221caae221467b3de86796d2cbaa8255ac73dea0d516ac14616a50870fc9085272cb522724ee30bc8ee105cc17204947ab20987a967bcb5a15e856a054a0c166cc58a26d59af6e2a0c14b0c82620d92c1663ca0e4db5917461938151ac38e3af946a297a099631c8ba33446130cb86111f2c38e1f24a4f07d98c629358fb0c3893d63dde2e37c801a1004d6b0d288ae4cc4cd33348d691f8e18a6ee46130e388a21f88611637cabe83d9ca1631c3ee0fc861962fdc9e35058a32ca83b1078c03207851472a18d563c59145618c65a80257c3086a11d5d7c38e2289bd55d2deb614491a15cdc8ae3254d3734d99ed381cea65d28f023bf8d228148e055c6cc6626b55c322e80fa549803254140fb22e80fa0868b420ef517745d8d2642e55bf22e862525fcd86168897d56dc9fa2e852cf30295b54afd2ce20a92bd56ec83617155b73058d8156ccb6a22d9d0686ca13e7018b927229c593e8c8a63e19bc68148fa12fbce5649541eb07a80dd1a5c6962fb554f22a9dad448c38e3ac8f8622a908a4489bc62c98b3239a9e7270f554b7208125548cf862f354fb30c83dd534ca7e26854cf22d835a39b8aa6741a1b20ef8b922e79c8a53a8bbe2d1538f79185692edcbb63ba4b972e58b9a1f553335499d160ef532f06394d14caca0e15e51230e388aa73591226f150d335598a653350cb0f4928937bcdee432992a14e9731) (ReplayFast.packedGroup 6 0xbe8e3e014802e47683a60fd83ea0c482fa0108f8643c43a747687a601083f20e98f86489812a1dc91d24789cfe1ea91e90e9c3a647647a71e991f5010c7a601091f50e9cf5223c404348b88f60e989f247480420f291c9010d1d21e980420f391b927cc9f247646373db87e618d49f327c863230783f20fa802e0128c0223c8abe2d68d4e3d48f5a35192162a6a0a2069907e4388171351d1ba0fc83ea00b804a4518f1634090a605c88ee06988021f989fa4899f3a47a49f323ca09e48148f30fa805200b83f60c888f20be48f748b87a647d83f20fd88221f3883247a43a70fc83ea0fd91da15a83a623d89f20be48f70e988fe0fa83f215a8c1e014802e300914a54b95363538a123518fd623d43a723f83ea0fc856a0e9952e2d68e490e9c3a64764e4b3078c022f18a1234f49f33be90f123fc3f20fa89f275e812515ac56a3e348f33098c0239147a730983ea014802e30083f647687a623c8f524528e4a0be48f31e988fa0c2812630783f20fa8c02350950d1e9c7a623c88fd43ccc2630092d923fc30a04983f20fa9d7a483950d1e9c3f20fd87ce47a91da0c281260fc83ea0fd87f223f90f21e9971e6428506670920f80a8a1286947a743c91da0c281261fc83ea014802e1e9991e23e86e6452988d43cd1da0c281261fc83f20fa805200b83f666f98ce1b9986623e914923fd1da0c281261fc83f20fa83f654390f266f98ce1ba88fe67850f30fc83ea43c87a663b84ee64750f30fa83f643c478339787812fccbf253c49ef05b89ed479c0320fc9d8537eceb28564577006a02e37e8f0513ec52e636403300c9f5a483407b13e807905cc57605c41e307882b5446ce5648d4fb71628fb5184c21a7ab9bba70d92c5133c4ce1844bb718c8bb633b50fb6a890fa659850e63950fb13f8532681507b4ff87e64f149775a7897541ac75e1d487cd418c3ce4d34fd77018fd5411c3f276850031fc87fe4fe4fd73be8d3a252a1bd3e3d50e0494dbf1009a5e69b8d9669c44031008db63689a7d100c4026984cef6d18dae3709b612edcda63729b512becdaa36f9b6121cd39e50a88724d24a4714397d5279c9e65ba853a5f749e714c852e5c249cb14299a5197c51e197950d25bc396131957d078c1fe07841bf75881be071935524fdc1e2ad48f7012802e06989f115ed5127838579223dcc635686463a2484f3438a8a21a86463568e5e2ed478321a8a811dacb5a3538d7229e89e51c1dc66139467336d9a25199c2f24bf432b3a783290c2d4960c243a781195a50cac7f6272430b08b876a0ca92727cb87821da92f22d591e20c293de479822e3538b5a23d86724b287764fc896e0e98e0e4fd9dfa0f192ae3d7907a4d09002458950627784167838fd50cac22e7cb822e3538b5a23d87824b287761da830a78c8afa540888e0ca83a6446868a76494661fd8e0e7778b563969b966a4936249091622138bae41b950651387060bb893d0e9cb5a5408afa2af86663e383823d28f4e0e987ae8608ba233b8a4627d90ba27e841a769432b1a2930e0ca87f64b89a921999ed5223d40e49d92f63838b567a794120f192ae78893462138d522239cd140bdab21e599f12ffcd562ff5003213885e4e54fd77ed8edd25bd3f24f787f64ee484f25b884e21a941125bd39a21593b523fcefa23f46a329a8a6e25b86a13b0c71e4824df70dc94dd2ffcb4e2ff4ca728293291a9df5a1a94b9737da005111c33621b900243e404f0138036009804625c430b08b8b5a418822e44683090d3cbae3b6430b23d822e35387824b287761da9e321f3849e12e84ca4118ca678c87ce12e84ca4118b962d68afa11186720e3830a303902e41a8ec20d5834e78ea19e3f5841678f8e4e67b4ca7111951e32993424bc83c649c4ca771d8e0e3a496623298b5672992ae21a9339329d2e24ba8ca65299fa5598d262729925d547d51e4c450472d68afa84086723af8f8e4118f4e7339d463609e7e42e844679ca0f667b504778b904678a49738409fb9085c21625c41af13a81ad25cc972041538f4e38579100cd8e69943a72c98e62100434f840838e0d3832e13183a5104c4121cb529b22a8b867b89cfd218d29a21854e709094e54ccc8464cc536b3dc9369520e01e107538b1819bf507cc1f2714508317d9e35108d03a1084c2385a94810b9c0460b9499f3df899d1aecc221ae4cab1f98ca93b1c21a00c9d15134cec6134504f19a9e0518dd66258d45c71288ea220a86363569cc646891aa420904e4e285c60df9d5158ad26a0869285112c44a12648772eb8875588cbae7c7561f588961e1b996295afd2aa50555473df921127ad6be27a553f3e0953d21ecf6e21e553f3dd8f6a551548f3da953d460ce0a2ea94ca4609dfd416d48e416567f2ea9efd58cc5e61a056032648d4d57bd69e49f551f4a483c64d854df547977a537551f09e825609b95ed527cbf6784423305785f608c53234c8826e09e9601522d48a580823e58c548b098824a5bf5323)) (q (ReplayFast.packedGroup 6 0x6b393ca0a895ae34e8a21128c35a41794920e09ce24dd835a4efa1ae4e4882a5b68ac225f99ca1288675524c35a41794ea4dd949286b9391524c8ce4ef864220a9a1a3e195ad4ddc82222d889a22b91db4f193da4ef8ea24e48f727d693ce7ad91aa4249cea2ac8aa649b93764f2511b7d281153dbcf6e44640330fc8031223cf6222341bf08d81bd21cd3b621c4d870248d85413c1ee413463720c86353d0c59653943a70e98f4137fc0424764d8b0e98d892e5c07e83343ef0fb9491133c3f2133456775e85651d4c7522e545c73dc85c5361c6d67ba4a6715c8dfd147c602361421329982110b9caca0b942d314782d1563d5a259146b372e939d1aac3161cb42831aa86b21e1427766a806e5778506563424703091e5003c282003827609196254edd6527be93b566ed19a4b8565321088464d84283594828165cc77e1a644b7335814612d549305280ce016427709d949200342775248275133cc8a133596740093be1fa93c15c0c4c218745af6a299ba16b99795bcd9721669a092b9c7860dc8499097cae63904247097824657e565309499650a0d7020a096f105ec17a59454eb0e094e9520d9ee189515b456899a52059ff0c180a51d8ce6e1d859f342ea13167bc75618859c31308c2966fc2fe01659a742e8f494bbd2ee0f4926d659d4925c0823a5dd41eb0cb81ea01659576a09a6a36d9a751cfc38e228873d543d50e0c2593b50f8d5650c4dbf0cb83b133bd14e3fe4bb736f8bb636e8ced646d3e250a92fa4f09d924fe579332b8c2918bc62e4fe87fa509551f686979213d99c918bc8061fa940d18ac8ae4cb44eb18a862e2de8545068c4ea068531f13a951d2ecc4ea2ec4e3f13a8e3d37ec4ea37e529b13a931d25bc4ea4a6439313a8391049c96e049457b15e8125526d49a04950474118125197c4ea197538f4e38125329cca6049404f013812525cc972049430b0c28125104c412049591713a9ced642e0e6049563313a963163bc4ea70f54b313a94b1639c4ea7904dff37f8125581c4ea5814c8f13a8c8d347c4ea347442313a8421636c4ea72d4b7313a8b71559c4ea55958c713a9e59618d8620494d3734d812562fc4ea62f575f5d7812534ccd320494c7f13a8c7d02fc4ea02f555313a955114ac4ea14a41f313a81f13cbc4ea3cb45a713a85a54e0c4ea4e044db13a84d9408c4ea40854ef13a94ed0b9c4ea0b94a7713a8a752dec4ea2de426713a826512ac4ea12a588f13a9d0d5f7c4ea870518713a91851dec4ea1de54d75358125250c4ea25054e313a94e152dd4b604957cf13aa159490d242049522b13a9229445c4ea445488322081255ebc4ea7ef49bb13a89b95e2c4ea80a41ab13a81a95d9c4ea7f3520f48381255d8c4ea5e2573f13a9e615bfc4ea7a356cb13a9ec1598c4ea74f472b13a8729362c4ea362474f13a874d57dc4ea6fc4faf3eb812534acd2a0494d273498125158c562049455b1568125105c416049454b1528125155c556049455f1578125154c552049419f0678125153c54e049453f14f8125151c54604945431508125130c4c204944cb132812512fc4be04944d713a84d51a0c4ea1a046631988125352c4ea35241b313a81b1138c4ea13844df13a84dd106c41a04945671598125350c4ea350467719d8125196c65a04944bb12e8125062c18a04941930648125131c4c60494d3b34e8125572c35a39c419b0668125569c08202396b2560c366627468f22c868d449c83e44941a371481a205f81521f655377f1805954bc06e54b84f213b958d54bd5c613f9589547c2a652c550f1dd822e13a9915541d50614884f257d550757e850a599550349c868a49d54f330c9919529df0210244cf33d8c2900cc032133549b00ca04d411c032411420b00c8209081c032081537b00ca13525cc03225c532f00c950537fc03237f474300c8741299c032299421300c82114cac03275c411300c811135ac03235a52db00c98c53d0c0323d04a4f00c8a4d34dc03234d4e0700c8e0534cc03234c4fa300c8fa14b2c0324cb52c700c9d19334c032334411700c81150cbc0320cb508700c908540dc03240d52af00c9379490c0326de523700ca0b948bc032814522700ca0ed485c0326a7520f00c9c211dbc0321db51e300c9ea105fc03205f51db00c9e1d077c03207750f700c90f5474c0327594d6f00c8d6d3abc0323ab50bb00c90b93b4c0323b4514b00c9be543cc0326f850e300c9be93f5c0326eb4faf00c9ba930ac03230a405b00c805923dc8f6679976614b98e53e3cf8e65584fe67f4f8f14c850e63647a777287a614c853a5cb4e4b13c96411bec6fa63a480b20287fe5094e3f04981727a3851d351c23e6034c0f57296ca56043ab76b8c0e0ea9ba5309cfae52649f3638852e5d848f723d84fe72448f764e850a5cf48f323c993a5cf853a65948f323c97ae6c448f314c852e5f347a7652852e5ee43a739b83ee0fd88b60d68761010cc260fa805200b8c020fd91da0e98312) (ReplayFast.packedGroup 6 0x12c825e010853e57088ba544808667f8eb61e18606595453f1c983820068c620dd9fe601090ba0789e3e3908abe097811214f826612f84ba34fa1824478bc514fc72681a8eb61e185ce17f8df5078cd763d1401b0dd87260e08e422af825e010801a1ca8c7214f847e116809a79f854a12f868e1e1836e0bf8b4657081e201680d25378113498892649e401b0dd87260e08e422af825e010956612f84ba006811215ea06a1e1865a0bf83060b495c20e6938e56da08515ec4ba00684be0dd8726390825e01085d618085fa15e876e1e18ae60db82fe48f8fb66ec476f1db8761044c4ba12f838201086620b4857a066811239ba06a22c876e7b941132af838201087860dc836e0bf9266044839a085897e2e855670dd87260e08e4209797b65eea06a1e1866a0b49eba55957bb1c983825ed83763909fe609785d618082d202395662ec9eba71557b71c983820dd825e0108e422af98c60b485d217385d681a8f561e18b3a0bf83060419787016977b0599c1148dcc623be8cd242e9d551a3c8b248d876e37c87610ddcf861c98ea61a387860dd8bc95dcd0323f99edd443c9be3558a7e44391691aac3f600b80521aa575b27c8d9e13e548f3d69c1e3e0948d5d4d1762f356bb2848bcd5a9d9e214097a9313cc4e3149b35597d65e65086e2643565f1bd86da6ab54e35389cf9592d6a6593965e1b896495a9d6ba5a986f65a656bb1b686ea5ae5733193864a49e45776ef85755c9c3ea0fc85695bbe0822e8566b2848d490f8d936678998a5ae83e25ea4bab2ea9239596d41a29f941d524d4925dd56532a195393d2dbc63d28f2333790b9216c85a3c8537705c847201e52a32b68efa0b4529f3e19fa949bd26e57d850e14c98e1218c8624a8929d13fde264dd853213f967157cd61214c95f1591d27a05d9419590c3420ec85e670e438b0e282020ec55f7677926d29dca7657d853a14c972557ddde264755a323e8681562dafe4cd9add36cd92a6b69b066268db27dc54cf0ab81ad146d4ce146852214b9589567ccf633785694dcd2761fb87fa0c292791fdc7f64fe48cf233878a497928e3a787ee0f28f7a49895a24dc959e4a453730d6928e3de88ce497876641793724a295b2110876156ccb5a63d55a3233925e4a383ca4988f7a1fb91ba49c88261ea8e5a6b5a14a19e928a2d68d4e4cb98fa82f8f9603e8ab5567c8323e59ad555ac0c20164f6f7de8f6d2e3cabe55a969e7444aab2cb8b1e2aaa049226cb922e38ac62b287da1f7889a1b243c317a83c155bcab21a6556b2cb8b1e11f848226c44f701b84f655b84f255a44f714284f657155937da871e7dd54eb13f9561538d4ea634852e53854cf533851955cd0fe14b97d553adcfa14294e14f2d3ca140850a61153cb619852e60e49cb4f289c9539d51e4f29771538dcfa5d484fe5c954cf55a85165585493688852e63c53d34f4a1c927cd9ae27c850a13f97394f6df3e4c453d30c28f923524e4b563851639253cf4f693d24f38366392ce4a59153db4f593da0d9959d4f6d5a213bc4ee59a53d7611836659353d314584fe78253cf60f84f260e53cb14884f25d453c352588fa0c285664f093ca3be8d4a2859116338952e1699f42538490b3728da22429a2e13f98fd4f2c7760c288fa159949653b93c24f387a24f253cf525830a23e93c215981ae284a0854f2c5662bf822d4f0c8fa15a41a33ac81a1275ca923938d4e2754bd726a84922694a7764f97b614b9ac90ead22a29d8bd657d83a94efc91e01aa1b92dcc5d276b8b71037cb222ca80dd291d7f2775853229153bb77093934e4850e14c98d54e4d9f613f99494ddd6421439659291ca465fc533f5ee850a67d531b76c90fd3e3de5e0539b8a3bc98bd13ede8213e850a3e352ef318988d49bda026c384fe65751db5f29b0e14b995d459d5de55c852e56450ff5bb96ea13f96f93e3c4fe5cc41b748a87be06d44d73e39dd906dd22a5f381b6135505f0ed93c113ec4fa5d64f8b2799e013c7c15252c4d4728481ad268cd465e1497f48c9e1615a45c708d81ad128df1a57c43b70ed91664cf43bf3979b1d0edc3b685290fe0ef939219083b64ee88362da84a24f694aa55693be4f58ac23df85c64f3a0a24f294723b945c7484897d128d3923dc84a24f3878225f44a37d693c50efc3be4f38b6a4c68bc50efd0fe194823686a93be0ed93ba0ef93da3dc955e46a90920d0887a4f1969e487813219693ca53481ba56c97790efe1aa4ef83420ed93ba01088ba6aa932e4f59dce396867a4f443b7128926e4dd835a25483be4ef81ba171821a4f38a860ed93da3dc88323c78d5646a9092268897f4f1969e4f243b753a8f5a0d693760ed8b9e7388d520ef85c684384a249b821a4f38a8625486525b693d62b09a2228e94ce4f245c717193da12887ba4bb45c725493be4e4882a3c391d9128d3760d6804223384a24f68f7225493be20c8ea2077a1ae0ed83be4e48b9a06e81fa1908d5a17193ce1f481923e29a4a))) (q (q (ReplayFast.packedGroup 6 0x76a874e06484e60c2832e026859e85d889e6b2409b01f998215a89960a68aa20b1407f68a829a60883fa02680e264b856a0b4819a0398906019807e5ac9e9a6b740e723a88da6c49aca1808691038c09a0fe829a6089a2a03896b20b182b6467854a6b799da01a9c863ef99b5038c4860fe409b0fe809a12596b1026c3fa322829a6089a2a16580ba08d80e20b182b64679ade01a84b203983620d9989e120992e15a959e2b98c525d8878a1809aca23683a2075900e10286d602687c235e41d73f6909607544b30fe829a03882b6322982268a859602e82363ef8fda425848215a959e2b997621e286026b288da0e881d721f81d63c38a2a35e43fb0a6982268a85966bf83fa40c823616499da32085aa01e856a30c90523f1872a0aa96b212c86560f2800112cc2aa5ac809268a9afe08d84b26b78c7638a472b31e9a29164da2a6bf85925ac872a0aa8c7b3729aed1cada2a0a698220fe90323f9859602e82365e8813e3d081ce28a83a26b286021f48f3a3719b11164c0e233d9a2a0a698220fe902a40482b60b1815216488da6b286021379d766f5992d164c1520a698220fe8c32414859608d865612c9ade2838efd0a6c2360a69a2a1ca829e0a596b201e8cee3739cda30696ca294899631e9aca66088da02c85924714dcf1ca82960a682d21afc48224e459b02c859a1af4cef1ca829a0a5807a68a9b1233b8daa6c34cef6c4938a3719afd1cadc066bb829a1ca9afe68a8dae6c38cee08b8f5a15e81fa07d94f533bdaee68a8dce6c4429b0a682a219d96ca123a17d289c45e660429b0a481720a682a22898cee11e89ad33bc29205c82a245982a20a4969e289c1722899ade33b9c69289d7a26bb89122768a2650b51673539d11402c2aa7b182d13bfc09606c4d8b77b8efe4bb929d33fc8a684092ad032cd8a73f8ff60e388aa3af8abe78c91de2e88e7e48a8cfe03280fa63e89cd0f5c3d635ad5ee4a043d74a48f6a0f5926a211a0863958fb61dc928685481ba43143d74a4a1aa49d963686a92760d0839e0d88f6a46e91a6440877e41787e60f5a196402928a49f8fc235a8132487800233c95025a645234158925145de6e5248516148972d40dd8f21b69a112b0d52e16947f7054814e54b88d1037c2920a980dd078c1e262546b75b282c514ed5ae2b087f514cd16614c853a55846af1ad86ad2d8d0e21f3838e232480b2d89e0e40d45af58f98aa62b933661741df07788090b0c2c216b432f0cb9f35499c08205295692bed46e3718af9445d1166db9b663669a79167c59e0e888da51f417b01c8179494d6ea5b986e65bd523f17c8499445d2526a18d8e36e9a8d1fdc7f65094fb72a89519300cc023078d3e5c94f932c99d353e3daf214c994d3d1d892616989a076989d06aca0e02581a93aed75a23d4d4333a8d4137dc22e872494337d8d4e2ac89413adc7d251689f138acab22ab894937dcb5a63186821594d77799933e14e850e5d5486f50a93e221b93492ecc3724c84ae72ec973e0b449cb3a999a523ed65249e467f5d88a6d08bd49608b461b3878e2a30a422f08b861a23e950e0b481520c298da18688fa54382d219f83091a4ccf61a4497f148961125dc52614e95f913cc4f259c467325d8dc219c49776ba8dba688493b68a9afe3699b0d08bd49608b830a23e861a01e856a06b8d4e2839381186c22e4f4830a1868cea3e48d424458939186c30a4f4861a23e85663538a0a4e048b31939f0d20bc72e010480b59890f5186d3d22848bc62c7830a525861a4f0876f0248c6a3e3461b4f48a1618681520c2949663640cf033a0311d8dd125a78ff91d4d51e27294e51cacdb63729a291b7c27e497468f1bf986919fc65e025861b7d0822d10cda4210c8dba3669b2510cc4326c8458f2cb8ac65e445833cc945d15ed19a4d3453f1728eb912cc0b201a80ee18e94fa3ef44333699b290ddcaae72b43070c199bd0b0d6f2163858266742671d49d21085c8b6085425f42e8f55085c35a1d8420b8218bce1a68f5a4c541e307898821bc9911078c6de1b6984900cc38e2288e7e00c87d9044c80a41740cb0cb92c5026c08e855a16a0e097662e89c562299229006c3761c98e420e08abe006809a0349b8a0238042044856a31c845a79f868e1e182fe01680ca18686223ce94b9044c66a7978659034c17201e872a196409b0dd87263908abe7519fe60e0825e0108c6242e809a22988b222e87860dc836e0bf83062d181e248981127f8821608280d225d42175379e1a6598659078db8a860805a2e888d20859e15026c7260dd9fe60108c6242e9e3e390801a0978eb6334826634f865a0268a12353409b2af8726159847e120845a0269f521869c8a2d1836e19f401b006872601083760e09fe63908abe445854612e84be31890ba078843212c9e3e097853e3ad8a4e181a18234f911e0b0453f22c85fe20b878510ccc6210c855209999f112cc7260e083760068e422af84b2169855112cc7260dd801a78f8e42) (ReplayFast.packedGroup 6 0xd08b162078322046988a1dc845e33c9eca5c7826254042ab02694150a6c566284856901bc06e3cf850a53a428f5a793c50a2d48e5ae88f5087e1de087424f0b982da0be421f087856a1598a12548421f087804202d929e8588d2248d86827ae8785087c21e02d822f3a98f863628055087c0b645e8681080c3f620b41ab17a87d1067c8221f38851066cd4e821a0f1033d29e03340b734e817215a8d3a4a7830a523969e02d9415039c03a7d29de67d285e654940cf5a78a922708e4e82889d617b8bb902dd69e066809a5a7819a49f969e0f4a0aa50f969e067816e2748b6a0d0a0868288a7a283920602d882220c88466e9932e4e640b750c993a18c9c2a3c591aa3fa91364248dda19687d24e881c628f828a02d92be4ef9945026d06249f407f05c819a2ab84d649b8da24ee40670e388a26e89caa7d982022cd96ed004c4e642e8e79000c00201f8df60339279000cdf6004807e37d80ce0268822019929e49e948e4a49c2a46c909e23b8822026807e0338df649e92926c386325cc9c9a185860e180982266099da15a9c860398fbe11f80025ac406701f8df6033809a6c380663e0869d039cb563959c2a0f291a616a91023208e8502ec22e3e540672b49b11004daca01f88da68a80121a0848e122845e11c9afe5ac998264b8c8202c80662f88c3e403843a30c883610d40132369a2a033809a6c3857e17b85e2175982266099da0e880ba05180e60738fe23f7912a71c80121298bde209843d039c09a6c3807e1de98221a085d667685e266080ce16a8c8206a40e301c8be1033c0ce68a821e03980ce68a809a6c3824e29480e1093c24e02080e603397260269b0e01f829a60880c24999e4e0a385b20e18aa61859c3a737429b033825668a424f03980ce68a809a6c397a201e82423fc9821087c27a5ac40e70339d5e68a40e30959821033c0ce03896b1033c0ce09897a1038c0e260880ce0269b0e0398ff211d8171039c0ce5e882726bb40cf0339822038c24a0a640cf033809a6c38c8e6bb827e40896b1033c29a155992e0269b0e01f827e0929aee60885ee294924a4ac9ade2748fa5026c0ce0268d521af40cf11c809b03982d215a9a2a5c980e2026807e57783120879982033824e49983ee5ac808e569827a219925d093d08229280ce0bc9525087c31209380e60b4809a0b396b20aa821d0b3c0e60b49a2a038992e52f8bda0b342ab039824e0c4809a5c99a2a0b482aa6b2856a03895de0a38a4a0bc42ab20888da0aa96b24999526087431309380e615a809a17d85fe6609aca68a88da0aa96b2354849624e42ab09e8185093c0e668a807e36a9b1208b9731039c0e609382aa06a42f305783ae1ef87050aac48a5ac992e6f5901e3f182aa28997a209880610aac0e612296b2038992e09382ce150900e67694f2289424f01f818337d8681039d92e15f848a5ac809a17799827b6902a404807e03885d205c82ce03990323f199da3358c860609b1236781ab1239afd060dade24090c240480b201983da3d6848e6bf8c3e72c958a2488ba644180f23948ee1039ca0e0259915038c2aa68a848e6e4409b0389a2a0aa98220389a2a06096b2093992e019809a0d8859a0c49981026d8220389a2a06096b2093992e019809a15a815201f925e03981aa6b78c520c4998261098da01f989e0bc9f424a243130389a2a369846a6bf40e768a80ae35482ce4038c326cb80e666042cf6f584066bf919e6b741830389a2a0aa809a02080e215a815268a982264b807e060998202e9b2e40a90120b384062e29add0b3c0e201f865d060c0e2354846e24e40e30a6809a608992e01f818206b89d20b3848e5f79afe6b7891e03890bd0b3d822354807e6bba11e0948a2e4a1418315099da05185b6060903e4109c4e3f99bd66bf84066b7919e6bb81d328b81d1026d8225e882d205c809a0b396b208e807e0c4846266085c249a431302b823a04f857e17385ca6b283fa66042cf0b48492026c09a6b7992e5e881720b4807e0b396b208e80ae84b9dea3ef8c3237d9ece66085ca1a042cf12282d1026dafe0b4809a0a6c48a5ac409b0b4809a3ef80e330c9ece289409b5e88c4a560992e5e88c4a0d8823a02b807201f91be30f813e0f6809e02699827b3984240a86d644282ce0c4409b11782d101fc07e28995de01f867616496b2103809a038817208d829a60897a204f832e6bf859e06d9ac9167c0ae16e83a287183dd164c48a01f44b32769ebe84b440f0a6982202680e205c807e172998202e85ce6b285d66c3857e5e8813e08d83fb5dc9ed90cbc48e01f41d73f88fc203b40e311c807d026c07e11c992e01f82a65ac80660a6982202b82ae08d866a19d848e85f845e5d89afe66099da3208736401407f08d9a2a01f9b0e0759982026992e03896b2019840d0aacdae6bb41d701f80e711a8939038da2a01f9b0e36b9aee0aa82d2026c6be01fc09a01f845a660409b01f99823289a2a5c9829a608856a0b4959e17e8152)) (q (ReplayFast.packedGroup 6 0x2d68abe3de8eca50c92064d38f52080942e02e9c1608793fe46387ee3438a7e45081ea00083d24e88d4a7f09fee83d9ea649f81f619899c256f421f50b8abe7059f324ff42034539f1107ccf862f041eb1909d4d077dfee7528c623b49529068cd461548a12488917606881ea730a0f20778df63e19d4a43281f27268df61a688ba61b41f337d9a1e1a683d273f93724a341eb2848bbe3e198de2e79529077c1a23518552284922245d9cc283c8f864c2925e1949d4a4c39ef668787ee73f92f5068cdf63d68d461588a12488917629e816e3408f963be8ef22ef952a730a0f206893124c2925e4c08e562d386522e98c0e6e28ae25318cb24bfa07626c9306255910d068c3d24a481a22118832212926a49d94b649841a34a0928a4a48e5676d83b61cb81a21d1986d068ddfa0f4928a4a492724a09db60cc83b6104868644990763ff90d64698b75066de4e1198621065cdf61a6418f0d2833e1b2411337d8111045cdf652341036559b4e36e9b5503fcebe3d240e703984f25a340e7143852659940b725d968d026cd12000407f2be911501bd80a14397e9014c0521dd80a5014c00601b818e065807e2858a0628480520268ef23be8d2e34880a602d9eba8589f261aa8bc662e80e6016819a07c872e040839a077874603f88c1040c6ae30a80fe11487d2561406f01f809a3bc8efa00180a602d806e5a78102045802600aa1623ad8a967d392ba027839a1cb87b630994e1045c10202d807e0268ef2045894201f809a3be9f25045c0b6040969e01f809a0018d2e2538a963e18eb5040c56619a8005014c48e01440f743f931a1429571014c07e0268ef23be8f5a00180a602d856654b829a1fd8a1606588d201480e64b280f633181161148c9207a877e0e681023538315040c5662bf872e1ed93ce4c5986e4c240f73be81960148ef203992ca285858a04092d1039c2da0b9872d014c05230482021e780df1df8315026ddee001c07e34b80a602d800602680de15988f601b8682039948e3a98cfe3819e8a44740e70018bcd037c0065ae807d026c0062f380066f0807e34b80b60a68a121a088f652392da3e09245001c07e02980b63e1809a001829a2848a9227d8aa61a0806e7ce876664e89f217a9cbe53840cf0e388a21f6400702d800615986827a18f8601f8ef202680a6123876613e8da227c85ea538938672f40073e180b601f8ef202697323be8d2e3488d020298a0628594ee066872e0339b8a7ce94b22198006205958e4f386dd001c8663d689d21a0848e117876615f89ae03797c200192fe0f4929221e9275001c9ae5cc927a23e800616b953a0d993264b79145037c6821de85ea7d540cf2cd8b322e4952e1a080ce1de83c1033c202123845e163409b65c80a501fc56a033809a01f929e15a81725a780f602d929e037827615a8172029868249e94ee0398eee6e2931e13f824a291877a732926d01fd29e01f969e0aa407f15a848e01f866a1f4409b0378f5a068809a7ae9c0666e81ab0f2934d026c1a25a78099068d29e15a81725a781a203dc1960a482ae453902603d8b2a06a83b201f988638641a35a780a61df9f15039cf065829bbe3aa973659086d21cba0f26638199037c0b67ea948e43e40a706880a67ae80b60a38df60108786037856615a952e0658efa3bc88d2093a1564b280e60be864a18e8746413939d037c0b637d80a67ae8aae0a3821e010848e19a845e0a28292409914e2c880de0c69bfe4b287d201f8efa3bc82e60be428b1e181723ad8efa3539f4e0c688720be874653841a377b80a702981a23c08df6087828a02d41a337d80b6029828e0878eb23aa948e43e88f63bd901653b86cd029c28e37d80b60688efa3bc80a60c49732039c6fa55e959a1a340a737d80e6068848a12380a6285830a1dc89ae50589ae7c5430b8218785029c32e37d80b6123848a0688ef23be8d22039821e010a07a02984fa7a1868236889f217a877a538830a747842a2e687da4ca895a4d3430b2a38b663278d79029c0b60a3832e37d848e13e80e67a1848a029892e36889f21de94161ff830a49f432f37d80b612384fa0399e8601b848a06886823bc8efa0878da227c85ea1de94e20e1832e0b69bba1f6886265983090e1c0220278a1e26b8b9a2708fd26fb8c9a7c9a1ea0c6432f71683210c4cac2159430b62282524c641a302d856a06882f312384d5068c56a02d8df61a080e64ee828e0688a8e36d80021ff9f6e49e41a302d8df603993ba05c828e01082f22708a1a025856a1a081723688db649b800217a87fe1fc81a24fe42f336d80021ff88f9039cdf62a980e60aa42cf0009dbe4cd9dc5039c2ce05c8a0e27e80b609d8df60a686822a98a922ef828e0399f3a0bc83425908b162e785a50bcc1721a0857e40098ee1e884fe7d0848e1178f4619994350b3c0b637d829a1a0857e0a38aa62ef80422748d2e3be8ef228489f62828d7201b911e0aa9f3a0e190020b38e161229f6202986290b3c06e) (ReplayFast.packedGroup 6 0x2da926224990564a48e562f18a7a081812a7ca969e629928245791362579d023408b025368f05081ccb28538129072c3d6032c926498403346e803249d80ca4a393723df81a249783420f59dce0c583a65709282271827649a40cb00c92763e09c7e4a483d6032963649792824698b564409d6a7928129032d1ba3e08eca00c92762d691b62af8ace46f92920f588323a88e5658d925e46991aa0688b564408ffe45087e60729d6a04a8cba32d8aee0818eae57292720cc80ca1ce8d061a5420700c92760f5925e06887e60ed929204a963646a91423e0a0fe34080cb2379f5a257928500ccabe0e3831600c926a03291223ac92920f5812a4978bee46989521a98ffe49c957e1a19c09032c3164a0838e2d691ba2af928e6378d0e00088020ed80ca3af812a22a91de705a0be39f82064ca40cb0c583864a040330c5928246ea1aa00c80ca4a383874a4812a53f9f5a4a1436b3448385032e1aa2d68ebe03f80ca5d74033228838e2af8eb21cf80322e887da18492310d5c1a249d8abe2d6821604a969e1f242171489261068c1a21e291ba0d88abe2d68f820f2926204a8572085a0be0da8e0238d8e26192927239b835a22d8356572937a3368b4643c8ed21f8805a0569479192cb5620990ae57085890dac3620688f820f2926215c928e04a8b5681e9f2637882ee24c92827fe8d0e45f9192462800241c866e43791027a98d3e3389ce249c83322099b82555836a09d8f2a1da42174a3812a2d6927646e8abe0ed83821bb95b21ea927222d8356572a146085869a360858a7f9845e68c457385896da38c8329068cb5646e83624a48f6a0f288323a8963649881ca46991b232c91024278f523538b5a75a88ee02e8e0218c858a1928dba35ca07a000809e3ed8d2634e857245681a23bc932e308a12248f98611aacb6604a469f42d81291a6c682233469329e82e51a3d88e6e384a91a0d29e8588c623e1908a3c89bb5199cb66269465f37d8b610f5cdf60f5465737d953d001cdf6001419f37d819d18ecdf6250462f37d886d082cdf6082401b37d801918acdf6596460f37d9645180cdf655b45ef37d86b10a0cdf60a045eb37d905d179cdf665945c337d991916ecdf676245b337d862d16bcdf64a645ab37d8871169cdf658c459f37d9cc9166cdf6416459337d9ca1163cdf672f458b37d9c99160cdf6720457b37d8d6114ecdf614e457737d8851155cdf61de454337d9715149cdf6854451337d9199143cdf647d450b37d941d13ccdf64fe44ef37d93e1129cdf6506449337d9279114cdf64be444737d942510fcdf650a443b37d91f910dcdf647c442b37d939d103cdf64d2440737d88c90fecdf622f43f737d88c50fbd58e39284ee59343c32af8b8e3fe438720180010d9c9ae04a435739b835a5b3434b04c81290cbdc0604a432b37d87850c5d69e04a4313858929e3e18c62334430f2ae88750b9dd3204a42ab37d8dd10a3c68611142031ff83b507ac07a1598c6a34f41ab1c6857504ac1aa49f812a0aa943e0f483ce4bf934e2da955a52a943a3e093fe08080fa82893a250b882a09d41ab37d82aa3e0857a06a839e0aa943a7d3820106ac2aa3e0812a50fa1623e1929e7359f4e5b68e022f28bce34093a250c93e62d28a7a07a8e5a44f8e8104acdf60aa812a06a828e48193fe5af8ea220c96364d391a27d390d650c83120b9943621e867655282f650b8a7e1b089be2e9851206e94d60df9f4a48c83b22ca8b360d58bca2e8920e3bc99090b9cdf60c48f0e0aa828e04a96be4d39f4e64e81aa4ff963646a914220c92063dc8d4e4538e322bd8a7a50b907e0c0830e82485720b9990a582818a36f431337d8f0e0aa828e5af934e7d3993a50c81aa4ff963646a909246991023958f720ed907a18da1964da863250d93a22d68d4e4538a4e22b8a7a50b93e645a8b12763428f37d82aa06a93fe49f865218d905e0f4877e4bf41ab37d81aa0aa828e4bf83ca426934d0a3c1aa0aa812a3958eb28218a7a0a3934e254838e86a88122c293e64e881ba35692564cc91a646a849e3ff909255f889a1a19ffe449a11a50c428f37d828e0aa41ab0aa877e4bf81aa04a82aa3dc877e4bf89524f98332397838e4818eb20f4927e6f29f4e4e89432190925646991aa4408ffe4509b964498e021a18f0655f8d021279c1a07a895e4cc8a7a50b81ba35382ba10a91190a3cf72466a0b504ad43a3c382aa04a934e0809f4e0a39f150c2c7fa00042e706e82061b094310aacdf650540332bd8eb20c3803103fc8a63e1929e8588c6203f42771fb9ffa1909471080cf7a50c82024d394362d38e0a09d92fe2da83420a394aa4ff9ac6462910259b93e61ee9e6a5959d0686c8b92160428f3b29c2d09dd43609d8bfe50f42773de82764f989524ff832a0a2c7660ed42773828b4e3de8e5a0cc966e19e915e4ff90723fd86861ce88364e89bca7c442030808eca4bf934e0d094ba77380ba0e994aa4f993fe093c7aa087c77e0ed4203)))) (q (q (q (ReplayFast.packedGroup 6 0x3658aae1e9430300180023448d16083944a0a1918611e87160c084b60f78aae85f44b76f083763fe43df5bf839f059973e19a8aae45598e63ce87d50c0c286001853d083c28611c80064a7800605c8c6e0a1815617587d22a898e5055c172000814205587a636580a5055cab238a949e009866a1374143192a17d029d7a614d9931017c93604a4007001815601780a605081ce0a1978a3cb8c663ab866a18e41cf11c8285055c0a60508286035c47201440a70178d4a453800705580320018d4a2829799001c2860018ea607385561698f863d3400700c81567868286050805e05580a62bd809e0c085a606084721c3876600194e21f3859a5e28ec5029c1822af8c6646180a60458f2e26e985223d9c9e3be815a46180a60108abe2d6907e81e893647882da08380d60e6906a39d41cf00c815678641430178c660a18f6624a8129017c05e04a40eb65b85025d0405f0558c660a19cea282988e2638d4a3cb978a6148f664809fa27448eae3398f3e622802600a805e2e883de5c880ea098803103ad722633814262289f20a182360a8931a79193d602b80ea3ef9c623f684b6073878a0e783990f7cd4a0a18f6662284fa6238c3e19e97120f782360a88bd24c68efa02b96a61bf94a50f7c2863d984fa6228d4a623818215f852a17797420f7902a3ae90123be9f725a9467b13e988a35282864f2850219e99e23be8eb919ec5027dc900e4078c323f1a12e5fb82a2060845e15f83de65b452b7868031055c0962858c66730852a06c814e0558d4a3cb8eae399466f26c81290a1c32e0a142cb7018cc50a1c0320b28285162c64e00c42cb1628d460b2458b04a82ca19b858a2a981ad19bc58a0a18031162c00219286720e986b612085690b2c12a0b28ab216242cb0b28589192cab204a462b6be8dae6c6458b00c862a09e858a00c462b19396790b3c49a0b3857e16b42cf12682ae53b94ce27e89d245d80025f782ce74a9bfa017808e18a96ae576997e6c0992a6268db27b68c4640a901210286d61b99a9a1f19c310b3c4d60b384fd18acd8e5ad99860769ae10dfc37e68b8dba6c0461309e858b098976d15cc7223b0453f11c8171148c27e00c44930b48c6204343d70b49c0e15942b70ad83d5109c53e17d83d753780310efcc8271b43a70e98dc23659a2d0e9da223669af1096d6aa096962d0c3c036052830d0a1c2860e943b75a78d4e7e043a7688827e59e42870a1827a5aa437f3668d8e68943571df85390c3df4a54d428b0c5862901dc6f601d421f3538761072c5661469605034c4ba03441a30bd8329043c2d27fd8565041ca6204a40ff0438129032c96204a403312480ca49d80fe4a4803249c81060f59262454821d041c0ca49d80fe4a48f6a00c927255791b242791a63ff8e5e0728832497833276481a24da9f5e1cea15e0ed928a49a86861098b520c3403304180324a280fe0f5925e2d480ca49d92923db8289072c0ca49d87e60ed876603292761f983b607283371df8195072c0ca49d80fe4a48f6a49c955e4698ffe39787e60ed87ea20c80320f5928a49783322d4a15e1ce84261a1879a1e581ca0c3c33255791a63fb910275a92a63808cb2104865a0bd82ee6e18499072c0fe4a492723da80ca49d80324a28e5e3a8883249a8f9a4cc81ba0c59f564a08fb65d2928503fc0ca49d81ca1fb80fd09dcf86085dc1e04a41cb3e080ca49d91ba0729272085925e0d583ca4a292625b688b64a3869a6b1926a16292c1085cb6a07292723e080ca49d90564a3892649880321ee965622b831670e928a15f962a4a0837e0c341cb032927639681ca4978b6a415928e249867a49880324a241cb39680ca49d8f820d5928a46080ff04a9bda4a340cb3e080ca03f8e564a440ff0328e5a49c94ae4a3895275f40cb032927203f810600c928a3ea8289041d2620f29d09032c0fe46e85220ed8216032929220f83a64978b6a86a92620cd81ca8658bc604a928a29e8a9a2a9a1127ca928274083be35598a64318956469913606e8ffe82481061ce84ba05f868655f421714883b603f827649a82164da925e4a483563ea9289148c0fe09d877e497852249a936a4a483564a29b965328e02858928d148c77e49780fe09d91ba0e992923e8835635f928d0e9c57e0f29262228883e76b81ba0e99629085cb6a09d926a4da929252a821503fd1724278612032929203f884a20f852103fd15e2fa889215c9285032d1ba0e180fe032461309d926a16288ee20d8842148d272254926109dc8e609d8032254928a49c852249a86124a48ff652a92961a1925e4a38e5a70290ea5324613148926a09d895249c838e23788d62398f0e39791320f591a646a925e3ff91420cc873a1a183164a085724a1895e4318d0e06e928e7cd9dae55f8b361b145737d68129148c276254927223588e672a9ba24a181ba0e1929239783a74318d690e1cebe25b975d09dc8de23588e649881962da89264158eb22f1929229e82764349d8109dc196) (ReplayFast.packedGroup 6 0x1c092be6a641db111877e17a81a650381ce00c81d64ec863e18d41a711181ce00c83ce4d794aa07681a651541db11181ce00c83ce4d789524fc94aa5198f7207593b21e09df5042d32e0d0838a0168ec60429f8617682b5075c44607380320f3935e86a940e0d0838a2da87721df93f217a853a1a2812a04c921e0b880065a6865a184969e6df41cf2da9c0204a41a702ea08a04a419b2a6812905ad65e6b4991e1ba9a9100ec4c200e414725a91c268e8329050cd4a23c40f303c827a092980d03cd63a095969502bcb6e04a403b051864a5678c063078c1615a80ae1598d3606681460b1814615a803a338959e15981420a580f2126860a3d58f9204a40f33018c1e00e80ae159814607d81fe0a5856a0508c163eb8d3603c8ce2567816a18281a63078c1615a8c063eb8d365678bf63d682363408d4e38e85124d4935a4d793424d58e0a6d28a7e69a96d66d79992237818505acf562c98b3a0ed8cc502bc56a159816a05081460a5881656780ae00e890a632846a18788a601585b105acc0600e959e1888626229856615a816a015966905ac81615a890a632846e33180ae2d981f216c403b051856a5678c1e301856600e816a803920e205890a0b298c905ac64a051403b15a8c1e00e802a2b2816a05f9c9d069cbd27fc416b2b280f215a8ce2339816a2e083f505ac56a1598c063078c1605a814656786260a582a905acfae3f59551051c56615a8ce205181de730959e03c816a0758c1e3058c061d080ba07681a652e9e7607341df2d69529073c56a159959e03c814605a81d63078c16301874202e81164888ce203386d207341db15a856656780f2051816a0758c1e3058c061d080ba045922233880ce1b4808e02581cf5ca9f4207385e9075d2223058ce203386d23078c061d08d4a56f812a87b8ec62d981de1048d8617a41d32a28a86510416b159814615a80f20cd8169073c56605192223078c1615a8c061d09fb21cb808e037416b4888c1e3058c061d08ce21b285ea48881962da952a84a9e560be414715a856600c8ce234a829a1fd881652c827e0fb40f3567856615a80f25208143793902234a40f33058c062fd8c1e4de959e15a88961108766823861e03c875a1d780063eb865633180ba68d95e6260862903ccc163078c061798fae14e40ef04a82d203ac31670181ad02ccf8e6d4406b0df8001018da460fe40070a1847201880060a180ea01a85e211885ae0d9406b0a1806203a9d2a03c814601a93ba0ab814101ac28601880ea74a80f205184fe0018002771806a76f80b231090a23f2827e03b41430a1806203a9d2a05184fe00c85560504147315816903cc06200182ce0d940eb018800608383660b38286018800608383660ab80ae172818102bc0060a1815602b806245d828502bc0ae01880060a1800213f95f614199ce03a99e603c82ae00c95a2050857e00085de76f81da0bc40f3000850636599d103acd9200040af64c820e02b800236384d502bc006648964e018828602b917664940af01a98ce02b97da0a4852102bc0ae16d814609481d607440a71928031018c0f2029806207380ea5f6823a096c32e00c40eb03a806203c80a600182860cb8032060825a08e8176123845e15f97e64cd981d03ac1ce03c80a6018931a08e803214080066738c5249384b21929e85018c0f201880a600181ce0a183fe0c0857e177826a0a8803205d839214080ea0dd99cd0e4c17664898c20ddd33612399d509ac1ce01882860ff830203c80a67a1826a19a80310c0c28600181820a88157123836503cc0060a181565be80f211885de0d982a206040f3018828605596fa0ff974e0019796073972231483da24080a6493974202c820e0d9979e0a88c82060855615f97a67b69eca335902a40c8d9e40490c24418fc6102892203c8e5276d420f123828505ad88e0148391055c15600c864a7128031018c0a600181ce493828600081720c0820e0d987a631090a23f280620dd816a7bc8f890ddc5d211881825d0823666840630008c424288fca14d826a1188062630420f073820e05c43035e58536648420f0a1812a2ac820d096c032060823a1749815029c0a60739889055c1ba78640a70cb80a60a183fe14a40a70a195fe000853611c964d001c1560a1800614f81560a180a6083c03206085d2786416b094826a5be41570a180a60558182283803205a85d2096827e092981905ac1ce0558a0e029803200184fe09f93b9055c0a606b41430928a45029c0060a180a602582ae353821e0508c5e7df8a022214143000a17e74a93ba36d84d5029c0a6001816a3c282863c18eb205080a231d847a19a8e2a455a17e8668949050c1725cf8156317814105ac0060008d12345944a0a18aae288816a087817105ac66a48a40a700180023458d1231b820e512830205c83de0298e3e009816a0dd839e37c84ce37b8db638a87a50dddbc20dd8e2a747439f001830205c80020a1820e3448d1651283de029839e38f43df)) (q (ReplayFast.packedGroup 6 0x1e84c233d945a2ed8ab200c80b702d9485014dd120288c7615c803671a8b5e0f083ea0018c361eb888a0148e723ab86ba3eb8f05022dd1271a8b5e2f29d1271a803615c8b5e701808903ac672000408b54a92223bb9e29003c00e018c2be00c403701580a20f09d1271a80360188b5e48283ea7da9ac20de847201b880a3bb8f5101bc07a47982b5018d20a38783ea0018d2615685623bd8fae47489667da9ac274882b6016845a0568a5e32b403f39a8b4500ddd120bf8c3640e80a231d9c6a2d783ea0158006018803625a8482116847205199b2492806e3c18d26153a012099803e77ca14e17a80327858e66022838e1f3822a18580ea03d94761b8810b184967903dd676098976903ac0b636980e709e826e58340b709e826e585408b0e6810a0eb85822ec406f0bf903a05187723a98eb2022806e01e408b33e908617f92261668bb200c406374480a231d9c6a1dc8c360f083ea01580060c1848211684720db808a158854a0629e520c39f8a3c28f066ef80621668eaa3ab896687a951610c408b0ad815e056816201e8e6601bcef23d440672af880a0cf978605c40570228056251841e2668bc5015c05611f808a0018066015800619d900a3534067122938d015ccca5808fb1014c2d648240070198056014800611f82d1019c06e0198052001805602d8ef22de847e14640b70cb8006019806e33a84e22f28b662da813501bc052015856611f8005019c00611f8eb201b8056014832e00c856633a806614583166148c663189f2604a832607440673ac8052015856633a816604c806e07280060cb806604a81962619b9d01bc0520158006121856633a8c560c59851014c0060cb8f1e0018052055400704a80ea01580060b4856633a806e6148c5603d81c901bc166015832e22c8031001c32e00c864e001806e01581667c340070858f8602d806e0159e9613d8c6a6149c9e03981ae0e3832e00c864e0019506623812a0ad94862a683ae09887525d18792235857906bc0b601b80567a584f631a9852727832e04a82b62a6815a06582221089591039c0b601b80567a58006541832e243803102dd29e01b805601e80e65b2800602d832e00c858a098a01a5e0944e3558d5a51093a61299f5a0869061039c06e0cb803201594dd01bc2160cb806e1db8b8e04a406f06b805600180e60cb803209e81ae015800603980920cb8032092966201b41af0cb92e5055c32e06b406301883f504ccc662829851014c47e01440f71098499035ca0a48040b32838fcd015c0b2015853e03d805603594cd03dc0b201581da11c93b902cc056035847202c978a01581de0768f860cb81ae7a18ab6060815603d855616989f2538813200188d6167413304881324cb8601055c032092823e12284a200140b301581de5d480b23ad822e06040b301581de076866a06b893e7a14057055832e07781ce2ad80b245d83f201585ce0c4803217481e62dc81b618381760f3935106dc1b600181f25c3824a58541f316782021df8601073c166055c0b205583163d941570fc8056173848e02c8cea17485ca07981de34b8c6648c812a07c8b667fa820e0488bc23bc825102cc472015866a07680b21e9805617485ce0fc80323e2823e092815604a81b7048813243d8601055d5f200140b305480b206b931e6fe809605581672a9812902cc66a015c1e607781da06081660ab9c1a06d80b2015945906dc1667498bf6706818248a9e920248885059c47237e81b605980065eb8cea0ff818207981de1368b367cd81ce4aa93564ce8d5e55d852e56541cf103851208b8115059d22a31f816662e9abe06041b706081da06d82b211d87a506dc182076800611c823a1e982a206d8f8a0ea81ce29d423b11c8531079c1da74a973e33d85d63ac84da060847207987a614c82b200141e717581825cf8eb233d84da07792ce2fc84ce3d98aaa04a41df07781822a881de06081e608e8dfa07682560ff84721e9425748a86a229a8a6e3598b2e136423b48a82920ab867d079c1de06081e60ab823a2709c2679e423b11c81e607781820ab82a600181da4e4823a33781f204a423b0ab829255041e7077818207981da11c9e85077c66a07741e72a78129077c23a077802a00b802607681e609581ae00a802e009826a4858a9a330868e35d426b06b826a11e949e12a817109ac1ae11c84f9079ccb24858129077c12a095823a076826a07f8a9e07981de06c8d7509ac25608e81da06b84722a69e85095c5d61749bd204a42530948ba108eca9208e425305f84e908ec9c208e80d5076c1da04a423b17585d229b420f2c78b2e2f541f361484aa5c641df2589bce6238d1e3198665076ca7a73a40b702d897625f41d72798a760ee81cf23583a210341a71119f0a111836207380320f3935e0d081d64ec863e1df85ea069940e14e882a076946604a87ba5a7921e3e093f25128e5a23b82ee33c868a2a290a642a8caa5759a966a99a0e04c907241b8f3656889825a6833a) (ReplayFast.packedGroup 6 0x63c4ca03e416713180f9056c6aa00b8bc5035c316074406712e8539012c02e821403f353802f00b803e029865a0f0402f00f80360568166029802e196804900bc0662af80d600b8ac600f81ca06d8036083865a112409f129850a4df843d019cc6600f80a6066816607281b60568036196844a767803a126804a3ab806500fc15a06b803e02780de029819a059818e4a7819e10a84a614285ee10f87821b084ee0d685a9067c3d2065d2ea4c093064c481c621186c1063c1a60ea83d205ad2ea4c092124c1409f340803e029816605680de05a818e3ee809d063c03e02983b210a416b00f80a606693060f48509037cf5a2f240b32e180f9027d3020f484a5012cc6604380967309ed205398dd00fc0a6066816607281b600d803e196844a00e849a01283c23198d3e30a8eae2b180670f680967b4814e7f6403f029819a05981ca06b81b600d87721df85ea019809e0db8c36037a1ea099964a092826205a803e39892ce51680b2492818d05ac09e7e8996a54294c22fc9ed2089970e5c18d8e5c2403f00d81b609980a65928262092819a06b815a0658f5200f924a08a816a51687d2063c3265ce416b3cd94aa164816900fc0b200f8f3684f816a15d904606740b351687d2149854216a9829019c1b6056837a17a833e0198bfa31b95a9019c15a2f283de2d08b36029819a06d886606f822a17a8042059815a019a07a0be8fce02c82e206380264528c164b389ce2e887b63d585aa52240670cf804206d8be637f961e09883ea01980b249440670d1805e01943eb3be9fe10f7c3460cf85ea0108c0a1b282fa2b59d460178f523be8eee019435b2088952325835a1608b9283243db08b8565037caca2af80de85a43c300d8ca60ab43bb10a8d5a10f42af0b4856a02582ad0edc77e17a43b30f492e90ebc3c610343a70f392e10e8c0fa1ef843100dc21e29e86aa0bd803606985ea028891206d816606680a674483a654c8f760e8853a20088820eac4a6142921210a43a30e884a614291ce34396210e9c1a60e688020e8c6520e7800234383d24c0439f158855a042439b10f84a653f85090e4c17e438438b60d8dc660c40f36c28dba68d40af51d827a09b9619028c3160bd803606985ea31d83c20fa9d120d284721168e0e028920a3d4a0860a780f206b924a02ea1ea51d832e3cd90ba3cc9701028c2f611c9d1231d80a20d280ae00d83ea30d9d420de880a7f8806d00dc31600d437f22a80f90ddcff603e435f069942216e8ba90d5d0ba02e42bb0ae800d0d4c1f21e9411304482a50ceda121e39a3d0cdd2327858079044d02e1e4878e671409b0698112026432f194864610a43270c986da5ad82625e943275a882625e340e7039968901bdd2e0de833e01b43136139b0662c86f265641270119eaa04940930249ed10c3c3a6000430729f89be2789112435895644ea0ea04a430303e84ba15a41333e1813285841cf1aa81cd080c0fa08081a50bfd4aa03e42f327a8ed9012c04a00b9ed223f42d712e80f90b3c95203e42cb08080f9088cc6a088854d0b1cc6607742bf3dd81a50aec54e1218bb50ace09a03e42af0549ed10aac2de0dc870e52842a71f380f9073c0ca3ed81cd0a8d77a01e429b077805604a40fb1aa80fa0a6429f0298d4d047c2f600e40fb03e83d213c40fb4bd829e0a881a60a994120aa940a2d38e0a13c83ce3de934603e939a1ee859218f93de0d590ad03ed2f60a994120a8829e13c83ce4d1831650083420698f7a0aa940a47a8b6a03e95c25018a3a0478d520dea1b20bb9dd24f742ab13c92f60a9941235382a206991ea0a783ce4d183420c59dce50095c2066939a55194050a9d2f60a88f0e70b42a34bd8b6a0a780064158bc6045941239584f20f386520a993462e48342059819a500940635582a20d293de163878274090c6451939a25581ba0928d021968b4684f960a30e96910a9d2f62da90565048e560458bc60a783ce4d183420ec9c3a06e88220a99406431816650042a701492f50a8c7724bd429f029a0850a6c0a62f1429704a9f7e07342370328a69089c236089418308d818108ac23608a40330ae803104bc12e00c429319880310a1c2ae00c427f0a7803109ac2a600c41ff07f803107dc1f600c425719d803107bc1ee00c41fb07e8031064c19200c42532eb9ce5004c3f20044143001814108fd036688423b0018a6508bc5ca10940b302580b1088c006350421730f8c4d083c0063eb41130018111080c00652d41f30018d49049c00604941e70018d2504ac9b604a41df2698129073c9aa04a41cb263812906dc99204a41af25e812904bc12e04a41230488129068ccbe04a419724c8129062ccc204a415b2628129047c11e04a41572d78129051c96a04a41373d8884d04cd22e03dc00634c9fa9022d1ce28c8ee9014c12a2da96c500dc00600d81a274480a231d84721209c6a2d783c20fa8056022805248280f639c9c1e0d783523be806d03dce1e2988006526861a3eb8f86))) (q (q (ReplayFast.packedGroup 6 0x138866024a16a079818e0208171013c07a1dc840606f804e08185425b082625ec40938218866149835a0bea16a7ff8ba205884b901ec822024406f3758dde0819459012d4ba010402b0108b6a2f2802604885ea02281a6194804a00a83463bb87e618d9a32384946100ac04a04885ea02281a600a802201080061948f0601b807a57187721f9812501ec0820a8406f2da854201e82d21069b423918dea02d847e01b40b70c8833e0b68b462e884fa2958a5a29082b9012c006010802a02d9f267d0877201240b702882ad012c02201086520dc804a59e92b6184814a150404b02281a6010a0860dc8abe00a802604885ea0088b6a00187e6049854201e852e03482b6120a19e23585160e8402b009812217a808a06980f601080061948d0252e8f5a3be8ef21dc9dfa00a80e602d804a7c940e73849dba68c86f264040b70099dfa04885ea03d8a8a010800619494624fb863620f9146514820621683ce03f844a4d6402b194800604885ea02281a6010802652e8efa00d848211f85627c983660e782b623580ae0399322384820630694625148d5602d402702281a65568041008c08a069804255680420ed802204280061968416010802a02281a619480261dc811a0b5856a065811606a86f21bd987a3be987506ad9063be86f9065d8ea61a86fe1b99a322f99a0d046c4221f981c66864027001865a10580420468652023856600982d5042c006196804204686520fa877e21985ea02380271f98109008c0420098022065a0861dc85260668225065c04203d8a8a19493b60f387724d8933a06f82063c640ff4eb8d5a518408b03d8d0e3df8eca001865203f800204885ea137808a3839a3215784e613d848a11783e1048c77e01040ff01088020ed40f703d80fe0108b6a19483ea0bf835a0b383da037853614f882214e81ba44c8e5e4cc91aa46c849e450909e04881a671783b5048cd5a2da80de0be82ce0d083f64d98dd61df834a34081aa0de40ff010865203f853e1df863617a40ff0108b6a41581a6093877214e40f70f38529020db8a150404302080f606980fe0f4804232c8132065408303d81a60f480fe4c48f8212c804232c8006194865a04885ea83487664bc9dfa20f86aa04c93064519d02340895615a82d20ab866e12f8081048c0f606983d203f931219486360b283a503dc3d203f93123e084b201080f61948eca343937e048930505acc6627f84c60b9412332c80ba1aa819a0329b5a72b812a14081dd03fc3d23e0804232c80061aa8276069822a078837e0c28376112816a06680ca04a80fe048828210c41e30f48f8209d81a608a84b219487ee3b9918e46591424278eea354a1b286492f104cc6aa066829903edf4200b81e1010c0f601086520f483ce12c92e20b392f204c81a60af8d0e37791364128bea2ba93120e183de02c80fa4ba849e35481ba56e41330b392f20b283fa4ba931220d8f1903dca8a0f484b1010c3d201086520868f8247284b24c4899e069a1624a78f8603d81323888e2e3408d6e4ba8fba4c14043194821a01083d20f393120c592e222d8329086c8323dc8f0e19483d20f392e23c696364ba91aa4508dda35493da032821a0668a710c5c4b24c4899e1a081a5020c0821504007001836a069429b0328299027c31602741970c5819505ac31605a43ab0c583a90abc3160ab439b0c583990d4c3160d4454b0c585c5150c3167b443370c5833514fc316513429b0c582990a5c3160a540570c5805514ec3164fa44930c58491043c31604341430c5814114dc3164e941eb0c581e914cc316300452f0c592a114ac3164d445230c5a03502fc31602f41f30c581f1146c31659f45170c59d6d144c31672343ff0c583fd141c3162b645030c58cc913fc31644b44fb0c5923113dc31680f44f30c59fed13ac3167c844e70c59fd5138c3167f044df0c59fe1136c31675244d70c59fdd134c3167f444cb0c59e4d131c3167a944c30c58d3d12ec31627341b30c581b112dc31651144b30c5930112ac31651044a70c584a50dac31607c8369080cea23a48201024c35a16a407b0c5856a0248079011c316011802a7b444a30369c4508adeee11441df1aa81dd06fc22a06f85aa101945a1f49829121c14619b40fb55380f90e4c39203e40d303480f9049c12603e447b1e2a0390e1c38603e43d71e283d511bc65e03e40cf03380f90a0c28203e44631e285c1112d75e03e444772a80f9110d04603e404f01380f910cc97203e442713480f9108c78a163441f1e285810ffd46a03e43fb44880f90fdd57e03e43ef1e285390fae1aa03e43df73f80f90f6dcf603e43c349080f90ecc89603e43973b380f90e3dd3a03e436f1e2973d05fc17e03e435b20480f90d1ceb203e43270e580f90c2cebe03e42fb0e380f90b8c78a13942671f780f9092c7b203e420f1e28f99074c8a603e41cb22880f9071c78a0fd41b71dc84ed06bd5d257340f3196806603c8001067cd120c240670b4807a0bd8065) (ReplayFast.packedGroup 6 0x3b7804600c825229f805a29e891204b836613f959e00e8ce61a493aa11a82c100cc00e07c801a06984a620084d6134803230b88de01040630298365010d9027569a5900cc4a613581f215484d200384c2131803a14d86420b09902696846a0859d59006c4a613584d207c802e05a8c6612a84c2131803a14d86423579a89003ce020038cb231681a63dd8b0645890d6277801a14c8482124816e011803234081f213784da13c84fe1548ede1c987121d9877e047804211b81560f78af2244805a129852a0f284b1016cbae81c40470078a8a343825100cc01a003848203b80320a78e4100cc01a00384821248192068856a054849614c8e0232c81a63dd8b0645889de1c987123168e0202986aa00c8e2614682960128b3e051805a05f82e900cc4ce11080420c3401b123800f00c81a600384de39085ea02682560298f762ed80ea35488021298d0e2eb812e0d98156244812a0c180ca142400f00380321c8801a011804e136404700c80a61c88032003876600682562ed856a009c12e1aa849a04a85fa128401b07c80ee09a82860d98d4e13a400f00c801a1c8849209581f237b937600380a60d4401b06980321378e427519fe617a809a095849200d802620080ea01a8fb67d08d820068d79009c032137809a095849231c9d4200d845a79f847e7f981ea7518e420698f761298d0e00083ee019842a011807e6a1999a0d99cda00940472af803202e81ce36085120e340333808046069801e0088f76343803202e80621378e4202680020fb806e124806611f80360ea819a0d9406f0078d0e2a28f76008863219683aa01b8206837406f2af8022114832a0ff83ad018c02210e8436069801e3438a8a3dd8bae38086d61c887661df849213b845218c8e5a2d59b963c494c64588cb632e89de34680573b6804a3a58e9a710880d00cc1a60078d0e2a28f76008804600c80621c8849205085221968055018c1a60078d0e2a28f760088046137809a03c80576d6819a0ea403300c84de4dd4033008850e069801e3438f762eb8e021c88712124814205c80321968c621308ce613188220ea91d610f819a0844047015872639084de023816e38081a6007802201185423dd8a8a34387a2054814e09480021dc91620fb8be62c18266081830a0e6405705b8e02069801e00880461528f762a28d0e09491620158e8275a8e5a10f84ee1d98e420e08abe7d0805e02040572d58b4e11494221df877217a9f422f980a203e404f00f936d012ddfe010ce9e1fb84a6343834d00cc11220e82a500ac02e04a40271658389007c0f6129401700883b9002c0a6002802a30f8da607c855233a85460768cb204b8062007925a01c901e3f180260d980165b4401f07c855233a81da32c801e5ef402b04b800a36981f2154822233a85460768cb20298062653801f0d9801700c8029002c1f2151800a08881da02998f1002c1f2151800a15481da0299775002c1f215181da01c801601096860079bd60029f01010c1f2007813a07c8546005802e01c800a0388042407856e5a0404304f800a32c801607c85520888cea1518fb677a9626126822e26582320b8969202c9459005c1f2154822233a854607683f200584923188ef601580425719a36688977a3678fb668b8336045851e272404308881f2154854600584923b2805633a804201c8c3e076804e04e800a04f804a01b8b9610b901a02a881a11e857e0ef807609f88e6604407760185f665d406f08881f215186d61bc86da01b80766019872021824501dc27e5f483720218f520c7406f01b827e5fd82de5f4406f08f82de61c404f07c801f30f8179005cc3e07c801604f8179005c1f215181da00597fa09f9a21005c1da07c854633a8042012807230f804e60386f601d92d6403901a04e800a0059c9602a801e5f4806e20388d65ff824a7c197f501bc08607c85460fc847a15f83be5f880c617c805a5ff82de1e397f5013c07207c855208885460fc827e0579a6a1bd80764b5900e0028016725804d015cefa124404f030801e61c808601682de6848de60f983d60ce404b694827e600403308881f215183f21269daa32885a212b8f323be874a08e400f36d804a368800e00c9d2a0549b3a02581b100cc00e3688db60138db6368804a29e80325b291da0879b3900cc00e3688db600c847247640330038db60008a7a0db85d65bf98e60c98a7a1a78a7a3ce803211d81d5003c04a3728db629e840269596ca01582d25df800e09c812d015c09605481b1013c18209c85d65f2404b2448a7a32c804a29e8cb22448366035812d012c0ca0774043015802b31984c1009dcf205e40231948006010808a069812217a802600a865a0088b9e0d186360f3936270e8772083402304885ea02281a60128f5a001802a196802603d8a8a0108b6a19480221f9841e18d88ee42a90b20f3906e450936201b83423408b163c182ee3809b9a1dc93f5008c08a069800600a865a009812200880421dc848a11c848e)) (q (ReplayFast.packedGroup 5 0x1c01a00282be069800e001803600b803215a82ae03a8bb607681023b5994a1bd85ea1d9802500cc48a095865a0088031001c01a244800a0af81a6003809a001819e1d9877e13b845239691fe5088abe81e805e1c7870e03b848a041828a0e6830a0dd80be10383520f180a5006c00e00e801a011847e11c81a600e84a6343800a0038ace71e9a825b8836609e80a5011c00e00e801a00281a600e84a634380022eb82be0038aba2b39c7a6cf95ea65889162468b4e01186d61d9877e13b84523969b960cc9102102916e2c690da462901a255804a3b680aa0778b7e203a06602940471298d0e2b39c7a00085ea1bc98b677481b60c640430a4830100ec02200e402b0f29359002c00a0088259006df26508400b069800a07c800e0569f2671e400b006800a3158482123810d002c01a003800a00a97c6010848a09b9a75010c2625b7402b002802207c82be069802a196848a00cc1060ea402b002802210e8436069801e2eb801a07c8d020af80320438c2e00a86d61d9877e13b845232d8e5a2d59b963c49162277805500ac01a002800e00a846602b402b006803215984f207c800e00a80420cb82d618183ee60982425ea40430078a8a69a9cda268402b17a802200a83ee0b5832e10a9a8a65e990216f86da693824a6854033006800e11f80ad002c01a13c81f234082be069800e095853200c84a62eb804200281ea1598bf6337845a0bd84160b0842a188861e07f81ee07d850a10389be01183ee57890cd011c3b2074839213b828e10f404300c81f2095801a138800e6c19a7601085ea0fb804631a847e11684c65b799960619b69011db06159995a0c481661b69ab60aaa006126844e0f0404307c825600682f60438c6600ec12e018403307c8256006800e00c9b062379a7500cc1f209581a600281ea1598cde0bd85ea200802b68c8da66c5401b13581f2003802a006803264d8fa66b9402b134800e011803a00a9a326c1832e37280a66bd403b01181a62eb82be01090e645884d607c8552134816e340800e00e84c23199f260168a7a029819a008942214289be0bc8e8e3a780ce1038a362c394c9016c366132812e1198a8a664995267e982e61f9b3100ac0461aa84d607c855213484f2069800e016842a00a99ea13180ca06682c5016c6aa0088802029812e17a812a1268766051845500ac2c2161875685d8456036802a12140470af80424588cb22c1404313484d607c855205b89de4358d02069800e) (ReplayFast.packedGroup 4 0x18c81e9003c00a0b384ee397800e0b2820211181a60af850a3438bae46b400f0028a8a10a832e04d886a0698f6a3c6878232c8132142400b0078259000ceca00040070f18259000c0021238005000c01a003800200f9f25000c026008801a0018cb200282be069800e14680023428d0e12d8e0a48e8b0645889de333803201085361909a32640880275640030098022006800600282be069800e00087ee00c856a010801202e9d9a6dd9b7238280fd004c00a00681a600087ee15a880217a800600383960c28012238818a1104013069800a00087ee20085ea003839615a8006004818a1334013001818a069800a00087ee0ac830a20085ea0038396006856a06382d20548022010800614c82be11080120d5825e324824a1cb82ee00a86424e59dd24eb402b06b9a8287a8e0a00a930900cc4820014027006800632c800a0af81a600384a63438bae000802617a8e0e2c1916243590ee2778eda2df80325088b4e2b786f2120996100cdf262d6891200d89ee141402700986d600281a61298d0e0008bae006800632c82be003942271e835e2d38b0645890ee2778ade0128eda2038e964239c4e4198b967eb99621c29ab9009c04e006c006002848212380ed))))) (q (q (ReplayFast.packedGroup 3 0x217888e00940130048b9a006402715f832e009401b3ed8235005c00e3a88f0e167850a00584ee00a841e006825900ac00a59581ba534909246a9eb1005c00a1428f0e167800e0d8873239788561aa80de431846206e9f4a096800a2158e5e1aa80de74089563a88f2646a91424698ffe44083320d891ee2f1802e7659f461ce8e0232c86867c9866e3e78411003c00e09640133ed81fa6288bc5003c00a0b384ee3c3800e05b8176004842a0cb801621a801a0098f5e3a29bdd009c00a2a281a63c6801f32c8131006c00a14285ee1b040130be82ca07284460b581a6109809e) (ReplayFast.packedGroup 2 0x3c00e00483ea10380063c3825a082877218b80160668509005c00a07086c1004c006114400f00184522da825a0378f0e001845201e842a0cb800a2a280061148e563c68a820818509001c00e001840d003c00e0058012006842a61584ee00081a63da801e4a9401307e8011006c00a)) (q (ReplayFast.packedGroup 1 0x968022001843e1aa800241581a5001c00a0968a8a00184520038f0e045801214289be4868b121dc84ee76383b5004c0060148451) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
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
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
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
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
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
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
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
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  intro h14 h16 h36 h56 h60 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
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
  have good : Claims4 f s27041 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z905 u20 20),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1532,(zp false [6,23,33] [] 0 0 (by decide)),Z1532,Z1532⟩,bk113.1.1.1.1.2.1⟩,⟨⟨Z174,(zb 42 4 (by decide)),Z174,Z174⟩,⟨Z1101,(zp true [25,26,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,23,57] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z340,(R (R (R (zp true [13,35] [16] 0 0 (by decide)) u14 14) u36 36) u78 78),Z340,Z340⟩,⟨Z1189,(zp false [3,5,30] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1976,(zp false [20,53,54] [] 0 0 (by decide)),Z1976,Z1976⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z495,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨(R Z1328 u28 28),(zp false [5,6,39] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 20 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z967 84),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1580,(zp false [9,17,24] [] 0 0 (by decide)),Z1580,Z1580⟩,bk49.1.2.2.1.2.2⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 55 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1124,(zp true [31,41,61] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1778,(zp false [17,30,57] [] 0 0 (by decide)),Z1778,Z1778⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨Z356,(zp true [25,37] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u56 Z1210 56),(zp false [3,17,20] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2023,(zp false [23,30,51] [] 0 0 (by decide)),Z2023,Z2023⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [33,54,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [14,22,35] [] 0 0 (by decide)) u36 36),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1600,(zp false [9,24,39] [] 0 0 (by decide)),Z1600,Z1600⟩,bk49.2.1.1.2.2.2⟩,⟨⟨(R Z272 u14 14),(zb 61 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1149,(zp false [9,23] [40] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z1869,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z1869,Z1869⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z372,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z372,Z372⟩,⟨(R Z1251 u120 120),(zp false [3,23,33] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2053,(zp false [23,53,57] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u60 (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) 60)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 (R u84 Z1456 84) 92),(zp false [5,23,54] [] 0 0 (by decide)),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,bk45.2.1.1.2.2.2,(R u60 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 60)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1072,(zp true [21,28,41] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1620,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z1620,Z1620⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84)⟩,⟨⟨Z309,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z309,Z309⟩,⟨Z1167,(zp false [20,63] [40] 1 0 (by decide)),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(zp false [20,24,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨(R Z403 u80 80),(zp true [7,22,28] [] 0 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1301,(zp false [3,30,51] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,(zp false [5,51,53] [] 0 0 (by decide)),Z1507,Z1507⟩,(R u112 (R (R (zl 47 1 [46,45,43,39,63] (by decide)) u110 110) u111 111) 112),(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 17 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u84 Z920 84),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1541,(zp false [6,23,63] [] 0 0 (by decide)),Z1541,Z1541⟩,bk113.1.1.2.1.1⟩,⟨⟨Z178,(m.conC 4 (by decide)),Z178,Z178⟩,⟨Z1105,(zp true [25,37,38] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1731,(zp false [17,24,39] [] 0 0 (by decide)),Z1731,Z1731⟩,(R u56 (zu 53 0 [55,61,21] (by decide)) 56)⟩,⟨⟨Z344,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z344,Z344⟩,⟨Z1193,(zp false [3,5,53] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1985,(zp false [23,24,39] [] 0 0 (by decide)),Z1985,Z1985⟩,(R u60 (zu 57 0 [59,41,25] (by decide)) 60)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1337 92),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 23 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u84 Z972 84),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1584,(zp false [9,17,57] [] 0 0 (by decide)),Z1584,Z1584⟩,bk49.1.2.1.1.2.2⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 57 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1131,(zp false [3,20] [40] 1 0 (by decide)),Z1131,Z1131⟩,⟨Z1782,(zp false [17,39,57] [] 0 0 (by decide)),Z1782,Z1782⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z360,(zp true [31,62] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R u56 Z1221 56),(zp false [3,17,33] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2032,(zp false [23,33,39] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u60 bk43.2.2.2.2.1.1 60)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1390 92),(zp false [5,20,30] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.2.1.1,(zp false [39,53,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 29 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u84 Z1034 84),(zp true [14,28,31] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1608,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z1608,Z1608⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z285,(zb 61 4 (by decide)),Z285,Z285⟩,⟨Z1153,(zp false [17,53] [40] 1 0 (by decide)),Z1153,Z1153⟩,⟨Z1876,(zp false [18,39,57] [] 0 0 (by decide)),Z1876,Z1876⟩,(R u56 (zu 55 0 [54,53,63] (by decide)) 56)⟩,⟨⟨Z382,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z382,Z382⟩,⟨Z1261,(zp false [3,23,54] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨(R u112 Z2077 112),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1468,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z1468,Z1468⟩,bk109.1.2.1.2.2.1,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1083,(zp true [22,25,41] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1627,(zp false [17,20,30] [] 0 0 (by decide)),Z1627,Z1627⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z323,(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),Z323,Z323⟩,⟨Z1177,(zp false [23,57] [40] 1 0 (by decide)),Z1177,Z1177⟩,⟨Z1943,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z1943,Z1943⟩,(R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,28,31] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1306,(zp false [3,39,54] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2174,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z2174,Z2174⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1514 u94 94),(zp false [6,9,23] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u112 (R (R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80) u111 111) 112),(zb 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z934,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z934,Z934⟩,⟨Z1572,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z1572,Z1572⟩,bk113.1.2.1.1.2.2⟩,⟨⟨(R u84 Z183 84),(zb 48 2 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1109,(R (zp true [26,35,62] [] 0 0 (by decide)) u36 36),Z1109,Z1109⟩,⟨(R Z1755 u36 36),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z1755 u36 36),(R Z1755 u36 36)⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z348,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z348,Z348⟩,⟨Z1197,(zp false [3,6,17] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R Z1993 u110 110),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [11,28,31] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1348 92),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [30,51,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1022 84),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1588,(zp false [9,20,23] [] 0 0 (by decide)),Z1588,Z1588⟩,bk113.1.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.1.1,(zb 59 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1140,(zp false [5,17] [40] 1 0 (by decide)),Z1140,Z1140⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1230,(zp false [3,18,39] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2041,(zp false [23,39,53] [] 0 0 (by decide)),Z2041,Z2041⟩,bk107.2.2.2.1.1⟩,⟨⟨Z565,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z565,Z565⟩,⟨Z1412,(zp false [5,20,54] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.1.1,(zp false [51,53,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1044,(R (zp true [14,35,62] [] 0 0 (by decide)) u36 36),Z1044,Z1044⟩,⟨Z1612,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z1612,Z1612⟩,bk113.2.1.1.1.2.2⟩,⟨⟨(R Z294 u78 78),(zb 62 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1157,(zp false [20,24] [40] 1 0 (by decide)),Z1157,Z1157⟩,⟨Z1880,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z1880,Z1880⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨Z389,(zp true [7,14,62] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1283,(zp false [3,24,54] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R u112 Z2084 112),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1475,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z1475,Z1475⟩,(R (R (R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109) u110 110) u111 111),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 38 0 (by decide)),Z141,Z141⟩,⟨Z1093,(zp true [22,28,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1640,(zp false [17,20,54] [] 0 0 (by decide)),Z1640,Z1640⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z329,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z329,Z329⟩,⟨Z1181,(R (zp false [29,57] [40] 0 0 (by decide)) u94 94),Z1181,Z1181⟩,⟨Z1964,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z1964,Z1964⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1314,(zp false [3,53,57] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2196,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z2196,Z2196⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1518,(zp false [6,18,23] [] 0 0 (by decide)),Z1518,Z1518⟩,bk49.1.1.2.1.2.2,(zb 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z958 u20 20),(R (R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1576,(zp false [6,51,53] [] 0 0 (by decide)),Z1576,Z1576⟩,bk49.1.2.1.2.2.2⟩,⟨⟨(R u84 Z187 84),(m.conC 3 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1113,(zp true [28,31,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1771,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z1771,Z1771⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z352,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z352,Z352⟩,⟨Z1201,(zp false [3,6,30] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2017,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,35,62] [] 0 0 (by decide)) u36 36),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1360,(zp false [5,17,51] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(zp false [33,39,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1026 84) 92),(zp true [14,22,25] [] 0 0 (by decide)),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1592,(zp false [9,23,39] [] 0 0 (by decide)),Z1592,Z1592⟩,bk113.1.2.2.2.2.2⟩,⟨⟨Z257,(zb 59 5 (by decide)),Z257,Z257⟩,⟨(R Z1145 u94 94),(zp false [5,53] [40] 1 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨bk107.1.1.2.2.2.1,(zp false [18,20,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u84 Z1238 84),(zp false [3,20,53] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2047 u111 111),(zp false [23,51,54] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u84 Z1447 84) 92),(zp false [5,23,30] [] 0 0 (by decide)),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨bk45.1.2.2.2.1,(zp false [53,54,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 31 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1067,(zp true [21,22,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1616,(zp false [9,51,57] [] 0 0 (by decide)),Z1616,Z1616⟩,(m.sepC 51 (by decide))⟩,⟨⟨(R Z298 u78 78),(zb 62 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1163,(zp false [20,51] [40] 1 0 (by decide)),Z1163,Z1163⟩,⟨Z1887,(zp false [20,23,53] [] 0 0 (by decide)),Z1887,Z1887⟩,(R u56 (zu 55 0 [53,51,63] (by decide)) 56)⟩,⟨⟨Z398,(zp true [7,21,38] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1292,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1292,Z1292⟩,⟨(R u112 Z2093 112),(zp false [24,30,63] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1503,(zp false [5,30,51] [] 0 0 (by decide)),Z1503,Z1503⟩,(R u45 bk43.2.2.1.1.2.2 45),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(zb 41 0 (by decide)),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1097,(R (zp true [25,26,35] [] 0 0 (by decide)) u36 36),Z1097,Z1097⟩,⟨(R u92 Z1656 92),(zp false [17,23,39] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z333,(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),Z333,Z333⟩,⟨Z1185,(zp false [3,5,17] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1969,(zp false [20,30,63] [] 0 0 (by decide)),Z1969,Z1969⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z475,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z475,Z475⟩,⟨Z1324,(zp false [5,6,23] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R Z2203 u110 110),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1524,(zp false [6,20,53] [] 0 0 (by decide)),Z1524,Z1524⟩,bk113.1.1.1.2.1,(zb 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 14 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z906 u20 20),(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1534,(zp false [6,23,39] [] 0 0 (by decide)),Z1534,Z1534⟩,bk113.1.1.2.1.2.2⟩,⟨⟨(R u84 Z175 84),(zb 44 0 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1102,(R (zp true [25,31,35] [] 0 0 (by decide)) u36 36),Z1102,Z1102⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,23,63] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56)⟩,⟨⟨Z341,(R (R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u36 36) u78 78),Z341,Z341⟩,⟨Z1190,(zp false [3,5,33] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1979,(zp false [20,53,63] [] 0 0 (by decide)),Z1979,Z1979⟩,(R u60 (zu 57 0 [56,59,41] (by decide)) 60)⟩,⟨⟨Z500,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z500,Z500⟩,⟨(R Z1330 u28 28),(zp false [5,6,51] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z968 84),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1581,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z1581,Z1581⟩,bk49.1.2.2.1.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 9 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1125,(zp true [31,61,62] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1779,(zp false [17,33,54] [] 0 0 (by decide)),Z1779,Z1779⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z357,(R (zp true [31,35] [16] 1 0 (by decide)) u36 36),Z357,Z357⟩,⟨(R u56 Z1211 56),(zp false [3,17,23] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2025,(zp false [23,30,53] [] 0 0 (by decide)),Z2025,Z2025⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1387 92),(zp false [5,20,23] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [39,51,53] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1031 84),(zp true [14,26,28] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1601,(zp false [9,24,57] [] 0 0 (by decide)),Z1601,Z1601⟩,bk49.2.1.1.1.2.1⟩,⟨⟨(R Z273 u14 14),(m.conC 7 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1150,(zp false [17,20] [40] 1 0 (by decide)),Z1150,Z1150⟩,⟨Z1870,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z1870,Z1870⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1254,(zp false [3,23,39] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2059 56),(zp false [23,53,63] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u60 (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) 60)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R u92 Z1462 92) u124 124),(zp false [5,23,57] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1076,(zp true [21,31,37] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1621,(zp false [17,20,23] [] 0 0 (by decide)),Z1621,Z1621⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124)⟩,⟨⟨Z310,(zp true [7,21] [32] 0 0 (by decide)),Z310,Z310⟩,⟨Z1172,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1172,Z1172⟩,⟨bk109.1.1.2.1.2,(zp false [20,24,63] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u56 (zu 55 0 [51,63,23] (by decide)) 56)⟩,⟨⟨(R Z404 u80 80),(zp true [7,25,28] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1302,(zp false [3,33,39] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1509,(zp false [5,51,57] [] 0 0 (by decide)),Z1509,Z1509⟩,(R u112 (R (R (R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80) u110 110) u111 111) 112),(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u84 Z921 84),(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1543 u14 14),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z1543 u14 14),(R Z1543 u14 14)⟩,bk113.1.2.1.1.1⟩,⟨⟨(R u84 Z179 84),(m.conC 10 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1106,(zp true [26,28,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1748,(zp false [17,24,57] [] 0 0 (by decide)),Z1748,Z1748⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56)⟩,⟨⟨Z345,(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),Z345,Z345⟩,⟨Z1194,(zp false [3,5,54] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1988,(zp false [23,24,57] [] 0 0 (by decide)),Z1988,Z1988⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [11,14,31] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(zp false [5,17,20] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z988,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨Z1585,(zp false [9,17,63] [] 0 0 (by decide)),Z1585,Z1585⟩,bk113.1.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 57 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1133,(zp false [3,39] [40] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1784,(zp false [17,51,53] [] 0 0 (by decide)),Z1784,Z1784⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨(R u16 Z361 16),(R (zp true [35,61] [32] 0 1 (by decide)) u36 36),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1222 u20 20),(zp false [3,17,39] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2034,(zp false [23,33,53] [] 0 0 (by decide)),Z2034,Z2034⟩,(R u60 bk43.2.2.2.2.1.2 60)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1391 92),(zp false [5,20,39] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [39,53,57] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 30 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 (R u84 Z1035 84) 92),(zp true [14,28,62] [] 0 0 (by decide)),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1609,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z1609,Z1609⟩,bk113.2.1.2.1.1⟩,⟨⟨Z286,(zb 61 5 (by decide)),Z286,Z286⟩,⟨Z1154,(zp false [17,54] [40] 1 0 (by decide)),Z1154,Z1154⟩,⟨Z1877,(zp false [18,51,57] [] 0 0 (by decide)),Z1877,Z1877⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨Z383,(zp true [7,14,21] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1267,(zp false [3,23,57] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2079,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z2079,Z2079⟩,bk45.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1471,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z1471,Z1471⟩,bk109.1.2.1.2.1,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1089,(zp true [22,25,61] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u16 Z1628 16),(zp false [17,20,39] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,bk49.2.2.1.2.1⟩,⟨⟨Z325,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z325,Z325⟩,⟨Z1178,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1178,Z1178⟩,⟨Z1955,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z1955,Z1955⟩,(R u56 (zl 55 0 [54,53,63,39,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,28,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1307,(zp false [3,39,57] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2175,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R u16 (R Z799 u14 14) 16) u48 48)⟩,⟨(R Z1515 u94 94),(zp false [6,17,20] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,bk49.1.1.1.1.2.2,(zb 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z936,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z936,Z936⟩,⟨Z1573,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z1573,Z1573⟩,bk113.1.2.1.1.2.1⟩,⟨⟨(R u84 Z184 84),(zb 48 3 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1110,(zp true [26,41,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1756,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z1756,Z1756⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨Z349,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),Z349,Z349⟩,⟨Z1198,(zp false [3,6,23] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R Z1995 u110 110),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [11,31,62] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1349 92),(zp false [5,17,30] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.1.1.1,(zp false [30,51,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1589,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z1589,Z1589⟩,bk113.1.2.2.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1142 u94 94),(zp false [5,20] [40] 1 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,53,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z365,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78),Z365,Z365⟩,⟨(R u84 Z1232 84),(zp false [3,20,23] [] 0 0 (by decide)),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2043 u111 111),(zp false [23,39,54] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 (R u84 Z1441 84) 92),(zp false [5,20,63] [] 0 0 (by decide)),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [51,53,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 31 0 (by decide)),Z87,Z87⟩,⟨Z1063,(zp true [21,22,25] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1613,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z1613,Z1613⟩,bk113.2.1.1.2.2.2⟩,⟨⟨(R Z295 u78 78),(zb 62 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1159,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1159,Z1159⟩,⟨Z1884,(zp false [20,23,30] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨Z391,(zp true [7,21,25] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1284,(zp false [3,24,57] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨(R u112 Z2086 112),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z750,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨Z1477,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z1477,Z1477⟩,bk45.2.1.2.2.1,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 38 1 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1094,(R (zp true [22,31,35] [] 0 0 (by decide)) u36 36),Z1094,Z1094⟩,⟨(R u16 Z1641 16),(zp false [17,20,63] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z330,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨Z1182,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1182,Z1182⟩,⟨Z1966,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z1966,Z1966⟩,bk49.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1315,(zp false [5,6,9] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2197,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z2197,Z2197⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1520,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z1520,Z1520⟩,bk49.1.1.2.2.2.2,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z959 u20 20),(R (R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1577,(zp false [6,53,63] [] 0 0 (by decide)),Z1577,Z1577⟩,bk49.1.2.2.1.1⟩,⟨⟨Z189,(zb 55 0 (by decide)),Z189,Z189⟩,⟨Z1114,(R (zp true [28,35,62] [] 0 0 (by decide)) u36 36),Z1114,Z1114⟩,⟨Z1772,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z1772,Z1772⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z353,(zp true [21,37] [16] 1 0 (by decide)),Z353,Z353⟩,⟨Z1203,(zp false [3,6,39] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2018,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1371,(zp false [5,17,53] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.1.1,(zp false [33,51,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1027 84),(zp true [14,22,26] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1593,(zp false [9,23,57] [] 0 0 (by decide)),Z1593,Z1593⟩,bk113.1.2.1.2.1⟩,⟨⟨Z263,(m.conC 0 (by decide)),Z263,Z263⟩,⟨(R Z1146 u94 94),(zp false [5,54] [40] 1 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1833,(zp false [18,23,39] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z369,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78),Z369,Z369⟩,⟨(R u84 Z1239 84),(zp false [3,23,24] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2048 u111 111),(zp false [23,51,57] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 (R u84 Z1450 84) 92),(zp false [5,23,39] [] 0 0 (by decide)),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨bk45.2.1.1.1.1,(zp false [53,57,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u60 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 60)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 31 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1068,(zp true [21,25,31] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1617,(zp false [9,53,57] [] 0 0 (by decide)),Z1617,Z1617⟩,(R u60 (R u56 (zu 51 0 [50,55,59] (by decide)) 56) 60)⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [7,13] [16] 0 0 (by decide)) u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1164,(zp false [20,53] [40] 1 0 (by decide)),Z1164,Z1164⟩,⟨Z1888,(zp false [20,23,54] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨(R Z400 u80 80),(zp true [7,21,62] [] 0 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1293,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1293,Z1293⟩,⟨(R Z2098 u120 120),(zp false [24,51,57] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1504,(zp false [5,30,53] [] 0 0 (by decide)),Z1504,Z1504⟩,(R u45 bk43.2.2.1.2.1.1 45),(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(zb 41 1 (by decide)),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1098,(zp true [25,26,37] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u92 Z1658 92),(zp false [17,23,51] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z334,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),Z334,Z334⟩,⟨Z1186,(zp false [3,5,20] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1972,(zp false [20,39,53] [] 0 0 (by decide)),Z1972,Z1972⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1325,(zp false [5,6,24] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R Z2204 u110 110),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1526,(zp false [6,23,24] [] 0 0 (by decide)),Z1526,Z1526⟩,bk113.1.1.1.2.2.1,(zb 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 15 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z907 u20 20),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1537,(zp false [6,23,53] [] 0 0 (by decide)),Z1537,Z1537⟩,bk113.1.1.2.2.1⟩,⟨⟨Z176,(zb 44 1 (by decide)),Z176,Z176⟩,⟨Z1103,(zp true [25,31,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R u56 (zu 53 0 [55,49,61] (by decide)) 56)⟩,⟨⟨Z342,(R (R (R (zp true [13,35] [32] 0 0 (by decide)) u14 14) u36 36) u78 78),Z342,Z342⟩,⟨Z1191,(zp false [3,5,39] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1981,(zp false [20,54,57] [] 0 0 (by decide)),Z1981,Z1981⟩,(R u60 (zu 57 0 [59,61,41] (by decide)) 60)⟩,⟨⟨Z501,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z501,Z501⟩,⟨(R u92 Z1335 92),(zp false [5,6,53] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 22 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z969 84),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1582,(zp false [9,17,39] [] 0 0 (by decide)),Z1582,Z1582⟩,bk49.1.2.2.2.2.2⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 55 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1127,(R (zp true [35,37,38] [] 0 0 (by decide)) u36 36),Z1127,Z1127⟩,⟨Z1780,(zp false [17,39,53] [] 0 0 (by decide)),Z1780,Z1780⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R u16 Z358 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1216 56),(zp false [3,17,24] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2026,(zp false [23,30,54] [] 0 0 (by decide)),Z2026,Z2026⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1388 92),(zp false [5,20,24] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,(zp false [39,51,54] [] 0 0 (by decide)),Z2242,Z2242⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1032 84) 92),(zp true [14,26,31] [] 0 0 (by decide)),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1602,(zp false [9,24,63] [] 0 0 (by decide)),Z1602,Z1602⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Z276,(zb 61 2 (by decide)),Z276,Z276⟩,⟨Z1151,(zp false [17,23] [40] 1 0 (by decide)),Z1151,Z1151⟩,⟨Z1874,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z1874,Z1874⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z376,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z376,Z376⟩,⟨Z1255,(zp false [3,23,51] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u56 Z2065 56),(zp false [23,54,57] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u60 (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) 60)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1466,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z1466,Z1466⟩,bk109.1.2.1.2.2.2,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1077,(zp true [22,25,28] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1623,(zp false [17,20,24] [] 0 0 (by decide)),Z1623,Z1623⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z320,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z320,Z320⟩,⟨Z1175,(zp false [23,33] [40] 1 0 (by decide)),Z1175,Z1175⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨(R Z405 u80 80),(zp true [7,25,38] [] 0 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1304,(zp false [3,39,51] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1510,(zp false [5,53,54] [] 0 0 (by decide)),Z1510,Z1510⟩,(R u112 (R (R (R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80) u110 110) u111 111) 112),(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 17 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u84 Z922 84),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1544 u14 14),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z1544 u14 14),(R Z1544 u14 14)⟩,bk113.1.1.2.2.2.2⟩,⟨⟨(R u84 Z181 84),(zb 48 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1107,(zp true [26,28,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1749,(zp false [17,24,63] [] 0 0 (by decide)),Z1749,Z1749⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z346,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z346,Z346⟩,⟨Z1195,(zp false [3,5,57] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R Z1990 u110 110),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [11,25,38] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,(zp false [5,17,23] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 23 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1586,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z1586,Z1586⟩,bk113.1.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1134,(zp false [3,39] [40] 1 0 (by decide)),Z1134,Z1134⟩,⟨bk43.1.1.2.2.2.2,(zp false [17,51,57] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56)⟩,⟨⟨(R u16 Z362 16),(zp true [61,62] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u84 Z1228 84),(zp false [3,17,53] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2035,(zp false [23,33,57] [] 0 0 (by decide)),Z2035,Z2035⟩,(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1392 92),(zp false [5,20,51] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [39,53,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 30 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1038 84),(R (zp true [14,31,35] [] 0 0 (by decide)) u36 36),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1610,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z1610,Z1610⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z289,(zb 62 0 (by decide)),Z289,Z289⟩,⟨Z1155,(zp false [18,20] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨Z1878,(zp false [18,53,63] [] 0 0 (by decide)),Z1878,Z1878⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨Z385,(zp true [7,14,28] [] 0 0 (by decide)),Z385,Z385⟩,⟨Z1279,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1279,Z1279⟩,⟨(R u112 Z2080 112),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1472,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z1472,Z1472⟩,bk109.1.2.1.1.2,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1090,(zp true [22,26,28] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R u16 Z1633 16),(zp false [17,20,51] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,bk49.2.1.2.2.1⟩,⟨⟨Z326,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),Z326,Z326⟩,⟨Z1179,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1179,Z1179⟩,⟨Z1956,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z1956,Z1956⟩,(R u56 (zl 55 0 [54,51,63,39,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,31,61] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1312,(zp false [3,39,63] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2176,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1516 u94 94),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,bk49.1.1.1.2.1,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z953,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z953,Z953⟩,⟨Z1574,(zp false [6,30,54] [] 0 0 (by decide)),Z1574,Z1574⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨Z185,(zb 48 5 (by decide)),Z185,Z185⟩,⟨Z1111,(zp true [28,31,38] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1768,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z1768,Z1768⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z350,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z350,Z350⟩,⟨Z1199,(zp false [3,6,24] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1996,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z512,(R (zp true [11,35,37] [] 0 0 (by decide)) u36 36),Z512,Z512⟩,⟨Z1353,(zp false [5,17,33] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.2.2.1.1,(zp false [30,53,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 24 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(zp true [14,21,22] [] 0 0 (by decide)),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1590,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z1590,Z1590⟩,bk113.1.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 8 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1143 u94 94),(zp false [5,23] [40] 1 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,57,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z366,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z366,Z366⟩,⟨(R u84 Z1233 84),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2044 u111 111),(zp false [23,39,57] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u84 Z1444 84) 92),(zp false [5,23,24] [] 0 0 (by decide)),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [51,54,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(R u60 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 60)⟩⟩,⟨⟨⟨Z88,(zb 31 1 (by decide)),Z88,Z88⟩,⟨Z1064,(zp true [21,22,28] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1614,(zp false [9,33,39] [] 0 0 (by decide)),Z1614,Z1614⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z296,(zb 62 3 (by decide)),Z296,Z296⟩,⟨Z1160,(zp false [20,33] [40] 1 0 (by decide)),Z1160,Z1160⟩,⟨Z1885,(zp false [20,23,39] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u56 (zu 55 0 [54,63,23] (by decide)) 56)⟩,⟨⟨Z392,(zp true [7,21,26] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1286,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1286,Z1286⟩,⟨Z2088,(zp false [24,30,53] [] 0 0 (by decide)),Z2088,Z2088⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z761,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z761,Z761⟩,⟨Z1489,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z1489,Z1489⟩,bk45.2.1.2.2.2.1,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u36 36),(zb 38 3 (by decide)),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1095,(zp true [22,31,37] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u16 Z1645 16),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u16 Z1645 16),(R u16 Z1645 16)⟩,bk113.2.2.1.1.1⟩,⟨⟨Z331,(R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78),Z331,Z331⟩,⟨Z1183,(zp false [53,57] [46] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1967,(zp false [20,30,53] [] 0 0 (by decide)),Z1967,Z1967⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z455,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨Z1316,(zp false [5,6,17] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2201,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1521,(zp false [6,20,23] [] 0 0 (by decide)),Z1521,Z1521⟩,bk49.1.1.2.2.2.1,(zb 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z960 u20 20),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1578,(zp false [9,17,20] [] 0 0 (by decide)),Z1578,Z1578⟩,bk49.1.2.1.2.2.1⟩,⟨⟨Z194,(zb 55 1 (by decide)),Z194,Z194⟩,⟨Z1115,(R (zp true [31,35,38] [] 0 0 (by decide)) u36 36),Z1115,Z1115⟩,⟨Z1774,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z1774,Z1774⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z354,(zp true [22,25] [32] 0 0 (by decide)),Z354,Z354⟩,⟨(R u56 Z1205 56),(zp false [3,6,57] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2020,(zp false [23,30,33] [] 0 0 (by decide)),Z2020,Z2020⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1383 u28 28),(zp false [5,17,54] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [33,53,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1028 84),(zp true [14,22,28] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1594,(zp false [9,23,63] [] 0 0 (by decide)),Z1594,Z1594⟩,(m.sepC 50 (by decide))⟩,⟨⟨(R Z268 u14 14),(m.conC 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1147 u94 94),(zp false [6,20] [40] 1 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1864,(zp false [18,23,57] [] 0 0 (by decide)),Z1864,Z1864⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1241,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1241,Z1241⟩,⟨Z2049,(zp false [23,51,63] [] 0 0 (by decide)),Z2049,Z2049⟩,(R u60 (zu 59 0 [57,63,51] (by decide)) 60)⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1451 92),(zp false [5,23,51] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [54,57,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u60 (zu 63 0 [61,59,31] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 11 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1070,(zp true [21,25,37] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1618,(zp false [9,54,63] [] 0 0 (by decide)),Z1618,Z1618⟩,(R u60 (R u56 (zu 51 0 [49,55,59] (by decide)) 56) 60)⟩,⟨⟨Z300,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),Z300,Z300⟩,⟨Z1165,(zp false [20,54] [40] 1 0 (by decide)),Z1165,Z1165⟩,⟨Z1889,(zp false [20,23,57] [] 0 0 (by decide)),Z1889,Z1889⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨(R Z401 u80 80),(zp true [7,22,25] [] 0 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1296,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1296,Z1296⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,53,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1505,(zp false [5,39,53] [] 0 0 (by decide)),Z1505,Z1505⟩,(R u45 bk43.2.2.1.1.2.1 45),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(zb 41 2 (by decide)),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1099,(zp true [25,26,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u92 Z1669 92),(zp false [17,23,53] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z335,(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨Z1187,(zp false [3,5,23] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1973,(zp false [20,39,57] [] 0 0 (by decide)),Z1973,Z1973⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1326,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1326,Z1326⟩,⟨Z2205,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨Z1528,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z1528,Z1528⟩,bk113.1.1.1.2.2.2,(zb 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z908,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78),Z908,Z908⟩,⟨(R Z1540 u14 14),(zp false [6,23,57] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,bk113.1.1.2.1.2.1⟩,⟨⟨(R u84 Z177 84),(zb 44 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1104,(zp true [25,31,61] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,24,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R u56 (zu 53 0 [55,61,37] (by decide)) 56)⟩,⟨⟨Z343,(R (R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u36 36) u78 78),Z343,Z343⟩,⟨Z1192,(zp false [3,5,51] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1982,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z1982,Z1982⟩,(R u60 (zu 57 0 [59,61,25] (by decide)) 60)⟩,⟨⟨Z505,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨(R u92 Z1336 92),(zp false [5,6,54] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 22 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z970 84),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1583,(zp false [9,17,51] [] 0 0 (by decide)),Z1583,Z1583⟩,bk49.1.2.2.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 57 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1128,(R (zp true [35,37,62] [] 0 0 (by decide)) u36 36),Z1128,Z1128⟩,⟨Z1781,(zp false [17,39,54] [] 0 0 (by decide)),Z1781,Z1781⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120)⟩,⟨⟨Z359,(zp true [31,61] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R u56 Z1217 56),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2029,(zp false [23,30,57] [] 0 0 (by decide)),Z2029,Z2029⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1389 92),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [39,51,57] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 29 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u92 (R u84 Z1033 84) 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1606,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z1606,Z1606⟩,bk113.2.1.2.2.1⟩,⟨⟨Z277,(zb 61 3 (by decide)),Z277,Z277⟩,⟨Z1152,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1152,Z1152⟩,⟨Z1875,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z1875,Z1875⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨Z380,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z380,Z380⟩,⟨Z1258,(zp false [3,23,53] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2076,(zp false [23,54,63] [] 0 0 (by decide)),Z2076,Z2076⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1467,(zp false [5,24,54] [] 0 0 (by decide)),Z1467,Z1467⟩,bk109.1.2.2.1.1,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1082,(zp true [22,25,37] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1625,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z1625,Z1625⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z321,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z321,Z321⟩,⟨Z1176,(zp false [23,53] [40] 1 0 (by decide)),Z1176,Z1176⟩,⟨Z1939,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z1939,Z1939⟩,(R u56 (zu 55 0 [63,39,23] (by decide)) 56)⟩,⟨⟨Z406,(zp true [7,26,28] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1305,(zp false [3,39,53] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2155,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1513 u94 94),(zp false [5,53,63] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u112 (R (R (R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80) u110 110) u111 111) 112),(zb 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z923 84),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1545 u14 14),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z1545 u14 14),(R Z1545 u14 14)⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Z182,(zb 48 1 (by decide)),Z182,Z182⟩,⟨Z1108,(zp true [26,31,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1754 u36 36),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z1754 u36 36),(R Z1754 u36 36)⟩,(zl 53 0 [52,49,61,37,21] (by decide))⟩,⟨⟨Z347,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),Z347,Z347⟩,⟨Z1196,(zp false [3,6,9] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R Z1991 u110 110),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z509,(zp true [11,26,31] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R u92 Z1347 92),(zp false [5,17,24] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 24 0 (by decide)),Z35,Z35⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1587,(zp false [9,18,39] [] 0 0 (by decide)),Z1587,Z1587⟩,bk113.1.2.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 59 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1137,(zp false [3,39] [46] 0 0 (by decide)),Z1137,Z1137⟩,⟨bk43.1.1.2.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨Z363,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),Z363,Z363⟩,⟨Z1229,(zp false [3,17,57] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2038,(zp false [23,39,51] [] 0 0 (by decide)),Z2038,Z2038⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1393 92),(zp false [5,20,53] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [39,54,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u60 (zu 63 0 [62,61,59] (by decide)) 60)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 30 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1042,(zp true [14,31,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1611,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z1611,Z1611⟩,bk113.2.1.1.2.1⟩,⟨⟨Z292,(m.conC 6 (by decide)),Z292,Z292⟩,⟨Z1156,(zp false [20,23] [40] 1 0 (by decide)),Z1156,Z1156⟩,⟨Z1879,(zp false [18,54,57] [] 0 0 (by decide)),Z1879,Z1879⟩,(R u56 (zu 55 0 [54,51,63] (by decide)) 56)⟩,⟨⟨Z386,(zp true [7,14,31] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1281,(zp false [3,24,39] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2082,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,bk45.2.2.2.1.1⟩,⟨⟨Z724,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨Z1474,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z1474,Z1474⟩,bk109.2.1.2.1.1,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 37 4 (by decide)),Z139,Z139⟩,⟨Z1091,(zp true [22,26,31] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u16 Z1639 16),(zp false [17,20,53] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,bk113.2.2.1.2.1⟩,⟨⟨Z328,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z328,Z328⟩,⟨Z1180,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1180,Z1180⟩,⟨Z1962,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z1962,Z1962⟩,(R u56 (zl 55 0 [53,51,63,39,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,31,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1313,(zp false [3,51,57] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2178,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1517 u94 94),(zp false [6,17,53] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,bk49.1.1.2.1.2.1,(zb 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z957 u20 20),(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1575,(zp false [6,39,57] [] 0 0 (by decide)),Z1575,Z1575⟩,(m.sepC 49 (by decide))⟩,⟨⟨(R u84 Z186 84),(zb 53 2 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1112,(zp true [28,31,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1770,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z1770,Z1770⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z351,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),Z351,Z351⟩,⟨Z1200,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1200,Z1200⟩,⟨Z2006,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,35,38] [] 0 0 (by decide)) u36 36),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1358 u94 94),(zp false [5,17,39] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,54,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 25 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u84 Z1025 84),(zp true [14,21,62] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1591,(zp false [9,23,30] [] 0 0 (by decide)),Z1591,Z1591⟩,bk113.2.1.1.1.1⟩,⟨⟨Z247,(zb 59 4 (by decide)),Z247,Z247⟩,⟨Z1144,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1144,Z1144⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1235,(zp false [3,20,39] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R Z2046 u111 111),(zp false [23,51,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1445 92),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [51,54,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u60 (zu 63 0 [62,59,31] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1065,(zp true [21,22,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1615,(zp false [9,39,51] [] 0 0 (by decide)),Z1615,Z1615⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨(R Z297 u78 78),(zb 62 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1161,(zp false [20,39] [40] 1 0 (by decide)),Z1161,Z1161⟩,⟨Z1886,(zp false [20,23,51] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨Z395,(zp true [7,21,37] [] 0 0 (by decide)),Z395,Z395⟩,⟨Z1287,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1287,Z1287⟩,⟨(R u112 Z2090 112),(zp false [24,30,57] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,bk109.2.2.2.1.1⟩,⟨⟨Z764,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z764,Z764⟩,⟨Z1490,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),Z1490,Z1490⟩,bk45.2.1.2.1.2.1,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(zb 38 4 (by decide)),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1096,(R (zp true [22,35,62] [] 0 0 (by decide)) u36 36),Z1096,Z1096⟩,⟨(R Z1647 u28 28),(zp false [17,23,30] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,bk113.2.2.2.1.1⟩,⟨⟨Z332,(R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78),Z332,Z332⟩,⟨Z1184,(zp false [3,5,6] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1968,(zp false [20,30,57] [] 0 0 (by decide)),Z1968,Z1968⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z459,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z459,Z459⟩,⟨Z1317,(zp false [5,6,20] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R Z2202 u110 110),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1523,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z1523,Z1523⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z962,(R (R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u36 36) u78 78),Z962,Z962⟩,⟨Z1579,(zp false [9,17,23] [] 0 0 (by decide)),Z1579,Z1579⟩,bk49.1.2.1.2.1⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 55 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1122,(R (zp true [31,35,62] [] 0 0 (by decide)) u36 36),Z1122,Z1122⟩,⟨Z1775,(zp false [17,30,53] [] 0 0 (by decide)),Z1775,Z1775⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120)⟩,⟨⟨(R u16 Z355 16),(zp true [22,25] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1209,(zp false [3,9,39] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2021,(zp false [23,30,39] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1384 u28 28),(zp false [5,17,63] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [33,53,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u92 (R u84 Z1029 84) 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1596,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z1596,Z1596⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z270,(zb 61 0 (by decide)),Z270,Z270⟩,⟨Z1148,(zp false [9,20] [40] 1 0 (by decide)),Z1148,Z1148⟩,⟨Z1866,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z1866,Z1866⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1244 84),(zp false [3,23,30] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 Z2052 56),(zp false [23,53,54] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u60 (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) 60)⟩,⟨⟨Z618,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨(R u92 (R u84 Z1453 84) 92),(zp false [5,23,53] [] 0 0 (by decide)),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,bk45.1.2.1.2.2.1,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 33 0 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1071,(zp true [21,25,61] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1619,(zp false [9,57,63] [] 0 0 (by decide)),Z1619,Z1619⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84)⟩,⟨⟨Z308,(R (R (zp true [7,13] [32] 0 0 (by decide)) u14 14) u78 78),Z308,Z308⟩,⟨Z1166,(zp false [20,57] [40] 1 0 (by decide)),Z1166,Z1166⟩,⟨bk45.1.1.2.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u56 (zu 55 0 [53,63,23] (by decide)) 56)⟩,⟨⟨Z402,(zp true [7,22,26] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1299,(zp false [3,30,39] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [24,57,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1506,(zp false [5,39,54] [] 0 0 (by decide)),Z1506,Z1506⟩,(R u112 (zu 47 1 [43,39,63] (by decide)) 112),(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 41 4 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1100,(zp true [25,26,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [17,23,54] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z336,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),Z336,Z336⟩,⟨Z1188,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1188,Z1188⟩,⟨Z1975,(zp false [20,51,53] [] 0 0 (by decide)),Z1975,Z1975⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z489,(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),Z489,Z489⟩,⟨Z1327,(zp false [5,6,30] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R Z2206 u110 110),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110)⟩,⟨⟨(R Z904 u20 20),(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u36 36) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1530,(zp false [6,23,30] [] 0 0 (by decide)),Z1530,Z1530⟩,bk113.1.1.1.1.2.2,(zb 11 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
