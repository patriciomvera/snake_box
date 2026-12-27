import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s39914 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 765702107344224292) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 1117009266760155220) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 7379562419573154644020) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 129757338239036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 109962438189188) (lf 3440987) (lf 6494019616045590200356) (lf 109962438189188)) (node (lf 4228177935) (lf 954862082686615568) (lf 4228177935) (lf 4228177935)) (node (lf 62127843385361) (lf 8855392028460266979400) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 7010555456314998652936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704425491) (lf 131948911812624) (lf 936842186350624810) (lf 5704425491)) (node (lf 134702591025317) (lf 8855247890182446678046) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 116010825908236) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320629) (lf 8781397853597086302220) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 417827) (lf 864790088797028387) (lf 1062963868517138492) (lf 417827)) (node (lf 35738356260913) (lf 9150485872852442087464) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 1004399484933111844) (lf 1990885) (lf 1990885)) (node (lf 68727732084797) (lf 792711603769704462) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 872488965) (lf 3326257) (lf 11141382182) (lf 872488965)) (node (lf 33538124898341) (lf 1144037461594194016) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663115) (lf 8855364995867386429492) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 1099005866588143720) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140957189) (lf 3342697) (lf 9002812838871671652388) (lf 1140957189)) (node (lf 7583834161) (lf 1117002666804314128) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 9127297032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86871553228934) (lf 774706001822973982) (lf 1044931877553012784) (lf 86871553228934)) (node (lf 136902151184565) (lf 9298059819944828796958) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 950349690858405902) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 96766418878476) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229469349) (lf 1135006070465789987) (lf 134155988795496) (lf 125906229469349)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 122607895887910) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902398014) (lf 8781505941087655018510) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 936845490254381104) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 900806791724777488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906611341) (lf 9372062981116543303732) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930667) (lf 6272532570977943535624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113259295359110) (lf 3375481) (lf 114360215797796) (lf 113259295359110)) (node (lf 132504104607913) (lf 1117024657037197328) (lf 132504104607913) (lf 132504104607913)) (node (lf 680007) (lf 9372081013107238862932) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4093861909) (lf 1134993975837745182) (lf 9003056039848619868208) (lf 4093861909)) (node (lf 137451705614506) (lf 9298239963929923944478) (lf 137451705614506) (lf 137451705614506)) (node (lf 8389369941) (lf 950363984912433172) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 107761535320076) (lf 2039929) (lf 2039929))) (node (node (lf 126455045701766) (lf 1008911876090257472) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295801989) (lf 7822284272944942678060) (lf 14295801989) (lf 14295801989)) (node (lf 9003074085041038983332) (lf 116010826203184) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 828752501322055700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 134151156957244) (lf 13356032135)) (node (lf 3288686631) (lf 1116985074618007568) (lf 3288686631) (lf 3288686631)) (node (lf 131405532717199) (lf 8855392024062220468288) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 6493992579054663139336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750796) (lf 3441023) (lf 855785095410728998) (lf 10035389090457605750796)) (node (lf 64325524299827) (lf 9371702681051725103134) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023575) (lf 122607895642120) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 1044923083876270092) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 105014166282383) (lf 1135014319756378152) (lf 1507388) (lf 105014166282383)) (node (lf 532543) (lf 7822230227550390878248) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 14966587452) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 855771899660582926) (lf 2056315) (lf 2056315))) (node (node (lf 128104447402149) (lf 1080973874818842696) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 9371873825534146887724) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 14161477692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 97866467393556) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 90170691387428) (lf 1335429)) (node (lf 8560118005452542083208) (lf 1144030864524427348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 8855301945472603127860) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 1728572) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3440993) (lf 7674611236765148987428) (lf 9597722763)) (node (lf 11142112670088564097038) (lf 1135006070465789968) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 16174948559) (lf 9150593976835685220424) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 8707655911099364409352) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704687637) (lf 136352529055760) (lf 114360618450986) (lf 5704687637)) (node (lf 1098979476296319140) (lf 7379562407478526738462) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761931) (lf 1004407179904008204) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 7010528436916257636364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 927848737702264884) (lf 1071986461069115452) (lf 1466531)) (node (lf 1441187619047702576) (lf 9298086847040151207976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 1004407181514620964) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 8560081961807954444302) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 93469226270762) (lf 2483134469)) (node (lf 59927477723179) (lf 1135039055815114819) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906513099) (lf 8855392017465150701620) (lf 15906513099) (lf 15906513099)) (node (lf 7449960523) (lf 1099008065611399276) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988677) (lf 3342701) (lf 1044936279626416164) (lf 11610988677)) (node (lf 62125695672361) (lf 1080977167783411728) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135043605) (lf 9298276019115222040654) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 114358336749576) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 153937533632520) (lf 900827138461597726) (lf 11811651632) (lf 153937533632520)) (node (lf 136352328261812) (lf 9150512888952648220702) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826971) (lf 1004399483456716814) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 12349177868) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113757855906) (lf 900825483422728227) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 9372080988917983051816) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1071979318001647654) (lf 7852564517) (lf 7852564517)) (node (lf 140204578824383) (lf 8781713106670514438158) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1105927) (lf 3178821) (lf 97867272781874) (lf 1105927)) (node (lf 95119232770189) (lf 1080950779503951888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298791052) (lf 8265042170506912530496) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091627) (lf 720657313366704136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3473785) (lf 9003074047650059616292) (lf 9346855575561)) (node (lf 131954281685164) (lf 1144050653250650128) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777875) (lf 9298276029010826690656) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 6493920523659648335884) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1279072875734843412) (lf 1144021518340046878) (lf 129754184122416) (lf 1279072875734843412)) (node (lf 1126004372394033306) (lf 9372080983420424912926) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843421) (lf 14966489108) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164312) (lf 130851279847436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 9298023798844391161900) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 1004407182319927344) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 90169885884436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1140924421) (lf 3490127) (lf 1044939577892864062) (lf 1140924421)) (node (lf 4228259879) (lf 864785690750451728) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092566125297806) (lf 8855446067257749012544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 107212987154448) (lf 11140562982) (lf 1812111379)) (node (lf 33538661720085) (lf 7600833264370896437278) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385289) (lf 1098994316682887176) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 10738565132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843072142) (lf 900814494413422636) (lf 13960151120) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 9297969753449839362088) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 116011631378500) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833451) (lf 6493992582353198022670) (lf 8523833451) (lf 8523833451))) (node (node (lf 101716168335497) (lf 1144024264971190307) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 9298113870836938735660) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 129757338861676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 855765297222090772) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 1062939682751217700) (lf 1335431)) (node (lf 11611234443) (lf 1080987068958376032) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 7822320306140008218676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 14161526846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3539297) (lf 7010555471708161441828) (lf 10403045515)) (node (lf 3288703017) (lf 954868679756480528) (lf 3288703017) (lf 3288703017)) (node (lf 15101206729) (lf 9372026963314640552008) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788341966) (lf 1044936277747367944) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 98966046916740) (lf 139648916504592) (lf 101166881407024) (lf 98966046916740)) (node (lf 4228276263) (lf 8855301933377975222302) (lf 4228276263) (lf 4228276263)) (node (lf 1007699) (lf 1071972719187050508) (lf 1007699) (lf 1007699)) (node (lf 136905641205941) (lf 792710504258076684) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414894044227608610) (lf 954870335466537012) (lf 16375513148) (lf 88255274414894044227608610)) (node (lf 106115691389089) (lf 9150539916047970631720) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925315) (lf 1062965521542905892) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 96766553096206) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3473719) (lf 1044928582776586282) (lf 4630814725)) (node (lf 59926672416805) (lf 1144050655733727352) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832771269) (lf 8855446060660679245876) (lf 14832771269) (lf 14832771269)) (node (lf 15906726059) (lf 15839518828) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080514063) (lf 3457393) (lf 855774093315112996) (lf 2080514063)) (node (lf 35737416572945) (lf 1080980466318344208) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 9150593983432754987092) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 130851011411976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 1008893184392323102) (lf 7674728336952530599984) (lf 253979)) (node (lf 12819259563) (lf 9150539910550412492830) (lf 12819259563) (lf 12819259563)) (node (lf 2056395) (lf 1044957718626762766) (lf 2056395) (lf 2056395)) (node (lf 8523800679) (lf 1044912086343712780) (lf 8523800679) (lf 8523800679))) (node (node (lf 1368103) (lf 927847081589628992) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 122606955495466) (lf 15638241477) (lf 15638241477)) (node (lf 1148553160883421374) (lf 765699907515662356) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 104465953980478) (lf 9597689991)) (node (lf 130304007577765) (lf 774711497837576208) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 9371846814931498893376) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726061) (lf 81372987424776) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898505) (lf 3219847) (lf 828759099599880230) (lf 44531361898505)) (node (lf 11289920812058490978322) (lf 7084306415907579953182) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777815) (lf 9372063014101892137072) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 738678309214519308) (lf 7852679219) (lf 7852679219))) (node (node (lf 1288081172555055118) (lf 900827139132686376) (lf 1098979476094484530) (lf 1288081172555055118)) (node (lf 4362575917) (lf 7600833269868454576168) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 122606687879206) (lf 2072797) (lf 2072797)) (node (lf 136905641238713) (lf 7010429358823966933006) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26940786647049) (lf 1135012670153392192) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 8855337969871575646252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1044951123838697520) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 7010555462912068419604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 13959954512) (lf 79791760605864921497911300)) (node (lf 7449600049) (lf 1008900880973791248) (lf 7449600049) (lf 7449600049)) (node (lf 53331750412361) (lf 9150666030031676768320) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 7010510420318724866056) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 105564055535632) (lf 792726996932493354) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 9150359766565317345310) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120967257) (lf 1004380791624548364) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 828752500785184780) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15033704606) (lf 954870334929666092) (lf 936853181466918972) (lf 15033704606)) (node (lf 8523341855) (lf 8265006128515753967656) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764496) (lf 129757338665068) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2072827) (lf 828753600431046670) (lf 2072827) (lf 2072827))) (node (node (lf 97318121808009) (lf 1008919579315667022) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 9298167914032467279916) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 1728696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 7674701299961603538964) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3211569) (lf 101166211137574) (lf 1597579)) (node (lf 26941055131685) (lf 1117015865977405536) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181295691) (lf 9298059832039456702516) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063144) (lf 13959323728) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3309923) (lf 9002803831672416895012) (lf 13624500363)) (node (lf 4362477609) (lf 1135012667535654928) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670280) (lf 8855392031758801862734) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 882780298319200264) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 756691603313459230) (lf 12349472816) (lf 954862087049461892)) (node (lf 170432221560870) (lf 7822320294045380313118) (lf 170432221560870) (lf 170432221560870)) (node (lf 1007643) (lf 14161117196) (lf 1007643) (lf 1007643)) (node (lf 139104664330421) (lf 8560081960708442816524) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413531813) (lf 1080962874132037667) (lf 130855037943876) (lf 99517413531813)) (node (lf 106115624272048) (lf 9150593959243499175976) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315726437) (lf 14966620196) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 936826793187835918) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 11409817642) (lf 13221568645)) (node (lf 33538124849165) (lf 756691601501437968) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771213) (lf 9150666023434607001652) (lf 14832771213) (lf 14832771213)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3195253) (lf 1098968476816998436) (lf 113810124955787)) (node (lf 91882494649641645356941328) (lf 1080987063388209168) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9002984002601856041108) (lf 9298239993616737894484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 6124958620587021942796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579275) (lf 1080950779503992862) (lf 8707800048277673082928) (lf 10671579275)) (node (lf 16845889707) (lf 9150593953745941037086) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 14966439950) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 7674701295563557027852) (lf 16712130791) (lf 16712130791))) (node (node (lf 92370185240710) (lf 954868679756505152) (lf 92370185240710) (lf 92370185240710)) (node (lf 13490495621) (lf 9297969755648862617644) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 1071979318270083114) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 1062937482922655764) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 107762877497404) (lf 10134610055)) (node (lf 1062946280693907620) (lf 927833887449874448) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929432590) (lf 9150512907644345892928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 855771899257929736) (lf 16980517101) (lf 16980517101))) (node (node (lf 44533509398541) (lf 3506557) (lf 8560081975002093977638) (lf 44533509398541)) (node (lf 1089970077883973778) (lf 8264898036627138740254) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827015) (lf 1004380791356112904) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 101165808320524) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 1080956280485314600) (lf 114361557975100) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 9150359772062875484200) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 12349341779) (lf 778271) (lf 778271)) (node (lf 1121531563521802424) (lf 765699907113009166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10920940892388331929608) (lf 927851487487967304) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15503843527) (lf 7822347323339725979692) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1071979318672736304) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 828760197903564820) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109960357789828) (lf 3424599) (lf 16375873652) (lf 109960357789828)) (node (lf 7449436199) (lf 1144008871808172048) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412305) (lf 9372062987713613070400) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 8560054936911655288840) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 116559171977232) (lf 801734196187250730) (lf 12013756563)) (node (lf 99517816152213) (lf 7379508364282998194206) (lf 99517816152213) (lf 99517816152213)) (node (lf 991321) (lf 950350790235832332) (lf 991321) (lf 991321)) (node (lf 112434528969722038816768052) (lf 8707601870102859120652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15033958561) (lf 1080971124496269356) (lf 1044942872669356092) (lf 15033958561)) (node (lf 140200686117023) (lf 7600959370658021179432) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 1826976) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056435) (lf 765690006005432334) (lf 2056435) (lf 2056435))) (node (node (lf 128104447385737) (lf 1008922875703066708) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754491495030974873608) (lf 9372026947921477763116) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136905372803303) (lf 116012436029500) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408159) (lf 127553281785876) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3195173) (lf 792723705108496420) (lf 1106053)) (node (lf 6789194545579406164104) (lf 1117009263874179139) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 7600923348458071916596) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 130856044576828) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 3318163) (lf 6567806592340562624548) (lf 1006739467)) (node (lf 7449600039) (lf 1008905279020367888) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192721) (lf 9150539933640156676168) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735759) (lf 7231916385199915925512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 172037) (lf 131952334995472) (lf 1062942977796046890) (lf 172037)) (node (lf 134702591025301) (lf 9150395795362336374814) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950553) (lf 101164465774604) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576213) (lf 6494019602851450667020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 864790095440904244) (lf 13959299132) (lf 1351843)) (node (lf 1441187619047702576) (lf 9298059825442386935848) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 122607895871524) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 7010555459613533536270) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 792727003643379754) (lf 1409359877)) (node (lf 24741897609229) (lf 1144037463741677664) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 9150512901047276126260) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 15570985064) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 3178861) (lf 97867541135396) (lf 3020038157)) (node (lf 7583703057) (lf 1135017065582231568) (lf 7583703057) (lf 7583703057)) (node (lf 1990867) (lf 9298167932724164952142) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 7674701293364533772296) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18790645768) (lf 878296495940796446) (lf 1062946276330930224) (lf 18790645768)) (node (lf 136901614280873) (lf 9371846796239801221150) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810587) (lf 1004392886386851854) (lf 1810587) (lf 1810587)) (node (lf 9150688575524852891828) (lf 801717703512834060) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517413499013) (lf 1135006070465912884) (lf 130857722298476) (lf 99517413499013)) (node (lf 581699) (lf 9372026945722454507560) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 116009617293350) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544365527102) (lf 104463134605326) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 1062946279820984368) (lf 13221666949)) (node (lf 97318390292645) (lf 927828389891653648) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298791108) (lf 9372080995515052818484) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 68727060930605) (lf 6493893499862860808200) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113260302033034) (lf 3408249) (lf 8707908128071660404772) (lf 113260302033034)) (node (lf 105564995944616) (lf 1135039055815114768) (lf 105564995944616) (lf 105564995944616)) (node (lf 974931) (lf 9150666047623862812768) (lf 974931) (lf 974931)) (node (lf 132506789224625) (lf 8707502790911056789516) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4093812749) (lf 1134996726899245086) (lf 127555160834096) (lf 4093812749)) (node (lf 137451705614490) (lf 9372026940224896368670) (lf 137451705614490) (lf 137451705614490)) (node (lf 761941) (lf 1062965520469164052) (lf 761941) (lf 761941)) (node (lf 13872496543863466164312) (lf 114358605185036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 8265006130714777223212) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 122607895969840) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 738671706776043540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 1310780) (lf 7305658333200028598407)) (node (lf 4228259883) (lf 1134999473395925008) (lf 4228259883) (lf 4228259883)) (node (lf 131405532684431) (lf 9150539929242110165056) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 828752500516749320) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750792) (lf 3473791) (lf 1044936279760633894) (lf 10035389090457605750792)) (node (lf 29140480991253) (lf 6641602572536254922782) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 855758701561626632) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159669) (lf 1062937482385784844) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8191075032088930599054) (lf 1144006675268616232) (lf 12752191550) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 8264952085320225423400) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 104464342736958) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 936836692953399310) (lf 8523849851) (lf 8523849851))) (node (node (lf 101716705222823) (lf 1117002671837872200) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 116011228921918) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 101165002358804) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 855774099891798052) (lf 1597573)) (node (lf 8560118009301034123400) (lf 1144030866671910996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 9150449850652492824628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 778300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3473761) (lf 8707628904894762926116) (lf 10403029131)) (node (lf 11142328850567661961254) (lf 1144013269854748688) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 123709085573321) (lf 9298167929425630068808) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788374758) (lf 8781442887394336833544) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704687637) (lf 138546786885648) (lf 127554758180906) (lf 5704687637)) (node (lf 1098979476296319124) (lf 7600923336363444011038) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1007709) (lf 950373879980359692) (lf 1007709) (lf 1007709)) (node (lf 139104933028053) (lf 8707628891700623392780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 954862082686615587) (lf 1099008059235991612) (lf 1351717)) (node (lf 175926223028272) (lf 9371873823335123632168) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 950373881590972452) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 8707655914397899292686) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 855777398426681386) (lf 4630618117)) (node (lf 59926403964941) (lf 1135039060579942512) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027415693) (lf 9150539922645040398388) (lf 14027415693) (lf 14027415693)) (node (lf 16040960235) (lf 1099008066416705644) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 3285391) (lf 1062950678135930916) (lf 94567463469188)) (node (lf 35737416605713) (lf 1117005965339246608) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 9372062995410194464846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 8707908112678497615880) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18791202824) (lf 927831144039825438) (lf 8560145030894435418160) (lf 18791202824)) (node (lf 136351858458792) (lf 9298086841542593069086) (lf 136351858458792) (lf 136351858458792)) (node (lf 1728715) (lf 122607895691278) (lf 1728715) (lf 1728715)) (node (lf 8523817079) (lf 855760899175579660) (lf 8523817079) (lf 8523817079))) (node (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7084360466799689891884) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 14966636582) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443678942) (lf 129751902421006) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1098976176351641650) (lf 1006706695)) (node (lf 130303739125925) (lf 1116979577059786768) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970471896088716) (lf 8855337980866691924032) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177963) (lf 6493920521460625080328) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175854093) (lf 3506553) (lf 129753378816036) (lf 26939175854093)) (node (lf 131954281685160) (lf 1144052852273938448) (lf 131954281685160) (lf 131954281685160)) (node (lf 1827033) (lf 9372063005305799114848) (lf 1827033) (lf 1827033)) (node (lf 1085498367919390896) (lf 666609714691473420) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1279072875734843404) (lf 774711505823563816) (lf 130853695766576) (lf 1279072875734843404)) (node (lf 35738221977645) (lf 6641602578033813061672) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980386013) (lf 116009483894820) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988264484952) (lf 134149814779916) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 26940786663433) (lf 1116998271643877440) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912811079) (lf 9371810775139363586092) (lf 6912811079) (lf 6912811079)) (node (lf 7449927751) (lf 950367285326413872) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 7010510426915794632724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2751602697) (lf 3539279) (lf 1071961175657136190) (lf 2751602697)) (node (lf 3288653839) (lf 900814488306286608) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092566125265038) (lf 9150593972437638709312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 6272640657369000624136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422724115) (lf 107213658325008) (lf 104464745218086) (lf 3422724115)) (node (lf 64325524299813) (lf 7822194193255813709854) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901717) (lf 9127485448) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867061) (lf 6272631652368769122316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 15570763880) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 9371756729744811786280) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 116012436684880) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114833147) (lf 738668408241160206) (lf 17114833147) (lf 17114833147))) (node (node (lf 128105521160359) (lf 1144024264971190339) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 130856850489454) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375389) (lf 1062930883168141332) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1098968479770247204) (lf 1597575)) (node (lf 15772000427) (lf 1117015860944044067) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 8265042163909842763828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 14966833214) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 3162467) (lf 7674638258362913259556) (lf 11476787339)) (node (lf 4362477613) (lf 1008911876090232848) (lf 4362477613) (lf 4362477613)) (node (lf 16174948553) (lf 9298276015816687157320) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696983758) (lf 1062950676256882696) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 116558232961156) (lf 139651063988240) (lf 936849889374634032) (lf 116558232961156)) (node (lf 170428463464486) (lf 9150449838557864919070) (lf 170428463464486) (lf 170428463464486)) (node (lf 679963) (lf 1071979316256817164) (lf 679963) (lf 679963)) (node (lf 136905641074869) (lf 7010555458514021908492) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274378863047984037892) (lf 1008905283517022260) (lf 114361960628286) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 9298113868637915480104) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 1062972118612672548) (lf 1925283) (lf 1925283)) (node (lf 139105000128748) (lf 855785093800116238) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1062942981286101034) (lf 9463472261)) (node (lf 33538393350157) (lf 1144050657881211000) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513093) (lf 9150593965840568942644) (lf 15906513093) (lf 15906513093)) (node (lf 16846282987) (lf 15973736558) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 3482023) (lf 936838887815741476) (lf 43432789811215)) (node (lf 62126769446953) (lf 1117009263874179088) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 9298167936022699835476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 134149546344456) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 221203) (lf 1008895937332641822) (lf 8707746005082144538672) (lf 221203)) (node (lf 12819259547) (lf 9298113863140357341214) (lf 12819259547) (lf 12819259547)) (node (lf 1663131) (lf 1062965520066510862) (lf 1663131) (lf 1663131)) (node (lf 1040503) (lf 1062926485121630220) (lf 1040503) (lf 1040503))) (node (node (lf 335911) (lf 927848738507571264) (lf 335911) (lf 335911)) (node (lf 11953940565910645915652) (lf 8264952087519248678956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 1004407181917274154) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 101165808386068) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 129754721419372) (lf 10134560903)) (node (lf 130304007577741) (lf 810740295393411088) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 7822347334334842257472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 765699906710355976) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398543) (lf 3391869) (lf 792724797909237798) (lf 44533509398543)) (node (lf 12148170899) (lf 7379454321087469649950) (lf 12148170899) (lf 12148170899)) (node (lf 1728711) (lf 9372081028500401651824) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 747685508469276684) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081174635470874) (lf 954855485616971816) (lf 1098976173398392882) (lf 1288081174635470874)) (node (lf 68723839311917) (lf 7822194198753371848744) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 122606956314666) (lf 794719) (lf 794719)) (node (lf 136904835801273) (lf 7674512145478718750734) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727649128485) (lf 1135012667535679552) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 9150485875051465343020) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 1044957720908464176) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 7674638249566820237332) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261111943) (lf 3490133) (lf 15570567272) (lf 110512261111943)) (node (lf 7449485327) (lf 1080958476085461008) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434569) (lf 9298239982621621616704) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 8560036922513145774088) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403094675) (lf 107215269134352) (lf 7674638261661448142890) (lf 10403094675)) (node (lf 101716973740197) (lf 9297933719155262193694) (lf 101716973740197) (lf 101716973740197)) (node (lf 794713) (lf 116009215295500) (lf 794713) (lf 794713)) (node (lf 68727329300533) (lf 738667308729532428) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 123158188531870) (lf 1008900885470511148) (lf 1062953972912341052) (lf 123158188531870)) (node (lf 8523341855) (lf 8855301938875533361192) (lf 8523341855) (lf 8523341855)) (node (lf 8302034753247350751392) (lf 130856850292846) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114816755) (lf 747675607495917582) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104984289445) (lf 1117005970372755534) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745161) (lf 9371954890327439704108) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 1827000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 104463537258516) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 91270203015206) (lf 1335443)) (node (lf 33538393350187) (lf 1135030259721961507) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214667) (lf 9371846808334429126708) (lf 5302214667) (lf 5302214667)) (node (lf 8855486620552901755048) (lf 1062977069569114216) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3342691) (lf 96768029491236) (lf 1155085)) (node (lf 3288670225) (lf 1144019866924613648) (lf 3288670225) (lf 3288670225)) (node (lf 696403) (lf 9150539936938691559502) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 936823494652952584) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116560313360516) (lf 878294296917508126) (lf 855780690384879664) (lf 116560313360516)) (node (lf 170432221659174) (lf 8265042151815214858270) (lf 170432221659174) (lf 170432221659174)) (node (lf 104576584825608356753915930) (lf 14966423564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134705544077493) (lf 8707655913298387664908) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95119098552453) (lf 1080962874132160564) (lf 130855843250256) (lf 95119098552453)) (node (lf 106115624272032) (lf 9298167911833444024360) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852597349) (lf 1004396186532397094) (lf 7852597349) (lf 7852597349)) (node (lf 139104597410012) (lf 1062927584633257998) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 101166882226224) (lf 10000375941)) (node (lf 59927477723173) (lf 774706000279355408) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906513037) (lf 9298239976024551850036) (lf 15906513037) (lf 15906513037)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 3277173) (lf 11006345252) (lf 113810124955783)) (node (lf 106114751766697) (lf 1117015860944044048) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 9372026969911710318676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 6493893502061884063756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 1080950779504255006) (lf 8781587024572645507120) (lf 1302683)) (node (lf 12013887643) (lf 9298167906335885885470) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 116009215361044) (lf 6510321749) (lf 6510321749)) (node (lf 17114783987) (lf 8707718963693170966540) (lf 17114783987) (lf 17114783987))) (node (node (lf 126455112851618) (lf 954870336271843392) (lf 126455112851618) (lf 126455112851618)) (node (lf 125908377215173) (lf 9371756731943835041836) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 14161362986) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 1071944682177413140) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 114359947362364) (lf 11208351879)) (node (lf 1062946280693907596) (lf 954855485616750608) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644899552838074382) (lf 9298086860234290741312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 936836692550746120) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 3359103) (lf 8707655927592038826022) (lf 44533509398537)) (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 116009215262728) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 87970325954572) (lf 16846315699) (lf 16846315699))) (node (node (lf 88521357615247) (lf 1080971124227833896) (lf 127555697705020) (lf 88521357615247)) (node (lf 8389107757) (lf 9297933724652820332584) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 14161477792) (lf 1843423) (lf 1843423)) (node (lf 9187586568371679461560) (lf 792721504877281294) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 8265069181109560524844) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 11811840048) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 801722101559345172) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900812293645844612) (lf 3490135) (lf 6494001601647080685604) (lf 900812293645844612)) (node (lf 4228210703) (lf 864790088797028368) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434513) (lf 9372081002112122585152) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 93467615510536) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 116561319460880) (lf 101166478753834) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 7600869293167915466782) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272277) (lf 1004393985764278284) (lf 15101272277) (lf 15101272277)) (node (lf 112434676543674628493180980) (lf 90169349013516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 303139) (lf 1135001672419213347) (lf 1062957271447273532) (lf 303139)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056427) (lf 7010528438015769264142) (lf 2056427) (lf 2056427))) (node (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527523827993837576) (lf 9298276000423524368428) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404873) (lf 122609505796156) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440927) (lf 129752305074196) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1138821) (lf 3227941) (lf 801730904363253796) (lf 1138821)) (node (lf 8560118009301034123428) (lf 1117009268907638868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 130856849883196) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3375457) (lf 828755800930730020) (lf 2885787659)) (node (lf 7449403407) (lf 1080962874132037648) (lf 7449403407) (lf 7449403407)) (node (lf 14027448521) (lf 9298113886230101524552) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485263) (lf 7674638242969750470664) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 434197) (lf 131954482479120) (lf 11408998442) (lf 434197)) (node (lf 134702322458773) (lf 9297969747952281223198) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885001) (lf 122607895674892) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576181) (lf 6567806579146423091212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 864790088998453300) (lf 1062977062656868412) (lf 1368227)) (node (lf 1441187619047702576) (lf 9371846801737359360040) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 116009483075620) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 7231916388498450808846) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 801734202898137130) (lf 2483101701)) (node (lf 59926403964965) (lf 1117024662070427760) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 9298086853637220974644) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 15571083368) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652990688889487364) (lf 3195245) (lf 101166076100644) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 1144024264971190288) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 9298239990318203011150) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8781505937789120135176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 153937533632520) (lf 864780749256523806) (lf 1071953475719888944) (lf 153937533632520)) (node (lf 136902151184553) (lf 7822347315643144585246) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827019) (lf 1004393985898496014) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 101164465487884) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 1135014320561684532) (lf 134156257230956) (lf 125906229502117)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1004407181648838694) (lf 7315693605) (lf 7315693605)) (node (lf 14093884494345342271550) (lf 8781587005880947834894) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 1071953479075741744) (lf 13221798021)) (node (lf 97318390292621) (lf 954849988058529808) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280788394124) (lf 7600959383852160712768) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13429734148749317144620) (lf 639585917903945736) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 113260302033030) (lf 3424633) (lf 127554355527716) (lf 113260302033030)) (node (lf 1080969475564863656) (lf 1144046255204073488) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 974919) (lf 9298240000213807661152) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 8781289767206029213708) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279055281267048460) (lf 1134993975838007326) (lf 8781713125362212110384) (lf 1279055281267048460)) (node (lf 137451705548954) (lf 9298275992726942973982) (lf 137451705548954) (lf 137451705548954)) (node (lf 1024093) (lf 1062972117538930708) (lf 1024093) (lf 1024093)) (node (lf 1693419988264583272) (lf 9003074034455920082956) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 26940786663461) (lf 1080969471201902627) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 8855301941074556616748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 116010288382000) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 7010501419716539875348) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3440975) (lf 882809991307231294) (lf 1122313)) (node (lf 3288686607) (lf 1144006672784883728) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092566125297862) (lf 9298113881832055013440) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 738665109706276872) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389090457605734408) (lf 3506559) (lf 1062950678270148646) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1062972116733624328) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 1071944681640542220) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8191210140627843104918) (lf 1144021519011135528) (lf 13154844740) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 8855247895680004816936) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 104464342835262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 1071944681774759950) (lf 8389615723) (lf 8389615723))) (node (node (lf 97318121824393) (lf 1135017068199903304) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 8855392013067104190508) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 127558315606120) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 1098979474081218580) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 936838893184614436) (lf 1138823)) (node (lf 8560118009301034107016) (lf 1080987063388209187) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 9298023803242437673012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 1826876) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3490145) (lf 93469494558756) (lf 11476770955)) (node (lf 11142328850567661961230) (lf 900825483422728208) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 132505178595529) (lf 9371954905720602493000) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 96766150443016) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117110136283283) (lf 138549404860432) (lf 129753781469226) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 7822284265248361283614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761883) (lf 1044951121422778380) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 93467883945996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29140078370853) (lf 954862087988478004) (lf 15838576700) (lf 29140078370853)) (node (lf 175926223011888) (lf 8265096200508301541416) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892515) (lf 1004417077119418404) (lf 1892515) (lf 1892515)) (node (lf 14020088509751603462204) (lf 8781442890692871716878) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 882798996190953514) (lf 2483200005)) (node (lf 33538393350181) (lf 1144046259834699888) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906463941) (lf 9298113875234985246772) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 15838576723) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3375473) (lf 1098979475154960420) (lf 1171471)) (node (lf 62126769446957) (lf 1135020364117164048) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 9372081009808703979598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 127552476479496) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 153937533632520) (lf 927848736225869854) (lf 8707718983484380266544) (lf 153937533632520)) (node (lf 136352328261800) (lf 8265096195010743402526) (lf 136352328261800) (lf 136352328261800)) (node (lf 2056403) (lf 116008006680590) (lf 2056403) (lf 2056403)) (node (lf 991351) (lf 882782497342455820) (lf 991351) (lf 991351))) (node (node (lf 8412526037914533249156) (lf 900827140743299136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 7379508371979579588652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906709733) (lf 1004399485335765034) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443547838) (lf 130851414065166) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 11946688562) (lf 2617319431)) (node (lf 130303739125901) (lf 1134993975837704208) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472298741900) (lf 9150485886046581620800) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484331) (lf 666607515668217864) (lf 16980484331) (lf 16980484331))) (node (node (lf 44531361898509) (lf 3539321) (lf 134151425392676) (lf 44531361898509)) (node (lf 1080969475564863656) (lf 6346436652957855711262) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777863) (lf 9372081019704308629600) (lf 1777863) (lf 1777863)) (node (lf 1085498367650955440) (lf 8707529812508821061644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1279072875734794252) (lf 878296496611885096) (lf 134152230699056) (lf 1279072875734794252)) (node (lf 4362575925) (lf 7084324435803647606824) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 122606553661476) (lf 1810645) (lf 1810645)) (node (lf 1693419988130267224) (lf 720657313769357326) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 57727649128487) (lf 1116999922857476160) (lf 57727649128487) (lf 57727649128487)) (node (lf 4899528711) (lf 7822320301741961707564) (lf 4899528711) (lf 4899528711)) (node (lf 6912794663) (lf 936845485086998576) (lf 6912794663) (lf 6912794663)) (node (lf 3522827) (lf 93468420816916) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4899086345) (lf 3375445) (lf 12751994942) (lf 4899086345)) (node (lf 7449485351) (lf 927836086473162768) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092016033906830) (lf 9298167925027583557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 6494001586253917896712) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422773267) (lf 94568939094032) (lf 8781713119864653971494) (lf 3422773267)) (node (lf 64325524299797) (lf 8264916051025648255006) (lf 64325524299797) (lf 64325524299797)) (node (lf 729173) (lf 14161084424) (lf 729173) (lf 729173)) (node (lf 66528306044981) (lf 6493992581253686394892) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 123708011454623) (lf 927836092177694764) (lf 15839199340) (lf 123708011454623)) (node (lf 516127) (lf 7379562412976084877352) (lf 516127) (lf 516127)) (node (lf 123709890896033) (lf 127557510103144) (lf 123709890896033) (lf 123709890896033)) (node (lf 16980599027) (lf 7674584203072756809742) (lf 16980599027) (lf 16980599027))) (node (node (lf 128104447402121) (lf 1144024269602144328) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 134154580066420) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 1098959680723976212) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3440943) (lf 11007164452) (lf 1204363)) (node (lf 1053936882281627786) (lf 1117015863829921888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 8855337974269622157364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 1062972120760156228) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624270987) (lf 3195235) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 3288702993) (lf 1080969471201902608) (lf 3288702993) (lf 3288702993)) (node (lf 16175079633) (lf 9372062992111659581512) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1098979473275912200) (lf 1974385) (lf 1974385))) (node (node (lf 116560313360530) (lf 756691601501478942) (lf 1044936280431722544) (lf 116560313360530)) (node (lf 1396180759832051750) (lf 9298023791147809767454) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1007691) (lf 1098994316951322636) (lf 1007691) (lf 1007691)) (node (lf 139104664461525) (lf 7231916387398939181068) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414891845003001860) (lf 1008905279020490804) (lf 130854635290686) (lf 88255274414891845003001860)) (node (lf 106115288670369) (lf 9371900844932887904296) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990851) (lf 1071979317867429924) (lf 1990851) (lf 1990851)) (node (lf 139105000128732) (lf 12349194254) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 1071950180540858410) (lf 10000343173)) (node (lf 59927477755949) (lf 1144052854756982908) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027366541) (lf 9298167918430513791028) (lf 14027366541) (lf 14027366541)) (node (lf 16040943819) (lf 16376291444) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3506545) (lf 1044925280483246116) (lf 5301739535)) (node (lf 62125695639569) (lf 1135023662652096528) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117540287063797563540) (lf 9371954912317672259668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 720654015100207116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221195) (lf 1008893184392585246) (lf 107763951239216) (lf 221195)) (node (lf 16845889715) (lf 9371900839435329765406) (lf 16845889715) (lf 16845889715)) (node (lf 2056347) (lf 1062972117136277518) (lf 2056347) (lf 2056347)) (node (lf 16712130803) (lf 1098955282677465100) (lf 16712130803) (lf 16712130803))) (node (node (lf 319495) (lf 954868679756480547) (lf 319495) (lf 319495)) (node (lf 14295834821) (lf 8855247897879028072492) (lf 14295834821) (lf 14295834821)) (node (lf 16443613413) (lf 950373881993625642) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 87970862825492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 1507488) (lf 11208302727)) (node (lf 130303739076749) (lf 864783491727163408) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 8265069192104676802624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177957) (lf 792721504474628104) (lf 16175177957) (lf 16175177957))) (node (node (lf 26939175837705) (lf 3416479) (lf 7010555472807673069606) (lf 26939175837705)) (node (lf 16308936883) (lf 7600815249972386922526) (lf 16308936883) (lf 16308936883)) (node (lf 2023635) (lf 9372081032898448162936) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 765699906978791436) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399822) (lf 954870334661230632) (lf 11945869362) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 8264916056523206393896) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 116010289201200) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 81373390077966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 1135014321366990912) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 9298059827641410191404) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1062965522348212272) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 8707655917696434176020) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261111941) (lf 3539285) (lf 15839002732) (lf 110512261111941)) (node (lf 4228210727) (lf 1116987273641295888) (lf 4228210727) (lf 4228210727)) (node (lf 44535523123217) (lf 9372026958916594040896) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 6494019600652427411464) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 109964249595920) (lf 8707655929791062081578) (lf 12013707411)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901705) (lf 122606285062156) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 7010501415318493364236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123158188531870) (lf 1008913530458210348) (lf 12751192124) (lf 123158188531870)) (node (lf 12953575583) (lf 9298023796645367906344) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 1310803) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816747) (lf 8707610878401625505806) (lf 17114816747) (lf 17114816747))) (node (node (lf 101716168319113) (lf 1135020368882270286) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 9150666019036560490540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 116011227922492) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 855775199403425830) (lf 1597587)) (node (lf 26941055131661) (lf 1135030259721961539) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 7822347327737772490804) (lf 1695947) (lf 1695947)) (node (lf 9150634525732254580904) (lf 1062977070374420584) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140957195) (lf 3211625) (lf 828760198977306660) (lf 1140957195)) (node (lf 7583703081) (lf 927851479636181008) (lf 7583703081) (lf 7583703081)) (node (lf 679955) (lf 9298113889528636407886) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 1044909887320457224) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 774706000279396382) (lf 882802288551755824) (lf 10671546515)) (node (lf 1396180759832051750) (lf 8855337962174994251806) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1810643) (lf 116009215311886) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 8781442889593360089100) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125905692598437) (lf 1116991674574110772) (lf 129757942218856) (lf 125905692598437)) (node (lf 106115624206496) (lf 9371954888128416448552) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258181) (lf 950356289538883622) (lf 7047258181) (lf 7047258181)) (node (lf 2089087) (lf 9529950222) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 96767761154096) (lf 11074117765)) (node (lf 59926403915789) (lf 810734797835190288) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 9372026952319524274228) (lf 15906611397) (lf 15906611397)) (node (lf 9224444023324234301610) (lf 720654014831771656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86871016292486) (lf 3342709) (lf 8707718976887310499876) (lf 86871016292486)) (node (lf 132503030833321) (lf 1135030259721961488) (lf 132503030833321) (lf 132503030833321)) (node (lf 729159) (lf 9298276022413756923988) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 639588116927201292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 1080971123556745246) (lf 114361021104176) (lf 1269907)) (node (lf 16845791403) (lf 9371954882630858309662) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 122606285127700) (lf 8389402717) (lf 8389402717)) (node (lf 17114783975) (lf 8781505939988143390732) (lf 17114783975) (lf 17114783975))) (node (node (lf 1035920284480454790) (lf 1008911876090232867) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 7379562415175108132908) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 14966669354) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 10738630676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 127554087092284) (lf 13355835527)) (node (lf 1062944631225090188) (lf 1008898681950502928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 9371873836529263165504) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177901) (lf 10738532360) (lf 16175177901) (lf 16175177901))) (node (node (lf 10035244958226898321416) (lf 3383707) (lf 96768163708966) (lf 10035244958226898321416)) (node (lf 33538661834789) (lf 9150341752166807830558) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023623) (lf 1004392885984198664) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 882793497290637324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88521357582479) (lf 1116999921246863400) (lf 129754720993340) (lf 88521357582479)) (node (lf 11658900736126696718380) (lf 9371720700947792756776) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1827023) (lf 14966784160) (lf 1827023) (lf 1827023)) (node (lf 1121531562716496056) (lf 101165808336910) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101716168335525) (lf 1008916278633300040) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 9150512896649229615148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 14161412144) (lf 16577781927) (lf 16577781927)) (node (lf 3391763) (lf 7010564470111323176980) (lf 3391763) (lf 3391763)))) (node (node (node (lf 900812293645844612) (lf 3539287) (lf 828753601907441700) (lf 900812293645844612)) (node (lf 7449600043) (lf 900818886352863248) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192777) (lf 7822347338732888768584) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090831) (lf 828759097586614280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 123156241842192) (lf 1062950678538584106) (lf 1220629)) (node (lf 134702322573461) (lf 7822230222052832739358) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 950356287794053132) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 6494001588452941152268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 319523) (lf 1135001672419401772) (lf 13153894460) (lf 319523)) (node (lf 139650863194270) (lf 8265042157312772997160) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892581) (lf 1004396186398179364) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 7674611224670521081870) (lf 2072701) (lf 2072701))) (node (node (lf 128105521225897) (lf 1080980471888609364) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877768) (lf 9372062976718496792620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 127557509644348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473695) (lf 130851816718356) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1204357) (lf 3260709) (lf 101166076919844) (lf 1204357)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 679996) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 80396297311661228071944203) (lf 3408225) (lf 765702100633337892) (lf 80396297311661228071944203)) (node (lf 7449600015) (lf 1116991671687872528) (lf 7449600015) (lf 7449600015)) (node (lf 15101206735) (lf 9371900862525073948744) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452495) (lf 8560081958509419560968) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 696341) (lf 136350381572112) (lf 107763548586026) (lf 696341)) (node (lf 828761849185206420) (lf 9371756724247253647390) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454554312) (lf 116007872462860) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 134706483601589) (lf 765688906493804556) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 878307492533633076) (lf 15570108476) (lf 1400995)) (node (lf 175926223028284) (lf 9150512894450206359592) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 122606552842276) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 7674638246268285353998) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 101166479573034) (lf 4630585349)) (node (lf 33538124898317) (lf 1135039055815114787) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027415749) (lf 8265096207105371308084) (lf 14027415749) (lf 14027415749)) (node (lf 7315742763) (lf 1071986468652433516) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 3244397) (lf 936849888569327652) (lf 11610988683)) (node (lf 26941055115281) (lf 954876376337989648) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 9372026966613175435342) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 107761266884616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18791202836) (lf 878307491057238046) (lf 1098975073886765104) (lf 18791202836)) (node (lf 105565532881064) (lf 8855364983772758523934) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 1004396184921784334) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 1062950676525318156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 134156391448686) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9372062974519473537064) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1044957720237375526) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 114358739402766) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 11812470832) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 1008893184392282128) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963874826322060) (lf 7822320312737077985344) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13429788191944845590572) (lf 7674485120582419595272) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927828394254614662) (lf 3449251) (lf 8781713118765142343716) (lf 927828394254614662)) (node (lf 131953275011240) (lf 1135043453861691408) (lf 131953275011240) (lf 131953275011240)) (node (lf 12618104422856315781190) (lf 9372026976508780085344) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1085498367919587504) (lf 720657313635139596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279072873453092876) (lf 1135014319085289502) (lf 9003074054247129382960) (lf 1279072873453092876)) (node (lf 137450900242586) (lf 9372062969021915398174) (lf 137450900242586) (lf 137450900242586)) (node (lf 15101305045) (lf 14161182740) (lf 15101305045) (lf 15101305045)) (node (lf 1693419988264583256) (lf 129751768203276) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 22542605918217) (lf 1080969471201927232) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9150449846254446313516) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 122607358148656) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 9002749779680795328532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1140924423) (lf 3457359) (lf 936853186835775550) (lf 1140924423)) (node (lf 7449485355) (lf 810742494416699408) (lf 7449485355) (lf 7449485355)) (node (lf 8191291231262545068174) (lf 9371900858127027437632) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 8560027915313891016712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 3539327) (lf 12349390886) (lf 1204243)) (node (lf 64324987412501) (lf 7379472335485979164702) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 1071979315988381704) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867109) (lf 1098966279404814348) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8191210140627843104910) (lf 864785697394393132) (lf 1062963873617641552) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 9150395800859894513704) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 122608298491966) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 10738581518) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104984289447) (lf 1135017070347386952) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874311) (lf 9150539918246993887276) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 129756533555308) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490073) (lf 12349243412) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 1044925284241702948) (lf 1204359)) (node (lf 1400875) (lf 1080987063388209219) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 9371810779537410097204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 1071979319612260414) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3514795) (lf 792723698397610020) (lf 13624254603)) (node (lf 1450033) (lf 927847081589604368) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 9298239987019668127816) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 101164197052424) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117110136283269) (lf 138551552344080) (lf 134151828045866) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 8265006123018195828766) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 680011) (lf 1062965519932293132) (lf 680011) (lf 680011)) (node (lf 136905641205973) (lf 828759097855049740) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88253503491431971867082756) (lf 954862082686738484) (lf 15972810812) (lf 88253503491431971867082756)) (node (lf 106115691389105) (lf 8855392010868080934952) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 1044957720103157796) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 9002803819577788989454) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 936842191719497770) (lf 4630683653)) (node (lf 26941055082509) (lf 1135043458626453624) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906463885) (lf 9371900851529957670964) (lf 15906463885) (lf 15906463885)) (node (lf 15906726091) (lf 15839420524) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270731) (lf 3408241) (lf 12349374500) (lf 43431850270731)) (node (lf 62125695672337) (lf 1008922871206674448) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771093) (lf 8855446078252865290324) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312604388730732592) (lf 129751499767816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 954870333990141982) (lf 104465416306736) (lf 1269787)) (node (lf 1116998273120764072) (lf 8855392005370522796062) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1728667) (lf 1004407180038225934) (lf 1728667) (lf 1728667)) (node (lf 8523800691) (lf 936825693676208140) (lf 8523800691) (lf 8523800691))) (node (node (lf 8412526040113556504708) (lf 927847081589604387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 7600869300864496861228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443580645) (lf 122607895920682) (lf 16443580645) (lf 16443580645)) (node (lf 1148555359906676926) (lf 134149948997646) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 12349341756) (lf 4764803079)) (node (lf 97318390243469) (lf 1144001175226662928) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 9298059838636526469184) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 7674512142180183867400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 3187075) (lf 765703200144965670) (lf 26939175854089)) (node (lf 1466419) (lf 6641584558137745408030) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 9298276037806919712880) (lf 2023641) (lf 2023641)) (node (lf 1085497268139327664) (lf 81373255860236) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302559) (lf 878307491728326696) (lf 101167015624754) (lf 1302559)) (node (lf 68723839311925) (lf 7379472340983537303592) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353237) (lf 116009618112550) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 6493920524759159963662) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112241161) (lf 1135012667535654947) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181895) (lf 8265042159511796252716) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 950373882396278832) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 792714902304587796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4899282953) (lf 3391829) (lf 13154648132) (lf 4899282953)) (node (lf 4228259855) (lf 954857684640038928) (lf 4228259855) (lf 4228259855)) (node (lf 1712209) (lf 9371954901322555981888) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 828753600028393480) (lf 8523751535) (lf 8523751535))) (node (node (lf 10109185075051814354963) (lf 107214463729680) (lf 134151559610406) (lf 10109185075051814354963)) (node (lf 64324987297813) (lf 8855211861385427648542) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 14966390792) (lf 6510288969) (lf 6510288969)) (node (lf 66528305913909) (lf 6567779557548658819084) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12886220958) (lf 954857689941966892) (lf 16376070260) (lf 12886220958)) (node (lf 1040447) (lf 7600923341861002149928) (lf 1040447) (lf 1040447)) (node (lf 123709622460577) (lf 129756533358700) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599019) (lf 8707601871202370748430) (lf 16980599019) (lf 16980599019))) (node (node (lf 101716705222821) (lf 954876383787122766) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259970569) (lf 9150593961442522431532) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1507411) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 9932603412) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 792724804620124198) (lf 1335435)) (node (lf 1417261) (lf 1117015860944044099) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9150485879449511854132) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 1071979320820219984) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3260771) (lf 8707655926492527198244) (lf 11476885643)) (node (lf 7583703085) (lf 1116998268757737488) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 9372081006510169096264) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 12349145096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 756694358199435294) (lf 1071957878195994672) (lf 954862087049461892)) (node (lf 170432221659186) (lf 9371810767442782191646) (lf 170432221659186) (lf 170432221659186)) (node (lf 614427) (lf 9395920908) (lf 614427) (lf 614427)) (node (lf 139104664461493) (lf 7674638245168773726220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044026257412) (lf 1008913530995081268) (lf 134153170223166) (lf 88255274414894044026257412)) (node (lf 869299194036617376) (lf 8855446054063609479208) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8929278100447367282850) (lf 14161313828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105000063196) (lf 855761998687207438) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 11074084997) (lf 3277117) (lf 1098971778305130538) (lf 11074084997)) (node (lf 59926672416781) (lf 1144052856904466556) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611409) (lf 9371954894725486215220) (lf 15906611409) (lf 15906611409)) (node (lf 16040943787) (lf 16376389748) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301854223) (lf 3178869) (lf 1062939679261163556) (lf 5301854223)) (node (lf 62126769446929) (lf 1144030862041055248) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406036) (lf 9150666041026793046100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 6051171644292049518604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 8560226095687728234544) (lf 10671579283)) (node (lf 12819194011) (lf 8855446048566051340318) (lf 12819194011) (lf 12819194011)) (node (lf 9224371956932425629850) (lf 1071979316391034894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114800375) (lf 9395732492) (lf 17114800375) (lf 17114800375))) (node (node (lf 843815) (lf 954868685058244672) (lf 843815) (lf 843815)) (node (lf 15369576645) (lf 9150395803058917769260) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 1004417077522071594) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1044923084413141012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 104464342564924) (lf 13355786375)) (node (lf 792728653582860428) (lf 900812289282998288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465358) (lf 8855365002464456196160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 87970057519112) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 3441021) (lf 7674638259462424887334) (lf 44531361882121)) (node (lf 16308920467) (lf 7822176178857304195102) (lf 16308920467) (lf 16308920467)) (node (lf 1728663) (lf 1004379691844468744) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 792721504743063564) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635470862) (lf 1008913530189774888) (lf 134152364916786) (lf 1288081174635470862)) (node (lf 4094074925) (lf 8855211866882985787432) (lf 4094074925) (lf 4094074925)) (node (lf 1040479) (lf 122607358967856) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933496) (lf 747685508603494414) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727649128457) (lf 1144021520621748288) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 9371846803936382615596) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1062972119417978928) (lf 16577847527) (lf 16577847527)) (node (lf 3440913) (lf 96766955749396) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92368171745412) (lf 3359063) (lf 15973220462) (lf 92368171745412)) (node (lf 2886000655) (lf 1135001672419213328) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192783) (lf 9298276011418640646208) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 7010528434717234380808) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 113262784528400) (lf 96768432144426) (lf 12013723795)) (node (lf 134702591025331) (lf 7084360459103108497438) (lf 134702591025331) (lf 134702591025331)) (node (lf 729161) (lf 950349690724188172) (lf 729161) (lf 729161)) (node (lf 112434676557187077582389300) (lf 8560027917512914272268) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 123158188531870) (lf 1080958479508570156) (lf 936856480001851452) (lf 123158188531870)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 1728672) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2089211) (lf 8781397854696597929998) (lf 2089211) (lf 2089211))) (node (node (lf 128105521160357) (lf 1144027568137027662) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 9298239971626505338924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 122608297689148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 9003056024455457079316) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 1071947981517602854) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 1135030264486920288) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925323) (lf 8265069185507607035956) (lf 1925323) (lf 1925323)) (node (lf 9150666052579047833768) (lf 1071984269629177960) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3020005387) (lf 3309929) (lf 801730897652367396) (lf 3020005387)) (node (lf 4362477585) (lf 954873077803057168) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 9371900865823608832078) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1062924286098374664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546503) (lf 774708756708950046) (lf 936845484885508144) (lf 10671546503)) (node (lf 106115288703145) (lf 9150485867354883948574) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 122606285078542) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 9002803818478277361676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517145063557) (lf 1116999922052169780) (lf 130857453863016) (lf 99517145063557)) (node (lf 106115221553312) (lf 9150666016837537234984) (lf 106115221553312) (lf 106115221553312)) (node (lf 7047258149) (lf 1004399485067329574) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529118) (lf 7674701296663068655630) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 855780696961564720) (lf 13221601413)) (node (lf 59927477723149) (lf 864777994168942608) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906414733) (lf 9298276004821570879540) (lf 15906414733) (lf 15906414733)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 3252619) (lf 8707800041680603316260) (lf 927828394254614662)) (node (lf 132504104607917) (lf 1144037459110920208) (lf 132504104607917) (lf 132504104607917)) (node (lf 974937) (lf 9372062998708729348180) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 7010402336126691033100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 1116999920575774750) (lf 8707908134668730171440) (lf 1269899)) (node (lf 104465551409306) (lf 9150666011339979096094) (lf 104465551409306) (lf 104465551409306)) (node (lf 794717) (lf 950356288330924052) (lf 794717) (lf 794717)) (node (lf 1144050661371822310) (lf 8707745985290935238668) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1035920284480454790) (lf 1008911880586788928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369674949) (lf 7600923344060025405484) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 101166881595440) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 6567779561946705330196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 129753110380604) (lf 11208417415)) (node (lf 1062946280693858444) (lf 1080956277062172688) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 113813078204559) (lf 8265096213702441074752) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 6125057697579801018376) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389073414974177288) (lf 3408255) (lf 101166210318374) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 9297915704756752678942) (lf 33538661834773) (lf 33538661834773)) (node (lf 1630359) (lf 1004393985495842824) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 936836692819181580) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282391) (lf 1134999473396146216) (lf 134152767569980) (lf 105014166282391)) (node (lf 1564735) (lf 7379508369780556333096) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 14161281084) (lf 2089183) (lf 2089183)) (node (lf 1121530463204868280) (lf 87970460172302) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9298086849239174463532) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 14966718512) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 9002812830075578630164) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109962438189190) (lf 3391835) (lf 8560036937906308562980) (lf 109962438189190)) (node (lf 7449436175) (lf 927840484519739408) (lf 7449436175) (lf 7449436175)) (node (lf 53331750363153) (lf 8265096218100487585864) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 792708305234821128) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 172051) (lf 123158389325840) (lf 12349423658) (lf 172051)) (node (lf 101716973625493) (lf 8264952079822667284510) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 101164465676300) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 828753600296828940) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 352291) (lf 1144008874291871788) (lf 1044949469739221052) (lf 352291)) (node (lf 1581121) (lf 8855337967672552390696) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 950356289404665892) (lf 1925349) (lf 1925349)) (node (lf 68727732084845) (lf 828759097989267470) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128104984289417) (lf 1117009263874179107) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 9372080991117006307372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 129756532932668) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 134150351650836) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p39914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b241ac84710694bce1c392f1911a4bbe4478842a5db1414307875ca5634ac443752eb8ab6140c95f52c1910a4ace46e88da90e34acc56692c116a61b7c43852e98c1e1b3a438c55710e14ae646e88db25c121c609885430936041c52884ed095a21bc43888d5118e1fe43f087ef02a204ac95ac0c9028d4ace9608b5309361b7c95992b9169a05b45aa853b09ce041c95a52e78ee24b962a892d98cb21e5a95cc56125822d4c24d86df25b22d542768543020e12b4439888f11b24b945ad870d0a964ae45a552e586aa49fa96cd2c116a61b7c8d9888511ba236c96c8b4b0e1a2d6c966c763256f155c39983650f414ace2b092c116a61b7c96692b316b61c3494f8b4b16aa042c95b52e3827615848dc8343023a0b6296cc10b25754ace9608b53259a1b7c959836f20d94ace1ba8b4d06aa4aca960c70b16b64b045aa87630e262d2c2ab86df06b24b62970c5570e660dc43d052df86e6054a96cc53d25b14b7607e926ea5831c2c5ad871316961b7c2a2835925824acc5a652ab86d64aaa960c3590a8a156c3b192d502da2b34098810525814b6e193875ca583052496087f2a5b31e2446988d5110e4b5e2798568a5ab13fc2a38574a5a71e84968c8db11ba20ec1c352cf8cde1e8a959c73306ca4aca966c5410a762d6c5aa92cb8ab64a7a964c3d308254b1e46a88d2a58b235c95e84aca58721cc960c88f11b21e2295fc5490ae94af64638870a577150c95b52b98216150c24d92b716aa140c2b88a5109da12b443788d50fc204b40368491169d4ade24d84e7256b12b48ee91b2a567155c3b1927f0f42234c958c8d511bd4abe2568127255b21bc46a87e0a553052495487eca557155c93f88d3255323543fc8152a54f1fdc46e88850ad14a963bb87372547157c1bb87aca54321bc46a87f8a53f140c948529d895a21c446387ef02914a6e2e787aaa5331b7c3c452978dfa1c242cb5295911e1ffa949c8d50fd94a462a58574a51f13843ac528d80ca038a945c88d111e232a944c3630cc24a1e1c392858fee4a0e46e883aa503157c39b87aca4ff1d8c3c4527d8262198493dc14924f31fdc46e87eaa41b156c90652778a9e13fc25b52758e6e49ce389927189fe1d620c9c031032549be2a683b5096949b627c812aa4d7023490752698bbe177427152678c6e1a2a932d24f0dae00742cb41bf830a177c0df52639196498644787e6a4bf0234055525d8b5a186292dc5af0c3148969128802a4871754921444d8bb618dc22681c0a4b318ac12e51f58baa079c9134059817a016427148ab899a133c8fa4807900e0d7441bc8ab106d495e2e7868aa4ab151c25b52538a0a18543ad5251812608521d9c3a10765493e0c482f70dae0b62428c88310a1493621784410a6d492e1ea8412a49300ec08848bd87ae007a1d8c3a109520ec23dec17b0b520bac0c841bf80c206fa3afc7bd11791d5e3ab84cf0ebd491e3158666a48b04fc09e801ea487016c0e047cf91a21f3a920c5510f291ed63da8000a47f016c10a8587038148f609e8342a47716e433352398c7214da91bc3a10b4e12a41d9523589fa12da919c43d085a14da411c8cf10451f063e087e8a46314c422447938f2614843cd522f80c2138a916c5cf0c3548ae2e78618a453213c45dc8ab1175489e02d81bca44b234440c48a98f7a22a2911c183008a16fc0d648a39146191244dc57b0f7a226a910c62d0c5e14da90fc1830b7a1b5c0d7800705b148660ed8183243a06ac2be857f243148760018005037a161c10a48258c6208523dbc7b71049486e1d280450b7e0f1290cc1bd089b003410a4447889a147c2235217884211223e8c8830fa1213645f884ca42b060c02285bf0355484e4538805917e2012908c093241f18dc10a520d8a8e13ec2b9520b8fa6482646e87f6a40f16dc3c840c5898e1fec46388788187030c00680c4a40b1b5c17d8722a34b2a1c55986f5158d39ae73591a09cef2a1c0368c169ce32d642f88bd29cd7469434b91a684c7098c7358e7504d239da131d2051ce2098c736520584ea098474052038416080c2d98616a403026429b51ff8dae16bc38e51fd8bb618ac34951fb8e561d2c8fcc38b23ef2314463883ea3eb156c2b787ab0a621192310c62115a62c7c2f78b1ca3e722cc42f51f195f22c0c2f68b008c43188456e85ed15b518862f885f3167d187e310857d0c3d47be1518295178947b62ad849f09f6138a733c1cd038a399a8f5c55b0a0615d28f4c55b090e107423351e78aba11aa8f2c08d048a02aa8f1c6370d19478631c8214a3bf18cc34446358ef61de42cb4415a37e05ac09cc139003d103e20a84cd081d18ce31a86330a6d477644391db91aa21ba8ecc14723af21c446387eea3ab1fb446a8886a3a70d341c148698e721cd43b785968f7f1efc43451d18aba0f4c20e848508cd11ae1e9846aa39f1ddc3d751cd8a8e152c59951cb8ab612442a48570a3931dc43cc4691883a110a347c6910b0e1a3a8e3c55909f2055c8e2c12b23871fdc46e87dea3831e841a0c7ff111e239219fc3410a6a0cfa8dfc11d026e05aa8dec5af0c2d46ee326865f0b2d19862ac81312369193e32786610b2d46e609d8164a36f13e43a351b586c6054a8d9c55309ce14ec2b451b18aa6120c279856aa35f13cc2b251ad8116023c29b51ab81ea0b628d4c17b0325) (ReplayFast.packedGroup 6 0x29464388b5902da29445aa855309e214fc2b4888926b2231c07e81070fc62d4c095849f00da2d3c27e926ea7171dac3d6538780da04aa5a5c105020e2d2c5a993618e32153c3ca4b4d90e20cb45a6525590e22d6427c88c50fc61d1c09386df0dd2495424f8b52969b29449b08b4ca69b0d841c3494b90e22d644a58acd27164e1c5aa84fb16a6041c2a192f70dbe1ba49a6538789ca04c42ac9386a71b041c093538ba7124afc5aa533f8ab20dc499f5389826215644388b5909e24e1e29f8569110a23743fb938586da054a9c1c68307a61074232537d89e214fc2b452bf8ab64afa4a5c94b09a24da49be52118f424b042b4494ba6fa4e0c5ae83790ac2252c3bb813b26d6059c999921106894e0e2b0937d27062d549488b5b0ec64e1446e88db26e54e163ef88c110e22d64396936909ae13e48db81270dbe49529c1c55710e22d64278853f0ad2221446e882d11b60dbc2ab887116b21cb43d08761270304ec1ba834326ff0b3c18b537d90e24dee1969054a6774cec1c553798ac20dec8dc535f89ea4cf62f6874aa59f155c1b992ce8acb13bc23e8564a5ab128c29b494d8d1e35ca438c94d16ba155c99e935f25aa2d540b68acd02620dc40a987ff111e23944388b5b0ec64b82438c87126ef15449a4525581fa041c92a8b52a6bb04141ac8148a5ab25345ae855725aa2b349b38131129a2d742ab9376a5ab21c496a853f267a25345ae855725ae221444488dd118e236c3f1937b0eb21ca49bc8b5b0ec64d729bdca5109e613fc2828b53169e041c9ba537990e2252c270856106ea04ec3b8816b0f260d143189250a6ef221446e87f725bd4dd60368124a6e7155c399935ca6e313449b4536f8b6606a29b4c56126d14cfe3b1933f02a54db6277847f0acd4dae26d84e126d30dd48dc5277893e49da25bc54f096d4d9e29f92d6a5fb4bf441d53658cde1ab29b1c49f24a94bfe97f92d69003211c400536185860a7c88c535fa5aa41529aec36f0f414cd617590a2a5ab4cf499a894d16ba1ccc1908b4b0aae21c496a839126b22d540b68acd06e204c48cb917502a60b849adc7fb062e4c6e463882ea5ab4cf499a8321169625345ae855710e241e46bc935916aa4b5494f931b16a54d6629f84f325ae049c9abc88926ab231c3f1534f8e721cd42cb533f86824b82943d28702a54cf699e933f169a4d3c0b9535391aa234c3c5533da67a2d549a78b4ca6a31d8c1aa92d0a69f25345ae8871269e4b443b0876326262d6a9a7c355269b2d6c9a5c54b26931dc43ca5347898e1f7c46e8876a68b0d34993c369264d4cf629f8b4d129a2d742ab873306ca4c9c96b8355110a22345ad88dd111e04ec3b8882d11b6210c18b933d059e0d0a9a1c83b1086237444787f7111a054c2868568a6830b8446e882d062d4cfe5a6894d16ba4cfc566836b0262155c0a987f711ba20ec1c3835516b622144388d79253e1dc43ca8b550a724b5a968c36525a24ada941d28311b54c9e2ab853f264d4cfe2b08b4d129a2d7499f8b55253e2d6c1aa9062a67f155c29f84f30ad2221444688dd111e20b446d8843267a0d94836533d8aae0d7c1c587330f4a4cee136831aa6731a0c23253038abe0de40b285350f591dd698187f68ee71dd43b98596a613128c3b986dc929b253498453378b5a186a99ac321020a2d2a977c7ff25de0e22999c55f0eee0dec3d9532d893e4cb2998c3c709c54cb62a684b6a653127c25b531d876a12ca0aac843252a055298cc5ad0ccd4c2e150838c96af127c2594b51911e22324a6c94d129621c439b93190eaa4c2c566932d26522d4c98e835f093e04c42ac855f0eee1eac33485cf236a1fdc3fe88dd116620ec433838305422d5c307867b0d0618145a7859716a21b741e480b708b60ccc20b932f8a9a14da996c35516b64cae3bb9240a653041c2a1927ca61721c439b93190eaa252c4a6930b16a60dec98e532789e64bcc2b4531d893e157c3d687b10a421dd43b985cf096616c42cb530b8e6e13b4083930b0fdb1fb446a87e1024d4c6e37a8b5aa617150c2af931b16b61dac98553198e6e21c427f850316a62d5498c931d16b64c963b58794a6470524990d2930fc14aa609892a8a63f470c093531d8a7646cc44388d50fda4c6e2af8355020e05240988acd0eee4c2a98ccb5516a6157c29087ad0aa246cc446888f10862d6c1af8355070d020608f83d709c501fe03f800301014c4e2a58794a6170dec3d652fb853e0e2296dc5590162055a438d30b169a21c45ae855f25f62d5428192db16b64c4c5a987130a8e2d2c2b8834f092a2d5c16282a122514c4e0839312a62f12542b85313a5b62d6c2a0930f8dbe4bda96dc87116ba4bec5aa850326161cdc2af894b129a1c343b5854b0f2e1eac31592970b9e4b6a97dd30f0a7614f497d530f89e6154c2b48885111a237444787f710864c3c4388b5d26162d343bb855f0e6e2d5c98987aca62b1c043888596a6270d7c988c2a107154c3e2a9887116ba1cdc2af87770f5a1eac1af868316a20dec56680b702ad4c1e39b855f0dfa1c243b59306a61b041c94ec49b25394c2e43892a516b94c269528b4ca60f1eac982c67b0cfe165a980c55726014c0e46e8884a60315a497fc88525fb23743fb8152a5f72d4c3858b5aa557151495552f98ab64b5297bc4ed255f126c95752f5a55a)) (q (ReplayFast.packedGroup 6 0x12de27f84b6a54f13cc953540586c64ff2953c289254e4f22a01c18306114a76085929ca54f14fc09892a6a7eb1cdc3ac52a78ab24a9c8da53c985660a2409885590ee22f0c29f92d7110a23743fb93c8a7a3042c0a453c98ab24b7c0a98bcb06be4a02446c30927ea0c2a159c28910e222341598bef06ce04c439693d0a74f0dac395855909f24f249d353d18ab246d43fb87fb11ba231c41d87df105e0e2c18d81cb24d90ace144888d10e24f449738bf5056650061b394008f73000444187b8a80304c49cbc559272d4ffe44288dd0fee19829fec53f02624bfe2ac92fea41f061c90753fb8b5a165a9e8c289111a21c41b393d0a7f301ac09552df8ab24b7a9fbc49b01fa12b29c1c46f08f24e0c5df53f5808206aa9f9c72d0e954ce629f81310ab24ce49f8c885279f23743fb93858ab24e1299cc4f10ad14a7e1e9933895cb05bc94f47d5a5261f52464d1f30fc920b63a5866d279e2322144c289105a2b942a5855b10e205bc51d85750aee0ac40358501092a01fc1668e5490e7223c43947db908e1f6a9f7c87100fe01ac74653e982464f969aa87d690c72374431482da7d2152c9f6832727ca20b29f6c7710e1a1e529f5c03500ed4f969f28870a7d321c4416832d27cb0a641619118a5eb00cc0554825830e2092416c82d178e21c4534806b0a961dc43ca812d8dbe1c343858bab1782041424d854309da4bd4096482d8276152c2ad877110e213e441693e517961eb43d784cf09c21354334857102d614dc237845d015a105c40a8bbf0fd2155422b884710d54f969f484f90e564f943a553e98a9617bc2f98bc514a22ef29f3c36f27894f96465888f0fce2052566c72b0a962b32416c4f906be0dec5e5872b03660c6c41688dd0fbe20529f1cb5910754f8628c850b02914f7e09393dda6aa20fa25bc49f096d4f6e24d84eb02161bbc2a184aca63b127c98e53d9893e49ba9ebc03f01554f5644893d3908a0e329e8c29916994f3e35688b1916622c2947c4d1251d4f1e2a886590f2148d639c85f90ea90f0e2a9810526b10a2614483c315da05cc3b8923525024dea978c5ef0e9548d657288711246247c2af877106be0a640d98b4d15e21cdc3d59235058a411a91ad3070cfe1e4c0dd86b5202d2d362a98b4ca3cf0eec25943c3a3ce1dc41bd928102760d0c0c48345065a21c42af83610366438422691ce808f0f0c02351e78ee20dec940888d97862f1c2a9887109e220543f188c711124d9a40ac127025603f4082810700de2eac5e08bbd062b127c2a7871924690c4e2a8853685130c5457a8bcb10e22fcc09d853f0ee222341a18345059e083c279855305320d840d98313105a20bc46e88c70fbe221440a812b235e0a24145806f08de02b4334845117ae479c5f0488d979621c429f855325ae4bc49e34315911a0c521c0d06d0702418a9e6c49f0e16153c98e44b78e1612da446c87106ca22329e5c83b071549de276938c911b1ccc9e04315862a2f1c4388bc30e660dbc0d984f3063620b446e87df024e03f4082810717562f04386927688d715443cb43158ee221c42358bcb17e62bd42a9937d027622344478843278e0d0c278855326fa221446e882d111a223c42188cb06c20b3c1c5872d06294f1e1af93be88d721c423593c727960da42ab8aed26fa22344478843277d4f2e3b8813b06860b3c1b488710e5613e418b882d2793237441d88c10fbe0e2c3a581d702550c563a581cd06294f1e1af88710e564f069e088dd105a4f160d9831aa78712348f34b4d969a4df29e0c83b277f0a641c548179166205a235cbc308d62b924b3c319039e04aa235c13b0a7e13c42ab87710ad2221446e882d08d60d0c167872b03660dbc18a446b911a223c465888511ba236c416813b0ac2259c395855706be1e9433486790cde06cc5df8bc50e960c542f982cf177a0d1c246846b07a6024c232842304294ef60838148a50f156494353a38e561d8c1b492d291a71d1c9d188d282ab156414f80b102aa0e229ddc545020a1fb49ae51c18aae47029dcc1050dd64e9627c93a4a76f13e42a2849b020e1ba425693b596b61d1a969c55725a54ece36f87948fff154c1b980b1274e055c46e87ff110a223c2b488e50a161e829cdc49b020e4e6a086c10f021a007a9d8c5ed07f94ebe2a78798a75b1b7c3c953ab883a14da9d4c34d070d48462a9853d0ec648429d3c7f711b6054c28c87a0a71315049c453a5824e498c3a353a391aa230a9c4c7630e56126c27586e927114e862a1810725ed47068e08152a717157c9c5539f8a42148c1a1539d89364e6e37484aca733151427c86e926194e5e0a99395a50a0e2a9c9c45d01854e469418388a71312b4437887311aa223c46188df11b21d0c3cf86970f092d6e8ed88c296b323744164b55a56623025a9c3c910ef237443b84c6969f1cec39e8596969b4bc41c54b4b8a324b82566c7950dbe1d1a528c55b092e14042b84845908e21124a5c8e310cf22cc433487190e22d644a58b4d14a22b349c48b5516962d3c5ad84fb0a8a2d4c92ac10716bb1ba497b4b4f90e22d649c48b55026215643968b4b16b6495446387fb27092d2e4388b5909f21cb42a58b4f16ba1dac5a581270fce223c46591b7271f1b7c9a44b4f90e22d6427c81310ab20dc40a987f70ffe237444787df11ca049c97087611695) (q (ReplayFast.packedGroup 6 0x22923ecc8b30fb12036459880c90ab231c42a487d918e231242bc8d510ad03be46a80ee90572354415481191aa2042409c8dd102520e641c88a090a720e442947cd91061f323e4c8830f9121ee467887a87a3233c1e847b5919e1ed22bdc8970af521ee449857a90f322642bd4859912a15ea28dc8810a35215e43f851a898f21f4263485590f2131a3eec87b098d0f4642a83d08f9b21641e847bb90ae0f42077c7dd01dd021e3e6808680031eec00045658aa61592a24c4f30acf154c2b340f785ee1b5c07b82d8a63b13f42a6931c8f4b155c3d254478e5a46da8dac5592369479e2a791e6a537157c94d52918abe4a4291bc02f246d490e0c29242a4a3061c9285227830a489a935c18724d548162de9204a43f0bec90f51e1830e47828e7c55f239d06be0c181ae835b060c0d643c5874a0f1236ec4a30db903ee25280fa8353060c0d441ab830606aa0d3c183034d07060c281c08aef156c2bb45758ab615d22b9c55b0ae515c62ad8570837b06140de41bb830a06ea0dcc185037112ee24f84ba896b127c25a44b9893e12e2233c55d08cd15e62ad857887bb0e9c1ee4215830e0852234c55d08d111962ae846488db157423647b38abe1eca3d5c55f0f551ebe2af87ae85b3062416c51ab831246aa0b4c56102d1058e2b08162a37315848dc41658ac205920b3c56102cd1eb62af87ac8f63157c3d853678a024d9a940c76b25014c2639d9308a3eb06148fa5219848648628e5c501239546fe2b091bea88b026c072416b8ac205aa9c1c55f2705510e0a8851708a946be279855302564d5c8d75441883a1122a1fc60f0ea92d565aa8746a87b06cc737543b8b5e1c74a1cc5890c31479e24f871523cd4a6e39e929aa86f1c54381930487f717cc1fd54358c922d3a3cdc6530e2e1e6aa15d1c7096613fc8e554238aba0f4c27153ef85de42929acc417013611228e3c4b3238e4d6428291ca8fcf1bd43f353678ab615242488572a6b32f0496ecbc325af041c962c55326b1471e5e084b305122f242a28871177a471c2818bc3020e01bc3f1c5530fc5471e5e091c728124a765e2887114d20b3415a93eea4df1bd494e47e7893615141ac87e690e721cc46c51c7977a2f0c438806f020e154c1448bc90a8a1f8e96b8889118e1f8c091486f8b66186a3f3c78902164b12259c289179215144388bc709661f9c5e084fb09fa2f0c5de855325ae222446387e328551f9e9cd886f11aa221c3f38bbd0a022f0c42fc55326cd1f9e037943289672f1c4388289179249bc8e38bc50bde12cc42f8bc10a8e508c42f8bc1093e13e43a688cb111e1f9c96e812696b71244906485f89f21ba49cd8b5b0e9912ce5e38871238e2f142f78289179249bc5de806f28662f042a383fb893e01bc27c941d098a04ac3f287e71166223c42f88cb07f61d341d586df096550ce27c810727364c5e43788d50fc204a28e3d26f178e0a245e48545238e29442a392551781471e5e3872d24de471c438855f05122f245de85f328622f042a39316a86313e4374939b0e932d6c3a4542f8bde4fca937d26f178550b62a980fd26b149be1448bc9178e154c9b3888711aa21bc9cd8bc11112231c3f1935901fa127c4388bc7285649bc5de539b89f215149cd542b89f250a6037812aa84f4f3c46054098a92502294ec54506b24a722b4c5530ad150860989384a6f71cb43a351c7978e0a245e488711796155c39584f9276e2f049bd84fb09fa2f0c5de91c726cd4dee5e38bcb28424deaa12d323024550863958289179221c49db8bc10a8e13e4534806b283a2ef4a10874728471b7c98e5421893e232c44787e725ba048aa0fc3732381507627c806f0be6506e09592630e954dee0bc937aa8331074a0bc549090e110aa0ac131267d234e39587630a8a0d6437588d30f11504e4618742a8230dbc90841538ab2054a9b7c18326dd50363868758a8174a0c1c553df81fa4ca29d3c76f0eda165a868c1b321a12176463885ca6031f8c463883f070d1fa63f483f7108e21823fac8470fe94bf62a58a5091b71d2c46088dd0aae236c3d051d38ab64a428e3c5f315cb4a2c3a547f7a60212fc8e044ab853606cc80b42b3893612aa144c289029e0acc2ad8ae50fed44561a68105159b4f7c1c647f7a38e21c43fb82890566152c0a791d32792140430f8acd17a62fd42f8832d058a4452566d1c705660a240a7854b0fee474c9e48501058a187c4388acd17a217cc1969114a3a70a6443851c790e21fdc14482b30a96156c0a7877114a24f2426784fb274e0a648e387950f2e1b7c3828717281a50443d5832d0d621ad488a85f312d625a498251c786ce1dc4a0591d317762eb43d5806f0d06471c05b8baea3a704c42ac92fd23a550469d08beaa81f04142a186ef25ed4e9e1598289029e152c9e484fb10e21fdc3b893a727665032a05cbb7069a502aa06d3a117cd502e2ac8be7020a150c95454098ab64c5a417c7fb118e20bc9e253cd8c562d3a566c5ef228520562f785f317a11fde159855b0512053c3b888710fee2b945e347f7826215640a784f9102a1f7c3f388dd111e1fdc465815306be13e42a5855b2792133c3d68acd17954f262ad816f0ae94e361e483fca54f218c3e942b385120acc9e492a70cc21fdc46e87df271a139427b84ed179e4f345f1538da71a049c5f1940781fa) (ReplayFast.packedGroup 6 0x3d4c0bc8bc508de29a42488487177a2efc03684f7079204b45e385ed07fa21843e0812a825b216c7a981790ade15b40968bc10e162d5c21991c8825b05e490e8f5309222ef42438bbf0792155427b8a6900da126c096872929b504b60bc921d1ea612445de8487177e0f2427b8a6900da216c2b7846f024e04b43f2875523e651a2a7cc05100f1216e53494f9177a01b427b885b178e2f14a83c5ed299d4f5e3b1872b27ad234605988d091070deca7d485ba9f22ef40bc8f53090e2efc1e4921d09ee29a40368bc90ade15b45e2846f0966220c5e095070e2653f45ab87290e6e0eac5e583f70ec619b442d550794d22ef40368bc917560d647508fef2552541603c9503801e0442a7ec71306461d62441d4f9177a05e47a98487177e0f242aa921d1792151427b8a6900da15bc5e284b30936220c5e587630cda1f9c5d5832329fa1ca4a80c79f29ff215447054fd89ee1d6436f9317a62e12b2441c16f0e6e220ca7dc7770f59220e53481610592220c05a8f90a9f33d4ca7bc49102f153d643387fca9e71dc429b53f78dbe4fdaa6cc7630f3d51a62f183fca7af19b43cf4f5382f25364a3493d70a9615c4266946314d24bf45de806d0cb23aa47a994a3807200cc2234f539782041c5348079001e014408991e929463d4aa78c4f902564bdc3f086df23b61e4415985310756110aa77c531089252a6221803f07894f5e2a58571099a4bf45de8a6908ea2efc32c841d23d21124221808927ad51a65e28a6928d252a2a76c54b0ae1216e3cf92b310b551a60bc946929b153ae2218447084253a601d80aaa9cf107c2cb54e590c64acc22994e38a2a1e7aa54cbbd090252a2a70c5190f41537e90492b316972d2c96f54dd8dde04249d254d982f253645e454dba68e0492a6cc54929b1234e27c88d2a9b352745e392550ae213ec5e054d78a92294243fc6230b3217dc322887f113953563b194d38e561e7aa68c33d0a6d533e095926327e5533601a8078a9971f7c95994c986de1e82a63c015022153163e088e6a98700cc22254c18b121c72a5fc093241d52f63fd886511a152ee09594b9a4c6511aa5bc3c723d1517e2f6945ea96b12dc07e8124a8bf0ffc1fe83ab098a04943a180fd28bd52ce39587a0a96319e43d253df8dbe4f7aa57d235274e1e52a56c421088952ae1e48454a95329a416488832279529e15180e2a94b16d433354a3816a2efaa50c41f0a6d527e94a8156a91f523c436549d8a0615c28ecc545020e47649cd549b86e64ff2a4cc13102a1525e09d816aa92b041c15954938a7e15a40989491910a523e9048150a91b476c4438568a91706c410348b588a61aa43dfc7bf11694ec61e493b0a913047400f54878e5652163b187a082c704ec0b1548386b252069f08788a857141430a942b08214876083921d1781235e46b8788a8ff1c6425d547d8cd251ee20e84648e4f152c2bb47218e4e160439054798dd2150497b54778a0615e2912d1a9244a0ae2a3ac5db038151ce319868ca8e31dac3d7546f82a64a54472946d8cde1e92a35d46724ed51a62a585010ae1519e09893cf0fbd51961f48876a8c7151c27d8570a83f1cac3b1941ea8c313f49ec52558a8a4952a2bc6df288d514643e945128ae0eaca2fc6df097551763749446a8ab5154095545b808a16fc0d75455a6aa5152a2cd28b0ad5515e2f6874ca8ab22242b55453a41222142b5545190ba21f42f683f5098a1d2aa27c683289b1dac3d55437a86e1eaaa25d2931165510e29f9448a85713743ad53ef8c2a1d5a9a1d355024d48762a6921ca55713743ae529d8cde1e7a91fc66f06de1e9290ec4ff01fa04149559328a3df512444493550249471e2a4857096b7150ca2488dd91124d5493b44b38966471c27f8a6911ba2d6c237920d178611fc2418479177a0ed45e28bbf0c1e39561e9840a96b721c4534806b05122f242a291c7096648fc5ad8e55177a13dc2a6849509122f0c5df94490792222442e935507ee0eac8f74e5594d201ac24b935c96b723744388a6900d60a245e48545238e12cc5e282cd056a395403f8b5b2686487291fc8dd10e229a40358289179215148e384b3241a396c5e1807f247e512246ec17911ba1254a15929c91bb471c25984ff11b94f9e2a38574a6fb03f4996536d8a8a46ba9aed1af17854d0e5e1935511125122986c885256623528f7c4ff23de12d2955c71317554aa601a803909694a7e02b84e2a4cb0efc5ab523f91124d5490ec4ff27b247be07e81229ccf0f542cb48dd8a8e15c246ac7330f3d23462aa9442919f154c9a148c78ab24aa2462c543261910562b08414917f1ccc9f348b986aa4aaa459c54526b922960c4926491430bb49f74899891a4a7a44bc55326d9064e2d58192912b154c9be40818ac20202449c187247d11360c3844c911f072c7334883853e47ba423c187243915ae2a9856a85a3060416843af87420eba1d6c3a1075906460bd8190832f05ec0cb44558aaa1152256c49b09591e862ab87a082b315640ac41518ab205420abc55902ad1e8e2ab87a28f3f155c3cf47a78aae1e9a22dc55508b511662aa845888a7155422944578aaa115a0cac17b0329063e0bd818e810f211c043480f908e203a3eec88f0fb91fce44787f28f8f22fc3e3485991a22162440c8d11171212e468884a90072344401487f91a2)))) (q (q (ReplayFast.packedGroup 6 0x152c2a1930f2691540627681070a96150c09892df0ff2476ca8093488e13152c38452a182a64a8425647098a061c22ae7d1cb17a955ee083816d2af6570eae1948f2b9d574e93b95d1a3865522ae7d47915e5523ead59276a3b304c48ec939b28660324a4755c3a8f229daabdc16d2b8655ec5fd941515e155ee276849b0a0655ec57987630a92472c2b88ae7090e2ba433683c9261955ee27681070262573c99f95490ff6472c9aa957aab9f4cfc53b55c389da041c0b695cf14ea2bc45fe877706ee1eb42678549239615c45e9846f090e01b4ae18bdcab9f140c9528a7915ea15248e5857117ae11bc243806d17c2570e1e4950ea6db4db4ae1955317c614fcae78be70ad2222443e95af288d573e5f195bd07862ec2335c7b90cd556e604e95b8ab9b00f4055536585464d92ae5c093003d5726039801e9127024c44952f1863e4bc2ae3c70d0ead57162d68792ab874db4ae0c543020e4c3c9bb55bf820e12b2adec70d26ed56be36f9376a9974a945f9536d825a56bca6595b515d64db45f355bb9136019c000536d97c629bc241955317d215142b4888910fa4db4396944727e621c49dc86df0bc62ec4537888926aa558c09380fd11221f6c4428b5906ea555c185828f059e45848b1831902860a0407055b98002214c1d754cb825a532cadbcbe317d2554c952957d17d5532e09692d717e2041c9528bf32aa61ccc3b194cb024d19ae3358878ab6721ec42455afab6656d409895af17c548ee318923aab6b041c96b8bf128f22fbaad9c12d2b662f8c9fe92a506e62faaad9c12d254a56b408392c517e556c609895afa70a4824442885eab5b04c499f837127fa2fc2ad5c7df2b53482443055a78a065022a7ad4f508b1566638683992b321e4aad2c6d70e45568e0d8820aab4304240935563863e558c095559f811a0852aced4df1109566e5ac87deab331afc3ab5597875214daacac6eb0e8d564e18f820aab230b041cc558f816e0542ac6c29b1d194b6e1b992daab170f2405a8458ab1314ec2b355878d061192ac2c3410f49560e33884568e131dac39b92810f560e449fa875d0f2e1c2437e85cf2acd56063058756aaff0a8c05880e2aafb1ccca0853738ec64dcaa83c06d2a0d55ee092806d17a94bc69788870aaf314dc1a280998c76026410a5577a366222443e945caaeb20cc98d9295169723845a5557386de0c5aab8c5b92adf00f40d7556d8e561d1aab5c57f04291836301860d0b2d4f363cb85b527164f343d755698b6a1c8aab3c62b0b2d55969459446aac701ac4385561aaae21c2aafc60d076e102aaaec777068512ce05984b308ad556e30a875ca53b1d8c94e555981660542aabc88926aa22145ac8127025603f4032830b04160b3c0d88318aaab0db48b1555389da13cc5f1555180d646baaa7c85310154db65378be917c601ac9b6554da26a12a47eb554b8d0e1a142cb5541aa821162aa4c13125bd551e0988152aa8b0f74271554382163fbaaa0c86b10020562a9fc7210dea042ca9ec3591fd954ee2a593ecaa7316bc8de95378b121c7aa9ac613092e104aa99c801119954c65a88568aa5f1b5438f552d811202aaa95c3d308c954a69d38790a6634cc41fa5527910e520694992c7290154960988148a86b194ca1a55238a661122a90c03f2a3f16ec1e2548da91a12b2a8cc3c50b6e1122a84c05b038153ae2f993f2a96b19648e448d187922342a41c6df28bf19643c9469189121a42451c87b11454f9e31f86aea5bb1dac8ffc7370f552f2639994849757182c2cb4a69860e47fc18744b38a2e0542096c12d096629a45d58bc90a96487624a8576975712cc0968baa979713ec9f34bc780aa08125e2c501092e15e25e0c3ab0dbe2d5a5dec4fb23a529a65e08bc517962ef4a8c8a6900da04b425992cb2a0e2f1a5e5c12d26ce12ca5e1d293028d2f06259812d17922eae2a48bab178213ec2ba4bab825a12cc9b38bbd14d201b45d59433178d2eae09692eb096729a45e192dd178248745d5847f096613f45de4bab978613cc534944311124d54a2f92dd17822eac90e84fd0a9e196424993d9076a53aa5d5cbc9178613cc534921d1796510c44493551756517e9c38bbc97572f0c5e4921d09e62f2c5d5521da5ba2f045e184f314d22f142419443111221f442e9355243a153ca418bc728be2f0c5e28a690906510c444935525ba2f042799514a9074b745e0921d14d22f0c5e2848328862224279870b263a2ef403694b4a6bb01b4a84521d94d22f0c5e2848317922eac5de806d0a7e4d725d5cbc32886222443e888725ba2f0498e86df1756511c5e34bab8dbe4b1c94992dd17822f0c29f921d0e26520c5d5551d85461aaa430c13110c12efe3088756896729a4259846f08fe11e45de8bbf0c26546e1da8e54aa3304b427984f917864b2c5e355178b9e1a329dad3b50959517e5de806d28bd545627e9513a7b203f409354b5a6aa52d2a80c6df09594e0e36d91aaa61b155c3999500979711bc534853d08fe11e45de8bbf27060f4c20e8bcb08ca1d8c334930d0ad15446229894b0f3d543e0598125297b4d54a5e4d599ab221daa86c4e102c9542e30883230ead0ff61e480b3297a21741fe4f538e5a04ac67f9346825b3d4c0bc84950259542627b812aa98b14c42255469807201e2430c0b102a1216ea629276825b) (q (ReplayFast.packedGroup 6 0xb629a0c1070a860c7c192960711a20e541c88fc509f205b409392f70fbe1f8436f86e924124a4c9a0934b16094d0618f83252c0e23441ca8391026205440a39341151255242a5956915154d060658fd69f8b05b47e28c2b24ee2c0c5438543020e1f7c3f0813124124a4c0a88147016603340658c23090e3f4a7e2c16d06fe0414a12854b2ad23f127eed3410fbd3f163b887950f2e1b7c2da87230dae589465f8b3106e23fa47ee835705ba0f8419f824b1f8958962a192f6ab871dc4ab5c6650f2d55a69c5876b0e761e54ab48796a84b0414ab58cbd16622acc2a2835902623f3ca1280d52c4955aeae1956aac4f0d647da56178db60b62a44c11f2911234618f83252c0e2344b0b96191855589609881470fd61fbc904935502a2033c0915623820e13b4b10c131263d587e9b484d1257d55061e4836d2a8154f6375953ca60754342ba84cf09a24c0a468d61b11a15436291852106f25434b0ec3790f59586eb039619820a3ef25a9c55516a548762a4921c91a32344b0bd6072c19584e61e85ed18351d262758749095958360838fbca19b1b7c9d048d1863e583461488d110fa13e486693f2ac1b23449aa831f178a3044b078a8091a30c7c3fd88d1219a30a41609613185e0e741ba954915f943362f6936718212346470831f064a23448668c2d2c1a30bcb0ac3770eee1eb426792beac1b1cb4b0650cd8ee2152c3ca9501219a41ca468c8e110ca1fec18f82c1178a3044b0996150a960e742bb95d306ea11bc5408c1d11a22bf2b0acc2f0e5a5834616561386ee1ddc3d6936b28422bf2b08c65b0f25583e27c9386ac1b1d8ca64560b8e564edab04c1092b85550605b9540ac0f0c7c08a550f8792543a961d2c3095958162688574abff1bac3748c269eef09bc13882691eed3bb677696052bfe43c411c8f02ac0b0864117822d1e0d57fe11082231e213bb6aff908f1dda089c84055ffabfe3bac1199086ac070864118822d220558061108225224557fe10e821b1de557f60788120a19b433430b85890e4557ee02095f98b7a06ba8cac66f2329507ea0f8126a63f4c7c0a955f780da46baa87c06d2a1d57162e985d109c54cd6a45831aa2af13cc65850cd8b5e5712824c221045a43da809d01320924cd48aa504985c20b9485d5013a19a455c8c85005a02641241709004a09716e412a81aea0274184809904aabe757cc59955f586e230baaf9c371198157c666a8371168957be71887831c6d21ce439927eabdb1bbc54455eb85764782af4c6eb16ab1d8c5aa87a0a68713e49a1526389f2498aaecc34323c20cfaaeac0050429570e2a095aca0270b74809500585d64012824d5c32091574e2478576ab870b9480455b7849a2092ab5ccbd168a2b1c276931f10c15596046956aaac7143428591c0a2af0b748ab55618576097aaa9c83511cd54062808574a9e3120ca2452638a7a1bacab2856887c304b438483e117ca498ca788a6f25fa2f3403684f702da2bacaec8beb238a5522a78cbe929e21394a0454f182da2bac09893bb176253c499f8beaa9e32bac53794f115d629bc1bb91cf0d06030c1b680b11f2553c6ad59562a4c72f949739262a9df1eb43d7873b286a4c1438bc7170f25498e5f28be914de2f8c29f95532b6e2f9c3968569277222245d893552ac64fe443882c111124d5443e93f3288e4fe42f186df2ac14766082812696bb4bf42a584950cb253bc972486d8cb21a421f0c12d07c205b438491d916ba4bf42a5810702da150c43695a72a022bc451d8ae700da125432c94f090db152c083816d0a86498c43695d496bb04b4ae195a7020e150cae98b5d15e1570eae195a72bd1570e08395c296bb2d7457955e997fa2bc453a8377239e1a0c06195e786da02c47d151d982da29cc57787f50dbe47649a58bf6a3b31fd436f813109da47649378bf5176a140c19093f5267e2fe2a65c76b25c947768ee93da87c30f843f394caabcb154432c84428237041c7f341158236001c08a55e386ea0e62a65c709299557863ef8b59117d507e9aa88892365498e57a876b25ee1b7c9e347e7820e150ca4192f687c31c24096941f2aa6532c3f38bf10aae1ccc93181070a8649dc24d87df0fc24d5443b91db11120f1c1598567075611bc1f08bd526db1414307840a8fcf554c9b6955325ae1f9aad6c6f525ed1f9e3b187e72b5a2ecc57695df864257761ba95b586de458aa65d2d717d9507ea0f812ca8f317540e0541fa83e56d2931d26317f5507e96b94caa71f04c4a0f536da4c62fbcabe8bfaa4c7041ca3c92c517e11c26096936d271e1c2493155db8e5651be1b9946eabb3152c4b7897125e31dac1bb95d88e13152c0b68aeb0e122f9c9788beb2a921fec43e9457a8ae4d22978c96f12e24bc43b583912bb34e2c3ca87970c9a16d45a747098a9605b45758a6f12de25c4a4e870917d6552439983710ff64a549aa88e50f4a4fb43368bb117b20414245812300da2f32931c16d15d6498c5f58131267e2fa2931cbe902da2bac53792a524c62f9aabdc00500f1498e27c81310e5a4eec5d8926325e30ddcaaa526389f24bc49319562a71f04b4abd936ca56b19b47a4486da71e1fd609884ed020e150c98b84ad10da21d490487f5256a0542abdd30f2af5575eaa4929511ca0dc4399946cabab041c2a18a7925ee1dac9d9530f820e) (ReplayFast.packedGroup 6 0xf7c4c780fb1aca358c18f8a83064a30cc39684f9038601a420a831b203a20cc0ee81eb03c61f748059069207e171c2cf82a32ca5105618f8a8300ce01a407d8001064a30cc27c872d131e0b5c09b84fd07be35946b18995094e06dc9ec83b501fa04448328127000600141d687df0182212443b844f07a10b5e27e8a8315fe21843fd93552a2503ee0b88395131e0c7c54183251866000424f856101f6000c16b8c1309fa0ef403a8415052a0a8c5d98c310336184c103961b106b49a40e04415931e0e5489742d780da20d461882d71d0200d401988d11fa10b5e14a8bb3033602a432e825e81f72a0c61980fb05ae1054609806d106a12246184835854617b4740820122551056541848d2c5630c216bc46f15061cb460f82d7082a03040078051022210942308493182511862aa872d09f20f24036960f19c64d1a20aca83002a02240498111082a1096a308498882b10540518bb30cba096a20acf131e120a541338bb31e7a1acc12d42d7950602d44cb8993237e3e0c7cb81111ea2050c75f813b02d6047c00f808d1ef6099c1308ddb063620d443540fb9506265c4c980fb237e044416b8c1f016a37347cf42d7a37e0b5c0b584150a660f6c23342d789be047c2338425003d03ee5418c330e5a13e44cb899302ba056c60e80b90176118400f8d1711c20b5c07d80fd024e1f7c5ac831b1c32304c03c806d1d0209b47524e1987a6119429887af2c96591216bcc330e5a13e424f82cf062e20cc930812b2c1e019460991cf05ae13f41e994230e7e17442094c1d9506307c60e8015011204446e691711fe2050c79c4c1d983e2a0c060800f00a204446e68ea300da30726edc459079230726e6c475183b518460944618ac21cb42308c1c9a2f4d5498d8127062e03f416780fa983b19a454184f9093e307461b854d0a6e1d843d388e126aa44bc8c980db0255307624f8777265d263e18f8001093e0db41b78aff186e158409d877706860d148e7961d09c21cec0b582d90126003c0608461265d263647292952a91262e1ba8afe91a33c4c0a1911a9137085431b86310d952166135901e8f7700ec01f84b48ecb178ca4544c18ed650d4a1b4419868a4e0c19f41418b5a081a09cc13702d2059c08f813881d300f482540019f8a234418f8001064a30cc61395c124aa30d2057c089018100067e2831f00020c94b20408788fe57da000d2d709e657047e2831f185a14f42b4831f1f8a1cb4ae08c2d131e262c4c684f30aa6070c4428889111621f49aa88b1267a511c9f98c110dc21b9c2f2812b024e008c04384170a1e21dc1e3804f000230741e887bb090a11943e188590cd201c432084832a3900060278023131e262c20c841b113603fc0004087863e3f14279898d1316263cae08c2d0e5a2214443888910fa4cf4a2386e10dce4fcc2f29355258e3044095812700464a4c4318b59112214f42a981c30eca21ec43c88590af61f0c3db808710ee013c3dd807108ee02bc07485190f0203fc3dc809d029503a696381410f1502be3bf869710ae115c07480af0f71021e18f8fc52b8230b44c7898b0a261444260849d010e1e2c32186970d421a8c5d88453057630742428dcc810f008c0a182d1062e0c64026828104ea021c3dc4765863e3f14ae08c2d258e14f42a987650c821e2c0a0814306b62ec415d8ddb1c5a345c353843b1c3105060a08856931b13cc96b9657111221f44c693f2acaf3f1418f95c1185a14f4b2ac4f30ad126362f1831f1f8a4b5c61482c12b8230b429e872d131a264427996551822124c2b49411111230bc9aa812b0d9e1b34032862b0caa19fc2078b4f0ee610fc3d68391208e3ba406a8a80acab3f1418f95c125ae30b429e84f30ad222249aa812b00da2a02951c7772545594e0ca96518bee593e41c880aac9b04c49f891b2ac97184c366564986ea04ec1a156478276059ab22cc310e5a48fc61b5643a4125082b0dc4d109be1042ae0c31f2c3623447e295c1184d586e7e28325063e586cb20d2d71855586eb0d963f8dbe4a2ea23928b10bd586e18f8fc525ae1cb4279963f10be22144448b5910fa4d5409580652c8230bc1ba93492c364e7ab20c74b0bc626344c8876b06f258743c987af099e1374a1a862b18522d3c99e85b708223042b1fc31f1f8a4b5cad88afca9170194a45563d8b1e1c8ab1dc2a3225148463999210826f04dc08e8164a5771bd495d548d8a765232b1cc2e1062d58deaa783aeac6b0dd40b35625823a4da2a5cc4f92972049aad6c1052c493f161928fc5020a23449628cb10a8656b4b1295af199158be2a8956aab730284adc561b859e55ca7e2cfc50722586ab03c5f700e255a63e4889ea6831ddc9b587ac9f8b0c7c192960711a23f149a0962f06b20f0c65985512ad158be0828feeaa7b0d5c7f753db85b20d0a9a0cfc52c0e0c9418f84f90dde150c08593b51ffe1ca49c587209f8b2344b0384f923b21f848ed93db020a4b147f9836f19692346b038325063e23441ca839102da3f149a0962f2a7a152c39681052c6954f639084f923b204143f091db27b654f45995635a69258ce36f93a4ac63196c3cb562f9f8a58b609884f9020a0db498f562b854644baa9ac5012a694d0618f88d1072205b49a08afd150221841929607072a3f143fd93552c1e472c608562981620a8c0705425827a))) (q (ReplayFast.packedGroup 6 0x3fc65088a1912ae17bc0d990e28e1315443844f1980020e62748d0a91d22071c87147099c5a3c642c880190cca08543844eefa74227ea452d3a113f91c26332876b0f2a1c2490f833e8e1319947168f1900160064055876b25ca157c7168f1907524e2c26a85370f2a0e942c88583225a1cf43d784450e123bbc452839b11a2121c346497989f2150c08392ae8e1338b478c938b0ed61e542c8801d0b061cf439d837f12f20cfc45282d907364d843844f318012005c0554f238b6e16ec3c94b6596ca17b45af4e5f9e46074c0e681d71cbd3c8e79181d5039239b278cc76b1ce241a2782cf051e3244a2791cff11cc13c6684d82391e413c1678290bb045e3cda782c22d04663bea77bcef7216a3cc411791209def3c1478c822d1ded3c1611c8233212939c62a8865f0f2d205643888151ce22fd2777ceef1e4643e411c8f049e4708841118f229ddf420c84f82271ddd509ea13908d1e1a08e48825427a256089c1108efaa25744ac85d5069a7161dac3d79427169d3bcea1b90691e0e08947795069845641a2a1bcf33216e088c8814ef99df2089c11c908a9df33c2c1108ef8a84f18ac31b81e90f2d4f660f48794a79f16e43c95383800a005408953478006003c089409182b6024405e512d859e1dac8969193a73e1e5a896c76b0f5e18ac16791931a2d446e0088013169d4246848911b217a08d4858511b845a08c48b95091a12244b411d911aa40f16e40d551938ed6464cab551f1863e46be15d8398a3270b3c9cf51718fb62242897c4870ae144ae79b8223220941ee2de81a8a0d73b541108ed0a0d308f48435067807a069a832c0010655412e07d832aa07f46b4a7447158a9e1c549038b56a057426c77d8237219540767749075045640e2805c1b321cd3fc60e7907a95cb13c42f78ae50ad13f460f881a69f3f14fc0989525279e1faa7cbd1ad0f7602aa79ec5b9035105362ed9508828b0514286814c9acb13c42b44c1f8a9e194c38a87908a13115c284856689bf1ebc3d8873d0ee50ffe2688b56823b137c08e811f1f3e119a1e8c50f10a903ee1ff80fb10be22249aa831f183e13cc1928a87025621f49f9872d07a2154c0008d6509fa3cf453e4d6587fe03ec18f8c1f064a2a1c42f888909e61cb46b28a3d07a200044c9854f15125434a088a8a983f0ffc07d885f11124d542798001064a0c7c962812b01fa307c7cb4fc581763e7e05c801e983f0ffc07d8d6500020c7c60f84f310be22249aa812b00da3a8c57c4c1f87fe03ec94586df258a03f40008c1f09a24cb260fd36907a30ffc07d8001064a0c7c1e88a87183e14fc96291af01fa3e5ea308e76931713cc23f806d28a923be9ab812a87a30e441ca83ff01f613cc00084a7063e070c945885f258a1b7c44480fd02e204ec43e93551c5a4fcc09585e300ca3e5c47783d115161ddc8e7898b29f60d1431b800f099e1cf45a781c1097216fc103489f913e17da7cbc3ff01f613cc42f888926aa583c94592c501fa0e44000831f1f2e1b7c396854d265a4d242678c1929f6504460d4f97911213cc9aa95149f0706140c182069ef7010425d4f3d87d23cf27b0c041008a12d2440c58b0b221a323e2c5cf0c2e15fc346441b83821cf42ed87b287a3008c39684f30aa614fc945885f01fe2214443888916b24acc43e81810e96166c7b088550746171c02783e900e21f0c3e287cb07a21ed44408839026a106c2fb885727ae1d9c37d4f618a22532279ecd7510a93ce639684f106e2558c789d59d0ad13c26b21888489831e5c26087949d7f0d7c9fe499390fa4d544c94ea589e211f4a2c933c9d4713f498e93d91d031b7c07e94b8830305f40c083189cb30d6c0a54d6582620db40a99209110a0ffc42f80fa9a2f0cfc1a1813f0429307e237848308fe11e461c8c171846184c27e951a87ff0c9418f8c1f02da0ffc8e58a871606305c73b84f72b5604aa1ffc001183e518c237816d0a8e13ec18f8d1701fa12d41d58d65147a502458083ff23962be26b2c1310002151c27d8d1701fa35949944e2d8312061c19f4e198a8e13ec25a8ddb886a518a6b2c6df284e511a464c7fd10ce1fec2ac8dda87ff13e42f6806d025623241ff4d178002307c0b68325063e345c34a946308de05b46b28a3d09f2338c3f291f32396121c57c91f115f601b49c64ddb81660f2442a8dcd8a1e115268bc4fb1aca345a5e1cbc30ff1359627c8d63a8ce049a68bd4091601338e27c8126983f2f2c0004c1d89f2541a4c9c4f91326511a4cac51508a5264e9ef8126889f13ec2a384150dae46ac227498f89f6151c1f3cb5707ce4ca24c5c7770f5a1cec16c834311a304ec0b8444f8e3e16ec25a4415a6522d5c07a83e7808604420f4c5210a460d120f1c3712b0a552207dc31f064a30cc27c8001150603ec0f48c1303c61f7ca8a42d781fa51820f4c0fb063e2a0c1928c3309f201b409587df03c74824430898a81f70c7c541832518661cb427c898f01f6358c6b281e3182601b40958e590fbe07ec0f4820110ee40fc80e9069079209b413583e7183e41ac7b0845d20cd078e07d898f063e2a0c1928c3309f2265c4c9800105ae078c09c8f6102d20ef403a961b1cb207f4067903e83c703ec18f8001064a30cc27c898f05ae04dc4cb899303c639640fd81e900ea01cc81f901d003e0984049902a83c7) (q (ReplayFast.packedGroup 6 0x25366c18ce103aa37921aec82305a1074e35f82cc8323070c6cc81c503a62e2a014c0291be60bcc2af8561032214a42938342832334c41be402980520a3c0c8835d129a2b540e28d2a95ab06440148dab129b070c0dd81b90baa01544a68d8f03ae33724a6c1c303a6074456a4029805233ea0f6ccd30cf23292014c55d0abe00a40f68ddf057e0e544a646478bb606ea0f6c0291bbe15742b0838f072a030c68f82871acd00a66ef855d0abe0afc3478deb2cba0b6c0f680290aba157c15f868f0c8e349c6a28d388c8f0b6c0f68029050e09fc6d981978726354a014c55d0abe0afc34782170486091c1228deb1b3237a468280290c4616940cb880b1152191a69ccd1f072634ba672c2d50db920de2ea81ba9007016c0dc41eda43e200c0f68e1284f7188c32241ed84f615742af8287106e0afc0f6483786de157c2b0883706c22c5a41bc55d0abe0d9c05b8c5c84f7200c41b827b04de09946d9427b9b9209ec6d64837900602b467295c1106e36941378d9e906f0a041358dc89007157c2b0837d0322200c69c8d51051e546c6c181c3038a07446d0883719c1354669c8dc31a930e4c6ae4d39900606441c783911aae35340e181c503a6074456a8d509a5301540dc48038a52149c4018df305e60d1a5c5ce25106e36aa401c24b10052b566778055037a1754712483780aa20762ea81bc90073834af783011be50d7640182592c8257041ae48038aba157cb2b91fd06bb0d744018d7b03a6369a401c1cd038a363a1aecd811ba607246cf419199f634a469c8ad506fe085c2ae855f1c1a064441b881d1716377a0c8ccfb1a72200c1bf821705b6064417c83051c6e0d7469c88030a52149c3c18d9b1c6106460c881431a91366e125834695ab15742b08ad52cb134e66948d9b19f615742b082bf0726030c69c8ad51a3d34e62ae855f0d1e15840618a651472296452f866f016e34da5c5c2b90d2a1a3c719855d0abe2e2a695cd7b04da3652401c1910136095c67d837f042e0b6c2ae855f243e34ac719868f2b821a54b219563100620646ef80cb057134ae90f82731bbd2e2e3388b8a9a5333ec0c8809b0332558415d831f04ae34a46958d391bb209cc7194e17819202926ecd61b1aad366e67d81910136366c0cc956105760c7c12b8d2919ca34ae0498d2a9b37157c2b08e131ae70dbc1b68ae095ab15742b080b501622b526a2c27d04f634da69ac321281934c61c88d789a5715742b0951d2b0a080a672cce51a5534a6b2b95c10409339667282711a5133966728dc89a5734dc707826f1bb133ee6738d78971719bc5c54ce78ab615840ba47f78ec61fda672c27304da34bca8e8da499b3079466bc0550bb606f20f6c68f1c6506466a281910aba15840f680cf2cb107b610b8d452cbe064416d9653004a063c40188191ae607b4032828f0aba157c2b08cd72b821a3cb208695040e0ae41bf8cd906fa384a66fc72b21c533662af856106d20d9c5704cd7acbe38ca0f6c28f03d90646b2f8d45051e35cc0c881ed84b259742ae855f03da47f466b8d2704c2349266bc2651b3507b66dc82651a6d0646b2f8d450322093468981ed19ad2c9eae08cfa83db15742af856123fa33ec1358cf1012656120c8d65f1a8a0a3cb298d73042e0b6c2ae855b04be02340c8880b100620e440c8cd919ce389c6728d3704de383c66f81ed0d2a1a8c3528e1f2cc2385a0f6c26b1b520a3c2ae8561057202c405a8ad503da1b1c5934cdf8abe15841bf837c99b302342ae85612b8234ac66f826b01863362695c6370aba157c34985c30d1e1a54ae0964119ca36ac13582691a6a34bc69885a50bee0f7c2af856106fa34acb31c31f00fd33962ae85612b0906460c88ce50b4a3802b30c4070931597eb2f8d4499cb05ec0c9818f03221ef4016859f0b4a3392b2fc55d0ac209ccb2c565d8aba1584061521f8aba1584b2c4e2b8b8a17da672cce51c3935166ef8d45048a346a6a2cddf1a8a384c2ae855f0ac2385415f8393018625346de827f1a7138562af856106f935166b985290a4e0d7c1a28d450abe15841b7836d06c22b8458b831f1b85351612382450abe15841b7836d06c22b84ab08b169a530a0c6cf951d050e34a2672cce51a8a38ac70a84b1243d596e2ae855f0d6a1a3ab2cc0c31a71595e2ae855f0d621a3ab29cd731b31592e3288596ac8b022405f55c18aba157cae056439af609ac6c055c18c6e5702b20c55d0abe18dc2e786929ae7586c6b9562b86be0d12b0dc55b0ac205c2afbc75d0eb217e498a558989ce5622ae0c5db0d25366e1358d9aab571f1c40d558580a202fa6b9c19919ea09241278d531aae099c6b98d5704ca098468f8d512ad7176c91355638052063aa8ec55d0ac2024c02d80c6aa3737946e181d31b05545618484b1060d544e01291a880c3018402d8466aa1b18c41239250aa131694a839213a4261912a83c0292351539603894c990a61f2a7ecd4c91fb20ba484e54c985be0b747e0548b816611e4a298158a8cf19e43d154598dae0b62a2ac5af0b9e18dc8de86ff0b2d50de27f854f0e162d5a340c68107b21192957c54d083a122432a83bf0885487e20285b100720f12896c273050a435a87cc4ef0ad5438e27783c908e219e42b594e51109438602d841aa1073c44847823d224541a60d9836f21c11c26384876b08d5) (ReplayFast.packedGroup 6 0x4d5471254cf8722418a44fc76b0f2d1f363e6889ea9770ddc8e754a7a6364dfaa45c29122512f1e5e3820ca8a70f542f0541b857e0e620d1c1a304bd505e6978199178f2f1c03c540d86ee0e6a9f1c0b1052a03829cac37707314e2626794faa6db16f438f52018abe1ddc9008344a68301540e0533d8afe58f2984c183060d4c0e0d0830ea58717b42f78a56a5730d3c3758788a5430da4a059486a47f0a84395866f06d2360a90fc003000a02f2903c0b106ce4e540ab51e787164f8c18b512f8e560dac897911da4124acc88e412983321cb443e931b0252511c8b2c31701fa1b7c167830ca2af049c98f87df0a324ae2897c83b070e13e446087df0e8e0bb467140398c1a140424583d30816104c01c95c8a23b0daca59851902a5438e27c874aa1b313e4a0d507fa12e380487a4fd19fa21bac3748c049fa330343778c649e3f0e9c25084e29d933c7c2548ec89f9f447489384a91f9d39ce8b78fe709524592416c051006601ea3dbc72b105915ee3db857a8e8b1d1425f874c82d3059c0b485232c09397e39d82d89c6f140424585729c6713342b94e318aae4acc43b8511296504a639684f90e8221f49aa931b1be604a418d85e300ca06c4103820b03320ca2713c23d2a112b963968ae49c4b13e49fc4e1f89f252ea70ac4ef2679384e27c94ce82ab0d9c0aa4d81864a3602697c31f1a5d383e399923e9c0b0dec9a04e01843258026fdc4f922ad37de19095989be713e49f94deb89fe53f224ec53f2a4903be24e80ee8f9b0e8c3e648b9826222e2258c5bb096137a62a4912e913300dc7e841938abe22620bdc17b03251b6636c858f0b121a3436d87b29bcb155c9c44d0989f634226ecc16d2605375e18295fa9b8f152ca4e4dbd89fa479a6dcc77126c136de16a93089b6719b44ca87a29b631cf439d8773260a1eba6d7c30f060e1b5c38e4313827615843b883129b5b01b4a534dab8e1a1e4a4d2cdab13221ba44d24dab8dde1bac5034da98dea4b0a6d2c8df258e1e126cac3a50752505a6c9c4fb0a8e2d5a6c4c68b08d9355e0f881aa911f19c433c8a2c83a3397c6ab888f20fe07447394d81858218441054d7d83163bcc11d8ef89af70cdc29b4d798ee21e5a6a2c5431a8935c62448d609acf11bc6b0c3a5075257926abce5f1d0e42540e390d89aa70e941d3936c9aa313fc25a4d45821604c49504d2f83320aec1064d1383320c22684c547096912c625883c4975718045d548c589da23123c6c2af1a111e1e3c3850b0f19342632186aa99eb02dc0588a6c99cf14fc78947f782621fda0c8d4490eea0562014ccf519ce0644689835f005215742ad8d451a5e34245ed8a7117e202cc3b181571002239ca334d49ab3a5122684c35f09e6345c6a48d090a1a14f4a458a769a1334242b44d4989e62f7c29e8f129a5f00a41af8d131a8a136c265940d1a5d35162ae855f0ab629e45f98be11a6f13cc059847928a6055a697c35f005215742ad8ebf17de2f6c538872b016634960ab8d239002239ca584d178a16146497f4d1386be00a42ae84db0abe156c2b084cb15ea2bb45748a3b09e611e46898af3281a2bc4395856b110a4acca584d1386be1d8c29e85671a132214959946699f72d6418c4cf5832e06441cc8b2699cf065c6734cef99de33d46d8822d1af933d610d8d7a99df371c6c082211b5906460c88b27063e065c0148ce710e106460cb81911b3233bc0e88dde8323065c0c88dde99e3359c678822d0476375a678cd81046a364a673cd991c1a08b46ef4b2799ce00a46c7812d032e355c6b08b27043608d46a98da11ae12c9e6ab8d61046633d24a6cdb7044237ea403c06501c9065e2948527100e58ac0cb894d164e352470a4b278aba1584593494d832e15742b0894d164f030c697494d871e38520cbc94d100e00a46788b2704fe36cc0cb8e1499e32534403965b1aa12c9e6dc8e0504ee089c11082291b52344c6ca8e2703b634e24a6c8071b1e00a40968b27071e2534719827f1b7933765ee867917f925362ae855f0d1e0b0435c8871129a337413b8dae929b351466b894c99bb36ac2ae855f0bb63372593c807164e36ca66ec1bd0d26000c6984b278052363c096855d0abe09fc13b8e0f1b4a1a3c1608646900f363c01482db0a4e35e467d8b272a1a18c4b2d8d17042a0b540068005003202346788cdd1b1237dc6978e0f1a1208e41428da5038206e42be81c30582199cab1877d100d33765938e0d1af23794014965b0c62149c68b82d5042a001400c8cf1011a337468d4cf18b7237640f981aa964f3834718965d1bd23794014823f04762c9c6918cf1243249ac69282831a6d2c9e14382811bd649ac5934deb9b2a48646d44de99af2384a6f2c02906da157c2b0836f15e93766318818709b2136c90c85b90bc2165a6bcc55f0ac235e41c9837c9b9302c405a8b2a9b8738c4706823b1b3135366b08d71047635326d3c189030e0d1a6d0c08d2b6d367e36e85969b3718f42cb4d8f86fe33ea6c3c5870429360e1c592830f49233e467838a9af708646c34d679c02371c1188d869aa338346de82291c6135166d08de50392360a69cc03d240d34c62bf81aa9a5716cc693c03d0355347e36882d09a0b003410a4ce18ebe202a66ec2391b312e2e6ef8d1b043a36f23e7c5b3171502963e780a4971707e456ac0370355))))) (q (q (q (ReplayFast.packedGroup 6 0x4a565a892952caa14340a951c18e664702ba9c6430f155d4627f932cae7f5b14b9f574f8b76110ab66c77b0cfa5b32ba6c01300320e9c05e8466ae9702cc0ab574986420e62b66c55d083a1224b66947aae8b181cba2574783320c1aba2c5fb0b2d565e2509596ae87089c87b57418cba1122b9fd1b30ad62ad42418cb8900f026c4035677acee2212b9dd73b151a120c625573d8bb21a326dacdf9044236d2b9dc47f08fa2a52b9cc6590926110ab9bc4a30e454c260c49308ae6b107423457338cca1e62b98c64323195cbe20e848908915cb6309840aa55f127c2ae841d09121a0495753ab8aba4eaa1e0c3c109695cae8b0916d045243fab94c55d083a122434086910caa192c96a54fda9fa2222b93c2bf27295c9607d9590ae4702dc5565721a8c24c74b6bc0fd2c655146278970708fa2224b6b9450913b17dc1d7884b90962272b8fc41d090a54aab8ec41d0d0e4b52b8dc06d01c55ade2ae868125a956a6ad48884a55f4abcb5b52d58b2e18d496a57198ffa482443388850a11561e20e84892b0d5c5e2498412ae2b10740c953f1826214fc9f88566ae270f6427151dda3ba46cab88d5c50c314f1639693c4ae1f1dc49d9928a8037002400d8110ae1b264c5a5570b81fa0c5260fc76b183e36c2b84c855111136c66d887acadff089481455338e5a54cab58c3c90a22131a969d2d32dfe0e1aa7fd29b237b5a8c8de87908963010c258511d89ea1564395836b223a5ac446087df0a261464a7f874aae0f11f42b554ffa4da52cc1f494feaa671984a99935e91b71cac46d48798082069a1d9c87910a20ecab58c4f50ab21cac88e836b238223043ef81530a221d2c93696b10ff55c16b608c36ae070a140ac57019cba40540e39020adff20f494993e0adfb0ca482a56fb8e324d8ab7cd291099e4e2ab7bc6df26c55bd60988105263d5bce34e87a4ade302b48e853af8e324ebab68c1312d850d2e1a596d0addf0d9c98f53c78ed64f1ab76c5210f595bae1b98158add31eac6db9304a78b0db49e2482f86da20bc9c256e78076044ab72d46106064c72b71c6df09715b862c38666adbf23849cec87d0e854ac6a4392b12739164e2c98666adbb19c414651c5a38a05426d4c5411b514bfe29e92feadb7014400f54eb89ea53aa719c6691c655466a8c8444ad370a7c1508ac2825304a4098969b2d970d8c9cb569b82625afcb65837f051e0d9c90e96db2d360a84b6e569bad36054ab6ecbf706a24a22b6dc2a105322e829ffc03502254f06414875f0df521ee43d88b682534ffcb5f83632d9604c49448661272e0d443fd828f17e20d8c1bf8129278134c601e808d049234c410a53ffa7fe2252b55d6ab02b15b6623f80e4877f0efc25d56d781fa4d0ab6ac549092a15ca3dfc6710f7d5b4e051814aada30ab41c652efa5de054a28fc8ab0d06123c28f852108ca13743d556cf89e25b129cec54127395b362698536ad975b04b5f9207151138ce2a484871c6651ea467c2a1119d5b262438572ad8f0efc6c9552f8e4214c4290952f077e16d422156c58a7a15a23dfc6ad0f7e1162b61c36705424e5a9e9d3d311991d362f684f510fa1d34262935e82ab04c40aa56a586c65a92b60c34d25115afe1aa9288ac7b17b4b1e55ffad7e57fc61a56bf85b657fc3778cb2ad7b122c2b856bb85260e128fcd1f90e8d5ae615b838cad6f18d429b52a1853e4a826d2c6e91b495ad62f68df2a6c713ec9b156b38a020f4c245840c917b0e9c45e56b187d22152b40c6eb2d015abe3e980e0ad274e9cb494bc181621f646d6474d90fa21743a68bc107e95ab641f838aa9c313e4395836b29c15aae90580e091571a0c24795d3115615c2b54d3050f5536a60848da8ad4f086485d56a5856e4e5ab51c5ad0c2d5a86150829317d95a7e14c82a1172d4f065cd872d27815a7618785b51b5d5a6e09487fa8f671cf43d9569986e6521ab4bc8e5252a551a903c29f240d4d6e98f815305be4d6ab4ac72d09f220ec41f8b5910fa4d5418b944705ce049ab49c7970f2a1c0c32755378afa54dab48d15f05d242b2b47cfd9214a453c1718fe2ad1b160c2ca871ead1749a40de56898b06162c30c473f8b16165439f8f1ead0f160c2c58616ad0b571430b56838406490c10656818dd230ba6c4c58b074e16441d48d88a76b13ac9da567f811259f602880bcacf70004b3cc2bb073d59de95987a4aceb1acc3d5567380fe39729f2d3e501c559c617f966f808206b2a70c7471182482495994e102a5436603590d8acdb101c30f5157a2ae59ae07e951aacd30104adb5667811202f2b32cbc700e60832369c6d30e3e15f439f5661837206ec02f9268acbf462c8a3822d219159763b883471b421e5ab2dc8c12cb34acc7075653871e41b2b21c22d21954e261bb93890ae9590603585ef1c2558f62f78b7aac570664ab0561b8d2a17bc5b2560581ea0bd416c560181ea0d0a9cec4eb27390f5e1eb8073082157ee2bf858f0e3d57be02880769b4b1d8c6d255e98afe163c38e55e58b7a093c6935341840a4d041064da59b4a521aae4c4cb0a6d4db636b936cab830f5c20955b78b7206baaccc37122ad56161088344aac716f40d655258e5657a2a8ece25171915ee18b831b05a217342bd4b4b8ff62d2aa8dc72d10fa4c6ca2383170dbe0b3c1855509a20a43dc116908ca9fb) (q (ReplayFast.packedGroup 6 0x55c548872b29661e9428c876120324e04522501996b24824b81979e88ab4584894838f22e9055e80c8157156e4c1c5588455110a4acc95b876125c9115622a885f155d4c1e22a8157156e2abc553c85f119f59644424157a0321154557815715622a9c559928106be4c1c52284f3119d4c1e80c8aa7156648a61bd9280954f055c558930708aa2abc27891530ad1055e80c930708aa2abc47d88f902ae1cdca1a8ab309e215a4444887d275a4dea0abd0190ed64c1c22a8aaf289e1eb4553835f2e7e2acc2788569110a48240ab9228ae7f406447d88f9278d4f3632d8daaa60f115429f8aaea033406455b8ab508aa2abc98383690a7a13cc9798568a60f0d5455a5019a0322ac422a8aaf09e6454cb9f52ef86ce4bba80cd019148a5d9c5598455155e225444888452fa62ad280cc45506fe053c80c8ab3223b05d4094501988aa053c1bf974f0d06030c55380b702ea3d9a54fd4151489115622a8ab52f965afc5224455af96291422a96d1156122aebd0854b0ee24f3222ad7cb148a4bf454f8455156e22ac965911d156522aebe59019148911562a597cb148a23ec47c88ab154e0d9c05b8455156621ae9838dc688ab4bf454f854b11562a9c1e497cb148a156427a872d10d6115428b850f2f25115697e8a9f0a9622ac55383c92f96291422a846f203215da435c55910ca21ac42a88012f295f2ebe88ab52f962d7455857d386aa4d32be8d7cb15624d4455b97cda812133c44157cbaf962acc39697cd26be472c54f57cfa942165abe6d0a111995cd62439734af975f2c55a83552ece2adcbe58ab50ec64b42be5d767156e152c9f68a812f930414be3c34d2f8b1cccbe1c36525a55d9e39b8882a60f1dac39b9675260e1e42ba7c7370f5548a64418a44a2a72244850c8452621427ebd28884a0a71e543ab87590ba24e9a822d18d217608948824b5d892a19642a587970f262d74298974ea077152c32d8d78a0330dfc80bc14f02dd401e32a85969fbf1c447edc5ad0ead3ece05380a9003d3d768278f5d2076086c11a82331f653d767ae90070476088411c8fb3a0a6409c6d08ed89ebb3d7476c8227028608fc8138fb320a618c40208dd70b7206ac16093770ccd3d7601e8fdb0356076c80c952d23ca3d7413b90269fb715fc2dc9053045208fc813959f1db13f1e21f84ba9b371284251852b0a5a366a7dfd76700de01ac54f4f5b8b620f1277cc3ed075d1be625483b124521be242cc1bf037a017c27142ef826220ba176c4052f850ba60b1837c85c70b8c82288591ec90b8e1718273050a405a171cf5b04da3d5a16fc00d000a01ea16ec2df05c60ba417582dd1fbd0b7e17782df21720b9c84f42df85be0bb485042ef9f7e3f0c1708fc685d30b8c7ed82e51fd90b8e17782e905c6454a779c00d000a01da775cef31df208fc1148eea8b53102403f41958b520bbc0168194918f0dac4634157816e055abe1c5b10c3959ce0369672ad5f0de438450a3816612ccb574fe186d65dac14f93ca9f935f0c7f08fc905be428a7f0c2e905ba3f82be1d0bb1fde0b8c8aa57c19d420fbc8be57bf87aa104217ec2fd23555ef600780150181468e34e86a323455eee33697a4af7304c4bdbc72d105d5ed62789492832304c40c857b3a2e20382bd8d29926c55ebe1bd813b29f6473c27094bf02d55eb601b961b8b6606b25b2d61b16ca17cc60a57ab8522434ab37c3052cdd5ea60258021019201c28afc05100f2420e00280c0a057420c815515182761ddc99994bf0689438620d90e1023e05aa856d15122be0b7485657a786d64bbe098835525dd5e9643192b329c55bde07e96f687b7119423483db01791c7e3928d510e3d5e8e1809562a1075e8c841822d045e3cca841d7a31e3608e484157a3847608f41188f10aa8b49a4aa257a18ed64c4abcfc73306355e7608288c69cab121472a579b8a9e1dac3c840f381e60442bccc49f09461c92bcbc36928d936b62408dacae3711fcb8d531186c24c42825d04b0651538e22c8457098a538abcac51302b15e4e06281589b0719e41b4829f1b055e4644292b3112221145ac872b06ca0c6c3d2826d07151eae3bb87aaaf1f0fbc1d7578d849656dabc5d73b189212046344fc19fc63f941758fc0af13153c3859348af0f0d949c892cca7ab0adc9ea94f0af0b18c492857838a7e15a2bc0c107118d5dfe1b5977ea78f4c1c9e3577fa412055a259c863241212cab8cc7fd2e32219c25e8458aefb14f4a2440118022005c05e52658e1e49925e0cbc10ff9499627f9264a0cb41941944ff1ad123fc27a9c4f91ea53e5e24f8f96a8ab061ca2a48c988ea232298bc4ed262d4b8e71692e2aef71c2c98e577980ca5dde30a8410ae3b1b5c39252ab899a4aaab66c55f2e3916ee20e87711b4e196424496cd2e521e642dd96b6a1f311fc87c57758cba124c224577387aa102abb8c51310ed5dbe32a86ceaedb01b4754576ba4124b6abb4c7390eb91dd6430877528915d9e52d806d16f55d9602081ae877f57e41df81aeaec70ea41d2844aaec31d8c3c5575f8c220832760cec101aa3e1aa4fc373293d5d76a4d8cd4970329840368b80aeb7129425182d8aeb321ec37b4db38f4a13146d943278e6e4fd43aa8611064d527e3b19467a8ce239405b949eaeaf0194a1545098cf211e42845303863e4c0abaac4832aa1) (ReplayFast.packedGroup 6 0x355e01b8d56b02b1d5439a82d8b027604c80082392051604e1138223201160462c78724b01f07bc3ab580d9dd2411c10e903885630ac41c5580b81463ca2b52c1312d4960261c59807907e60169aa935ca5331d8494c54e39002239c3fe8867016619b4a7152cfae7e0d0496755bb80b60302034c0692b753dee0228f7ab0070d8cb115801a912138aabfd76b0fa655faac4c3c908ea116284fc679213e5622bffc013003203025aac6e90e562d52bfed3e10f415c4614a9710ad770d44b5d57fb8a9e127c38597f9a86e5fde9198790afeb0decb7c57f386d64ff2b3bd67710bd5fc639b94faafdf09a487457ed827614dabf5c32127e95fa607e97daa57b150cadf48d7a57a146446b57e7820a5f9c0a287ef25264d5441e812301b60e32bf3c0d901ae5f961c697e3a7ba048abf0c51902955f7e1aa838caf4b13dc38997db16ae03f41d597a4ad7b151c27d96bcafbb0d6c79257db8e265d42becc549090e1112bebc543020e051ab81c6152e055f569a394ccafa305b48e957cb88ea52aabd2c7e902455e562a3849f2d8e5cd49d591e90bb218d2bc9c54f0a6d570e2a895c2af1f02d4bd2575382620dac1aa814b0fd64824aa3573f81625baab9ec33f068a04f4a2c4e598146396255ac19915695c4605180e48103020400f56d980da5b62b56d3552d595c0e2828412acdf1174347471f8b7a59bc19f81e905f61b5c911871eade716ccb8856ed8e6e5bb48f556e18b3a5e3ab64c13b0eee0dec1a256a9826202cc8e256979d62467c1f79198ad231cac3d247b38376191c3d956358a9a0ed42214559a31e441413c90e887a31ff443387fb0ab20f2405b83d108b556161b99697259d4ed6395940715d6150c08392d7276a2bb436f934aa80f56145768db9280d5616ac28bcaabdb1c64a318d932b6b10cc3c955858ee22adc57a873306fe0f842a793610f2a2b8c36f870b020a4e94578552b8e1a542a979d2f310bd549695996f2a8af153c9a4540787862b8a9d9d35523b11ede23d87b6a6070d941c5883b25664b34981940127662bc4399883d25264adc28c940715c61c344218b512696217c5765407869a2acc969940715d54ece1b2838b10764acc95b8761259a4c0ca00883f10fa2d34576854b247e2bbc97e8ae709ea4ecc9bd544f81fa4d8a981d40115e54b6698192d8a86b06240c383488f7f02d43df5411952e0a8c63853d1853e2b02153c2a716e60abc52a42a7854e0aa454a538da6062c0a96cd2d91609025604a80c0a62f1e0c3575303a6062d1437a8b30a6071bac3778b32a5b31ba457e51a58dea2e928b7c57d2dc1455eaf494a4a16f469485b88fa9fa33f4463b8c630dea302a86cc4e30c665cf285bc6e92bd9423e2f790d8a10f0f242aa84f70936041c2a19317024a1b7c3ef87e510ee47cc394938d0bc61d52700d0872c0638048785087a11e42dc10f9086a29f13b4098810b263d427627f854f20a540662a891ac9f8301fcb8048a19f822284b4842eb85d64272170c2e121590b9685282e5229d38460f9936e956f0ddc3844ab5857634bc102805508351c5e00f92452b09194e32987168cfb19f4a954ab38a864f42259c47b09652ac62a8866523912abe1a6853f24f92a4601a81fb2bdd2a062d2823d2a0d296e0b69634948b1f049ae486b8a9621aa3cdc76b0a965e843cb879b0e0a50d4b5448fb82ae2a444678ab311562a0447c8ab706ee1c2447d48f991562a044678ab311f623e42a58aaf11560f0c54048fb956a1c843758359232123e64558a81119e2acc83288f9156223ec55a87210dd645ba47dc8cf156613e49a486df2cb64dea47cc8cf11562a0455984f906de549455a877125b122ae47c8ab5119e2acc0ab8a9111560ddc55b835f2032230444294470dbe4d2429c854b2caa2aba47cc157152222ac1bb8ab7119e2acc1ba8a4506be13e4b4c88e1263622fc52d800122ad22ae0ab8a9111560e6c1ce8001032e296c0d988f9148a0db447d8ab72546133c70848fb919e2acc0ab8a9111560e6c0008a5b073a065c47c93c5148923e652d81b302ae2a4409d81651c0a134455b836f1c2122ae0ab8a9126062abc0b68a450262504455b92a30e5222ac4178a5a9157504455b88f911f6055c5489303155e22ac55a816d148a00048f8839914de0a3c1b6835b08a950460ab8a9126062abc0b68a45119e2acc39583712a921fec400887d2636239c18b9487059e2ad49cf9456a607158c4689303156e217c4428b59282222fc52d541182ae2a4400095b4a607233c55984f902ae2a4447d88f90eee4a8ca5d870906860d143948ab5059e18dcb678b4f110a22245ac887d26aa37cca238ce312ce1b7c07e930314b54f16aba93c4a7031524b6452bf8a8a0d6cba948cf953e2abc279815715224a9455b8733257e2a0419088cf0eae1c34a088ab4919f055c54892bf15020c844678ab10c1e18442fc81bb1f7e01fca1e8a5a919f2a7c557853f09e6055c54892a5156e233c2b453078e4a1d6a95fca9f07862aba7f4c1151fdd2a7e95f8a81153e2ad42a58fe906ae570c5374fe982ae2a4495f8a8125d6041408a816d148a4a9455b83711fd20e447f14a9f82ae2a4454f92eaa57f140c95f88f911f6055c5488fdf156a2a7e9528ab702da2a7a7efc5030642152c6d5870d1fbe414a708ce112cc243aa80cd2b316b2))) (q (ReplayFast.packedGroup 6 0x46f4a26907317e2610c096939305923d9c82380b1054229ca5f8d291099e152c2bb876b2cea1e5a5f4c76b29fd2f7e082834d2fc92f561a697e6917b104c20783b9117926561e484730cda2654a6948cba6be232c930935c879704141e54bd38aee518cbcd43cb8e560f2a5dcc37f02dd2bce95e94950b4e5d6253bd1cb17a529169da8af092f759bc83b43cb869a4b4a158c2b107951ffe000905487970f2c57942b187960ac43ff8bfa87970f2c5dc897b17e20ac4522812d06523f82522c97b17e20ac45fd872d07962ee4a6e8be912fb05b45e5497b87960f0c5dc487b8e5a37cca32926c879721ec5fd83cb17e213cc53b853f10be221c44491db26aa60dc438832312f62fa408394952b7e4dd409283ab0dbe5d5c5ea497b90f62fec1e58bf114ee217c444935509fe1c4c4bd8bd526fa4dd24bdc3cb17e2217c43d8bfb0e2629dc4449355306e21c419193ee90f70f2c5f88a7713162f544bd83cb25ae2fc21e5ca7705b64754096887b107e0f2c9888bf687970b6c53b91d5025a0ac45fd887b11c213e439683cb24de2f7c4be84c7148a2f525efc5570aaa2ffc28f8bdea4df144495b982517fd25f61588bfb09f21cb44be87df10ee126cc108be892fb49dc4bdcea317d121ee1588bfb26aa4d7493b8bd517d214042f5c54713250f2e53b82b117f613e41e383cb11c24d549ae8e2502562f5443880652a690f2e16d8a7723aa04b41e594d717a90f2e1588bfb09f225f44bd935d00da0f241e587e11c26387c5ef91db0bd60f8c43d851f17fd21ee95b850b0ece1da4a4a887b0df547561588bfb0e5a05b4535941d24dd3f9e8ea81449fc30d348b04af395e656c45f847ff9fce2ffc3958a7709f22bcc7f087ff17e13f867f38bff14ee2bcc7f0940d89f6151cb864fe7afaa04b453b8af31fce2ee4b3b940d254652ec1f091cb099e151ca318bd5132611bc60e88652b162fdab3bca7715e62fc40b8967717d256a48d94fe7afaa2bcc7f383c317e13f9e0968a7725461ca4a6e8be9020a3f9ca3157d595e6481c53b567794ee2bcc5e58bf109f255fe05894929fc32bcc7f083e114d601b490e8bf7090255faa06ca6b07be481c096940d063e59caae7c7df26b94cee1b2873310be59dc442889116b2211499d42b1ab9e0ac2ba5c5031bd1573e975816d15e65e6c53b946330963f9eae7846f09ee543c2438bde856304b4c2782b130963f9c2818a770a92472c6f4857117aa2f7c237806d07925e94bea8e968563613c1918871309a4d5441f974b056229dac27cbb9069a140cc26935514ee20fcb5c940917ed6136c25812314ee01b4ae7584b81fa04140838bb917d2612638993629b674acc431866d08f636caba5c35f2fe22ffcba5837315e55d2e1af97f117fe4bac0b6836902594c0e098834d250d2f4657782b726052eb6a71974a94d74d9c535921d17a129ae9b38bad025a29ac15b86950592411ac23c72b1b052eb69b38bacafd703ec43856d58cde53529b8c1151f792eb65358bad23a613ec5e681071f7a4d1ca6681151cba0b6c035926f90e203ec82a4bad94d62f549b88ae7175a2f2c5e64bad826213b43fa926f0dbe1ba45d68bd30a065fac99f8bd6a6e32f546ec8bd717962f3408393712daa2f446f292eb17a561169b891d2abb704c4aed540782da501c57954f5879219b405994f52ab15e6e0b7837f07c14dd627b9374a97b02cc23a83c9297a4d728e1d1c326b90566058979b02b14a6e7b095f8a37b1dac94d854b23a65404267944d0d6e46f21fec06d07f9610e5778af10bda2b9a9dec543277955166f480c2a45f48bcaa25279a8c6364c2d88401092a186a24ec131093a49e40a9486d8aa221b217ec6d705f94c869908124b0831db49205505806a5412bcdd20b1b59562e33486832b162f7abb7d32124ed3c7e38c979a8c0f181cbb74121802600740908f1ea54f13fc3ae445980da0f2405a847501c64a9c22c583f86da5e72c1ed0d31f0209dc878583b8abe191cb30852d23fd60e627991d8b06f13cc9fc52af8a9a4abaa57d4370e16153c79194aeaf3b15141ac979cb06b06ec32385dd0f6160ce0dd88030372162c0018138b06316bc38e85890c3960be1c88708b0570414c15540786fe0f840b694069ef741ec7bd81a6b05b1254a3157818a865e02c15c107176160a60369086b04f04c49dd5825af5e5b22c11c16f17954f9603693e526b913062a7876b0981608624b9462b03f1bfc98256ff80020e445e550318c561ad4a5243db87b6030a812d4c70155394e2a684ba909f20e42fb42df85be08a483142dfadfe18fc10b900105be0f7c729902d204e4074814803d046a408c0f7884f034e0bfc7d8484f805e213a1d8c02f0761394e81396ff2002085c90a81ef303d0b7eb7f9001303e0b7c0f7902685bf5bfc800863f042e0b7c8188d2b20390b7eb7f9001042e0b7c02081a705fe409a16fc2df1ca65bfc8008217242a40b41f78027303e18fc7d8884f203922ee2a68f7a909f485481685a3007a57940d3903705b612a41d8884f117640a43c186fb0da2409c1799024adc3009cb7042df85be607e811823520510b7eb7f9001042e00dc31f81f105be4072c0ec05300ed606e03c8d1f801a02aa16fc2df015503ae0758d1eb03340048088229201141be254906eb02f605cb7fc23b2dfd605e819822120bd) (q (ReplayFast.packedGroup 6 0x282c3748a36ab2f27f43748a2aab171ba44f35089a20243cc1169088a9ff19c47b2546588f211dc4824497874a002c1d380130a02519424b94feaab7066410355358a020e941d3849108161034b4481ff223d54a6a948b56aa670e94005801d1a12364ca94c719022151fea3f91d2aa4f4414894821f231953fe03b840ca9a7124c32e9634a95f1ba44dd547f899e2204a2654799a12375c6c954138f124b1ca095465874a0e9c28084972e59507e1d2800b075200642a494092396125427d951908861974055540780da501c28289aca80f0e941d3806500da5ddc4d6495180da01ac4a853cf8a0a0c94aad53878a0a0e9400583a725da183c192981d08214b761d280fd020e484450552cb88e223d2775c88125b935f66be8eea85d742b417582e4a4eb14fc2a28543136527dec1489ac93eb569c51649f3861a25d40cc895693e30e945059437146d26ce1d289b293df19b47dd49b3943e50dc4fd4989874a002c00e8d091b2623de3898110918f27c42ad88c713ee23dc4f98503125b1cdc8ee48f791ee24b446389f713e21ddc4ec854b0a8e4b2c4fa48f789f223dc4d989f106c649d4b1048c793e24f3c3ef88c713e649d467148c7a80e24b44f8938713ea152c47b89b3074a50dc4f793ed13120d340858543118d501e4f8938713ea4fd62a593eea79f27c49c389f50a964f3c49693ef8ee227629e7d20911ee26cc9e5c36b2a8d4e1e47b935113650d3e276834f1b514c6644292b3259927c64f8931913e223dc4d989f526fb0d549abc36125e54c661d292d707864b144f7898901fa153ca3f521189fe1c4c25c51dd910604825ffc365242127662b0813b2b2d23de5ff89f311ee27d44ec89892632152c2a789f123ba27ba98ccbff11ee27d44ec931913e20f0c4c453198ee20e940058595003a160c3ca81111a121c8a4ecc9d913de4c648669356a63327644f788f713ea152c98c535791ee4d244fa5319a5ae27c24ecc8f713ea0e942a787190976364c07e92c513e123de9c3888926aa21f498c89f126ae27bc9be86df279613f44ec898b11ed4f2e1d28bff13e612e49dac0fd19c54e1e5ff89f3263222544f8537d97fe27cc98c89f109e24dea9abcbff13e64c64abb89f0a63349d45ff89f3074a1cb498c96331b254c665ff89f3259749544f7526f83f25eb25ffcbff13de4c644f8850325962624b0489f52fa224b4952926f229d4c665ff92cb131227bc2738109283d4bc6c0b9818a5970c845ff89ef00160074089811a97ff0e94a1b84ff13ea2ffc19087131b264fd44f889f7258313ccabe4bffa58227c41d2943713ea13fc5ff52c1874a002c00e81111a112ffe29e8989074a002c00e81112dc62ffa3fbc3730fed49d61d280fd020e34244f7526f86e227da901cac5168602cc65351d5af66159a8c9c771232546f68b8971aa14319c462e508389f2609a3f6c7ed02893f862a78b5699bb488498c43b18b360fbc1d84bff86b2217c082952697f70e641cf81612cf92fde1218d5697eb07d4bd14be986ee36c25f2c00321052f6667193571ac92f4e53b83a5286d2ee6336907694ef13fca574a6f86024f3c0d5488da80622324bfc321073d25deaec82150b1e0b6236cc6d905b125b6b2d942e92d3080ca3c820c8fff07049014791a582217a38ace0f2142239a1e5c7ff05621c54c22812d0f221c544b497f512da0f2c53c496d92da46e426891d292db29ac1af896c92d304b4bfa8a7514d64d743ef92b30a9621a45fe896906ca1e94ae98cdc8e2b1e440b6812d12ee1c549878be68e2b1dc42a5855b093e13ec38a8db912fe2edc4348bfd069a0414be1497792ee29bc9a586df2742387c03691cb179929be09d87710a96156c24f94630a6e10a43cb497f8276565c1bd88830f5e50d43198b4e92ef1e440b6812d14ea0f2cc128a7887970d941e58a671b724d2c86688fa92df20fc988496d853e60224b4cbf517fa0adc476c365301121a6399872d17f91e468e592cb02da21a41449437074a1c2c09685031b8e152c4b4832324ea2efc6f4879112fe25dc4768bd112d925a6a1b84b70086156c079886b8ee25fea434d2cb02da21a4144886b22320c8cc1581151fad21ae9658dc702da04b44b48a6f12e225bc5e682b709ee4d745f287df0f8221ac24792b317d62f642ab87332d624ada4b4d2cb02da04b42a5927726aa20fc14f922927da29e45338365275121a6965816d0a0650241644791a86e1c2c932879108661804a944791a86e1c2c93284330eaa21a43c847ff85621ffc5f48bb906fe0f8427d854b12d229dc5e98a7494ef5c3455b8a7892d30dfc1f084fb0a9625a45fb8a7717ea5c3455b8bf897ef0dfcc1683e097a70dfcbc483e092d30dfc1f0896914ef152c5e9837f07c225aea1b870b2b6925a627d8de912d22f74a5e8a7692d313ec2a591cb183a5c344b5896925e22f5a5f8c70b0f292ee60968bb90ffd2fa63ff940702dd2f4615b83651b664f2a5e0d1cb15cd29161648f2091f34accbcb4815978221823ffc2b117a2152c5e58a6b07be4b2c90e87ff17ee29145e594df0fbe205493b88f8902b29ac15891d309ca537c3ef93868fff2fa483987ff10292f4653592cb025a2fc490e8bd117ee2fec53a953314e52feea6f95ce97ef2ff453c8c1d17f12f4657a8bd114752fc653583df2596152c9488577099e) (ReplayFast.packedGroup 6 0x24a20a8c151128e54cc987892e82a3054449383a5001600740ab8d091b2604441aa830322c1055e0a88927125e04641aa86e909d61df42ca87410b061c7400c858b00264dec4668845018e07047d7836121de09ac1c2415182a224bc0ab9533128d055e0a8892f09f650240a8892f02321514463893d0e86055c4a447438b22162c34694ba82af13e41d28d930dbe151c1d4872b0ec64f5c46f88e1258e21f43c287430c7e17b42218491125105460ab8151128d055ea0f893d094e04643a088c70016164400e858b156e044c8e586892ba5054692a811982ae04640a888cf118e16442c595a7134e1a244a495a7127a19b4005801d131237dc497411982a2233c281855b023227c4516892d13ad28b60a892a513e2233c0ab88c70016007400c8013017e244c4c480b32922044c7aa49f1919e15244f8495192a223aa4fac0b71ec927c60a888cf0a06231c2b8898908de27c454f81312b4e472c4fe94f513b527c646781510026055c00c80bf118e041c005801d1312044c05b8f549367156c1d484a10a9653ca4d3c1510b22162c39b868d0f55046646380b70032055c00980c706c60dfc46781510b22162c330880111ce046496689a70d260df47d0867113e9269e0a888cf0a06156c496411982a2233c281855b02ae046449680190026031c46385910b161a4c1be970d146d0466009858b0032055c06388cf02a2231c1d2800b0b220074a1b854b27da04644d9869306fa5c347a889f10216269a4d9c8cf02a2569c77548cf82ae233c0a88937145a288c95289c31c920d7c7a6877d300626ca7a6d2a51386287c49b813106aa4a1a724c8cf02a228b4bf88a22945b233c5168157282a24da516c8cf02ae24dc0a889b3143e04c4ade89972a921fe49498ab306ae570c4ba49df88f6538a4c8c36506aa4b34473884525f5055e4678157132205444ef93512ece288a4fbc2df2085277e1d484a10626287a0abc99102a2055c4ef95a72ece28b24efc9892b4e27f493b87df25664b349fa8a2a82af05444c48991118e5d9c4ef866d17a2055c1b2873310b61e924efc9891226282c15b949109da049c9aa883f2fbe4fd451b499182a226444ef88f3118e569c4e4847b131226ec8e588f30a0627da4efc019002603044ae4991919e0544005801d0026270c47f837513be39244c882bf2e920e6450f899702220c941ac810512ae01dc0358e4c9c93233c0a892a51446231c0058591003a162c50886890cda23dc6fb89fa93bf233c0a892a514460dd447f88c70016164400c858b12ea02ac05197ff292e277c50886892569277e27084d1119e23fc0a888c7270e277c23a806d210e23dc4fd4df78226041c7fe4d3786ce34da4c8c3750276264269ec2bf2e9126462ca801d0ee237dc9ed48cf82a226441d28d3d121e50dc4678e4911d2231c05b8f4d11e64a94973891328ca427a7a6ce49074a34f44879437119e600c4744d3d8026006472480bf11d2158c46380b7293e244c69e8f669c930ea4250831309e6243c1d296c511124d5409380fd1aa249dc4674d3da54a05d2675c365296127be1d2854d16ae4a644ec499182a234f446388f713de002c009807909e611e42b192750ace22249aa888509e61554c1c8127020e276c4c883c900da5d9c96e873319d621da69ec15109e6231c23c8563074a0e9c282958f24ea23dc2b3888926aa34f472493f9024a5de44ad4d3d89e6231c23c81510ac634f493a8567110a05e495288f71e9a19b4bc74f4da5ae282a69ec4f3118e11e42b1800b003a49d447b8567022622249aa8d3d1c93141427983a5074e041cc1b89550c2a1044032812a9a7b006400980c1118e02d47a649ef8ac6231c005801d0032004c05f927511ee05c40898e490a0a563cb3b892f020e27bc69e8737024159de0598f669c9313cc23c8567110a4824005801d0226158c0b8801300f2392409895589c9324a4497806d1c91235633688d48f031e049f0558f8926354a724c1071c9154d605b96ea93df252446385910b161a244f7893c91ef0e94005801d09fe15345ab88f71aa315346a85319a632217aa7fc3552ec1524608292dd134d38f6904888093c71a34a7f48818262563a0a8d491118e22040a889cd1212002c00c80130a924d9c4f1807900da54d449f80bf1c7954d61d484a106262764517877726a228caa48c90902a227344638881283e289415b847b074a002c1d485910942162c009816f0626152451789d906aa1ddca9a8a330d12278c03c96870cda5a5a0a8c013003203044638909110252444ae893f026205443fe8867283e59dc51991cb2976278c3349588acef1e7409889091102231c2c8858b144a1a2423d866d29ea59dc7d25491815a02cc49f895d8276296a440c909118e02d400c80130182524449f88c72dc6524449f8a19118e242423c944311124d54c1c853f2aa225744488845075212841898a2f110227340bc83552c8e0d7c1c3488186ea5c9444056e382765b8c0bc837502d613843d88a332e1b19e41b78fa0adc7591c7b2837b2dc552464848a19118e11e405981312922510ab71c67914655ac6098847901665c640a856778922278a71ec0b31c7959d62f79186aba75a1c0838ff91ffa17b433689ecab9f1ba44fd55bf816e3eb2a94c4fd1eb3153c1d2800b003a54a425a42799eae3d6413c8f64ab6b)))) (q (q (ReplayFast.packedGroup 6 0x53c46380190026031c44795be87fb165405f858302321d041fe83a50e3a342407e854709f61b7ca0f87430f0a15c23fac7632b091e160a881310232231c23784910f0a23d4482891309ea17b429c872b27391e1645587850fea2782455c9ed0feb13d44524785a9c655621fed1cb02a202fc08c88c7074a364c1fe878513b61fd447a43fd874a364c47f941f134a13e4acb85ed08e6243c1fe88aa921f1ba408388a5121d23fe00583a51b260074089874111fe507cb4389291456041c2f68ff69253002c1d28d93003a044c3a09687020e50cc7fa83ef1fed23fe1d28d930e82507c4fe96870bda4682452c4752a1d02fe97380be88c3152c0c8c16f0aed02fe0a888c7114a24a455b80bf1422272469b8904817f24a455b88a502a2046446380bf138623cc27880b3292502fe4528151029e11842c88013003202fc463858b032202cc4f1419182a2231c0c888fe925311842c8858b0d1205440a788c70032004c063888f13e9229623085910b1624a434488a50232231ca99854b26921b7c5dc8979141522962a5934917961b7c452492988c251fa46ec4cf289915beae183ca88c3054480b811902a2118427888c72f0638f4442449781460382230c5910b162adc344877102a2125c2308a230a961e54a9989130dbe1fd450544979422152c3ca9533120a1b7c3fa89fc88c3231c3368151029e006400980bf2b7d0e1605b97b4832311dc29f80b706ce06420a8c38508c2054408c84970ade270c49e89fb020e002c00e811309f23bbc39681270dbe1bbc3ef9355132e2d6441f836106360c5cb5d81b3059e27ca2b7c119070a11840a88497127a27ec083813b0ee20dd41a182cf2d5e288c39584f9024e1f7c5ac9572892f11841c28119143e125c92a89fa892f11841c28151092e15bc4d381508adf0e1423081190e5a287c2b793b9132d15be16d838508c2054424b88ff143e002c009856f06b625d446e839501f6255c03b806b2b19237608c8151070a118424b87410b16004c46e82bb057e07047f848dd870a11840a8849711fe0dd446380190b16004c0e080c1016a3dc47c982691efd15be1c2846111fe231c00c8013018202d47ce4497943e270c9a888dd144511860a8813b0032004c4948461118e04640a8856f092e04ec4d989d50e5a4edc5e589ba9253030452d4461918e04640a8856f092e279c4f8813b13662f2c5e2892909f211841af9351125927c608c815113ce231c2b784970b22162c344888f20ed23a68d388e923310c0e68483031b25279e0a8856f12e31384441449789c204ec4d9815f12e253ec230c3a508c24d444948d091d02364a230c00b0026243c51b8bd106ca28ac24b807908c2279a4b8c16d027626cc1d289d50e7f1cb492a89bb1a125b5c6c9456f82a20064009856f06f60304a4b456f82a204ec4d9856102321d0439f84e50a0213ec2b7897126d246e44ea89bb13ae0d7c5aa497182da23cc4ea89bb135a01b4a19456f82321d040a885610e7e13ec28089710ade002c009807902a204ec4d98119125216543a085830e3a231c1d285910b161a4c33c8eb1234e466c8cc83ed0f0925c608c874102a2158439f84fb0a02139409d89b3118e46e41af892d027626cc9a88928925b1554503872d13ce28dc24d86790792215447096908a7321944708994870b05441c285388a0f1cb443b438592e2046427885630ac21d04463801900260dd44f88507145a15ac44493550182525c496838509c2337c0ab811923ba56d2516c479259527c61ba8119074a006400980c1292e13442a6963f16ad0c165ab8305096927be17c82fb0975269e1ba801900260304b234971925a0dd409d81190e82165400e8971134e26943b893da934f24f427e892e92e324b436f931d125a0464463897108de11e4a3288fb1ac21ba4487497190be22249aa897124ee23ea4b8c85f11124d5443e853f0232002c00c815724ee281caa88df324da25542f18065000234bc4b880ab01465f724a3c4a91d9d24be1d2800b003a0444b4684b8925b4a2c08c48cf820e523229cc1510232231c29c892d125e275c49e885f110a4acc33c88ce925f158c29c8119125a24f44978a3706aa22544488845070e0d7c4a384d1129305e48dc4947912a24f451b8355110e4b1c29e89ee927b153c9f7492f82321cac49788c6925b14e408c88c702ae24a4496872b125f225444292b319d524b646381190a72055c49485950e82160c38e85910b1626ec4ea86e90d2619e48d349299416495451b48e989523ff2467c72b29aa1e941b489d48f0b562c4ed456982f2591a29cc7850eee276429c811909e215a4448884502ae233c46ec7770a9a2762467ca072fa626ea3c2c77713b214e408c84f111ba15a21c2d27713b5055e1d484a1062505460ab811902a224dc4638385128e14f427887850ace222443e94470dbe517449783a5258a03f4729478588f223a21c2cd67126e13c42aa878512922adc1c2817312521cb444a8d7507925c223c2c00b003a1e144949529125e044c08381711f791e1666f893682af054449b81190e82231c49e847702ae1e1449496870bda510c442907310c64acc0b98995156e25223c2c157118e054449b893d08ee0e16a948b5b125d055e4638151126e24f423b811909e2251c29e8567111221f4396945d288e4d7c49786df263a) (q (ReplayFast.packedGroup 6 0x518c2a384fb2552124403c506d855e2a22826c137072d1ec6180907a8c334a941bb861924561cf43d8503586ee41b246ec8dd23a5407e2a485769f7701b45694137826e41527dcc4832f6646c27dbcfb91f761a5c7db4f65815a083c1464f5189061aba6fbc0511de6030213ccdf7050a09e26fbd035203e09dc7b2497b974217b45c1496395c22b6c56f8de515ad22e645686aa8e630cfcb0b834482d31544b994137857e0aec1c787312ca622e44b196ed23d635cc2918165023e05a409b85210a0651dc0f4939f25c64b34a2c98150b021624245861a92c722e45e5873120c9246e1b98ba69173594c39882bb117235cc952832a9173594c1c782bf057638b4702964730660dbc5d18b9d14ca120c8109071050625ea451c36d15b11cc61c782bb0e62228c6b9906c91470e3c39882bb20da418c1b789633066408413a83112072413412282f510af3ba40a18fbc8e630e3c83682bb057e1cc4190836d1c0a245c56e8a3912363074a5d92a315a6191c26784dd0e7a408413a828120723d9c31b809323c64e4c5a7967d1ea24b22398d06d06da0dbc56d8e0517451cbe2a684ff16ad16862d088a28c4b0daca42872f0e62130c3b185570a8a04c445c97a727965d4c3fc92c710ae37dc31285a1046e228a6d8c7771b614f7e6f7887aa7b74c74a3086df01fa4b3a991c54519c60d5499151e7853e0d848f353b5a6aa4ed4a8d53c7a7a61d2a9dcc215013204fc29b539d93e608529c3c5050e6e50fa99fc4d50c664d3a97dc37507354b761928bab0ead4b3e2a2948092df049c9aa896e9ca70dec72945a380a2117496643af85f6558a13dc69704f500ae2d1802b075d21fe34b887ea59b024c06052cb8b7209446ab843304a2486c90a81f3082546a62cf81d523514af63e38ec4a573154422452b58eaa1d741919798a54f13fc1e24d9f830e0cc46cf52998a9a4eaa943c54d28814996282840ca4b323ec60e8b18a4771c6c9944dfb89da37ea178c6eb05e1480627d83e69ea33d4430f51ddaa5a000c05748c9919255628ded1291f3a09ac87451a78006540a8d0c005298d466e1d380bf017a1a0c2364da989da36a28ccc1090dde3f922d7c5b10b5e2d5a8a8d209110a5e0a8a2d1bd21f144968e58c18a24705cc831511da57223649308ce2a1eb17641ee50f180363f22876c05b1069436e0a690e8a1a715143b0852125264b1c0a493df0f1142b68698285224905062dc8140a15316e42da88a0a13f121c20e94a92881421e08a9542a0fb37fc0a18d429fe308dc6ff44a1830e128c2508ff0a02f1e0c7104ff78a56127c28e921b080211227fac1870946128431885b90b2d3fc631893fa9f43208c0754e358f0638d26a3cfa11a8d3ea602a94749f43050c7044f938a56112a7c5c84b0bed3dd60fb961a9ee3134c2648411086a104a08bc49f094a0bfc08b4f558b3e07242e485f69e67173c7994f518b6210327a6c10718512f9e37a86eb17cd2ec65db86e917613cce25184a10b5a559a78ec6b51e3718ac3464f15806601da781c04b019e01c275cc0351d713c0601984a1094a0224b6d4efd8992572277cc21b1e653bbe7778ef91e0608a47884ef9847e08ac8784eef9e3643d411391229dd704c43b192ce8abb15f42bf868a817b004c00c80bc88bf5dfc44242e58aba134c22f853685c30b8417290ac85d7003c00a80bc85c30b841754ecf8d16499c92c4ec982c20e4c0b74d7b867235ea762c02101ae01c275cc0f502253a067648f149ca704ecaae4e4981625c8a24bc2af092d38f671e89c9054623ca71ec2a1053e2412718c08908ba56ea2ddc37b22a105ee2a885ba806300c40bd48cf89ce233a6fbc54529fd229627b88a49b2b13b4a4a4d8997724f1a6b8c5a31df1359e125923a85cf05b4c2240eb85ce03aa33ec4ed2579108e211867c8b5308042d44d6183d620da4f6c3a913d904a63be81289a73362405f4bf5806e2fd269bc2551a71337e2a6926497a3365405f4bb99ae202fa5aac29f052a04b254fc6852d99296e3bb96e8945b0aeca0b4509816a1422508c3a12b7116ee6b885ba940f000cb3249fd8e5638c21dfc54d077d27d627c959493e704fc90049f18aa25ce24f6d74d017d279e277970692971e7c4a5958893c715f42c487390c024a9c39249e182623962286c2b72d960e2c286884316a253c24edc3512da526ce019952c934f00cc92f418f8b3e00b4b28818e8b5707dcbd1417b8b5658dc0bd49a580820bfc0d349578b4a46a2496d0a9039e41f21e0c54d078124a6aa6914c8df3169c37c49138ac214dc26b8164921f15fcc0848ff8b4a544a47ac8f521da09cc7ba48f584da09ac7d448c7846e231c136826b1d89231e78082731d7122ae77e8f1d050a3aea39fd0db228a0a147c543fd83662e820a8cb15161a1ba458941198b0250e2063d37909c24cca05fc8c7023205441c2811902a202fc063813107fa1cfc4ea88ab3006281a455c4f9074a342407e96ee8e7f04640a880bf018e0ff41d2873f2d7e05421fec14f223a270a063c8c70232054405f83fd0262031c1c28a1f267e288a3a1c37328cd031e463811902a202fc1fe80c706ee1d0c09887412546133c394892f05b60e145089725105e255a3a1c743070a223eae78a1e8e8725e43a14785833229a23a1d28b13f5031e34a87430b221a542c5868902a2) (ReplayFast.packedGroup 6 0x47c4b208b8cab6b23ec1ad82af2252565e1ca9160ab2b02746578c7f196a027459695db1962563426bc115184e04147f7835706b2135c659558d813a5634ade8cb2ab1b02743fa8b2c98ff02740b88c7f2d9130b66598c2706b230b263fc8fb254a32c41bb8caf13f627e495194bb2f5e133c27084dd0e761cf431b8c1d292e165c8f18c7f0cc60edc24280bb081a528caaf8076ab17028c7745585a3063e7406980d122523a84160807ea7eb1b3c22193f5089155ce5c6941d18fd521608a9619184d50be8418c1d1821496665e9007983a32123eac1450faa03927aec8df11c24b1c43e92bf197a5ad46424eb9a4b22cc272cd129072645d24a5c66d12951efe2f683c905461efa616ccb1022a1c84aff8c27020a3fb23bac4830ee92fae2908531088919d620f86928b4319d431185a097d3192c80341a38152068a5c9c6df15612e4636f92ce96c35b046144ad7869a0d546164a699e0a25566d09048902311b405f46078926181a3fbc763290a1e7c141827121b9135e1bf95c307c23ef20c5c53f0fed027626b818b013a25549be881112aa13ccabe856318ce259e0bc897092ab319442f8891108a0d841c5829f11f5204642f888524122044a10937d161917961bb84931b625ebc15f8606834b3bcc97a409d94d20dd409d885f11124d5443e888516b213cc56b8b93034a027447d85e512aa1ddcb648e5321c20904bd74955800247c48b0835b17d5179642f8887258e4a4c29f92a51976179415d8beb12a73964370c519257d179615185e48c8301b407245e58002217c444935509e604ac4c5911100ca321c1ad86151a5e2faa04ec1a510be22249aa887d110a2d64279895517221cb46f9809d285e259c9ce8cba813b217c444935524da21f46f98ce301fe22145ac872d03024a2c37386e1171e2e544a985e51ca60b3c18c831705020a0c13488fb10be222c45884831f721aac04e80698c8201a24aad2a51d7106961ba82db2e4a217c444935510fa3d749458df30dbe178c5b083751c5a2e544aa87772d922fa4bd78655034a170415f86cf27bf10d412f4f5d9eba2e465b08b909ebb0dd4952974905823ae647d983717292e4e66092a52d92394c65e82cf0e5a37cc93689670bc601945c98d2f2f5d2b5e1ba885f111222149598b5909e655f445f8e0f06de2e4c65c800105824ed4ba48cbc94d3217c442920905b620449608eb9284229a442f888910fa14fc2b18b2f166a4a943bb8b3115ca37cc56b85e300022ad457581711eb93ae6534885f11122214904942126aa5c9456b8b61b06e23ea534c35f06ee4ff459a4811a8422cca120c0010576066455a8a691d72080a0c5c4d710be22249aa9839185a062c9be8c048317217c4449355307221f444388110a7e4f7c6148aa7185e4a941bb877720ca30ac9458ae51be649b45b085e300ca56c457e813b21c2082410588fb03160a3c15d8bb106b6190c0518240a7bf217c4449355307221f444284f30aa64b0461792a506ee419461594fb27be37cc93684cf09ba30442f180652e2d51661b7917489af516426b5543862e4e761678e5289af217c448884525ce550c26b9311273a217c4428b59197648a47298cb72acf0b3cab1c72d2abb0d8418b539d90be22149048661112221149888b2e89af4b9caa18551136e26ec633954d24520decb648c6325161b7c8e48ab10cbe19345a785bb273a135ca4b554d90be221490494211619550e42f888526764acc7078c6091f323e441d551b86c2458aa2cd4590aa2546cb87950eaa37217c44292b30aa24b9c70793ed2e1e32daa2ccab72a86546c928c3750ee204ec1a1975b0626107c1a285512b864d24a2c9251237d550e1e18c2eaa3713cc42f888926aa526c8ec8afcaa27028c0a2550fa7da2adc65f5509a7da32da9bcc66f03c540d61b6903492e325c49bc54f5856e53d2709c5f31c25540eae8926ca817502c95b54ff81460372a7ad8072fbd53ce2408814a417482ca4c497b92f62e92a78c1c91cdd538e34782e28a1f5444287930ca98f19bc3388caca7d301b49f480e4a98315249d542e580ba134c29b82e501292436486835511e152c62b082d92eb61b6cbf654a9981e301c9608c0c97cf00f4b0d4bb197ce2ec2a4fcea1217607548c350899e6e46341159104a1031dc48459348a0ff4224840822120fd420684090b2a92b56dcafc8792a92301342e49606a91b39fc1108e74a903133426785e0a2031dc41a350979df244a4ba18f20a117148c1a34ef99df244141198f0ca103422410d9092a0ff440410c911ea093542482496a722514126824821b213511961d383a908ca02fa700ce0120fe420410d82352115420684b8229210141fe7009603047641faa33c1f71a55228e4519466a8ff0b4c91e54778642571aa3ad5d50355519e5c6962315b1519627c96f4a2071b2c2e786ce8edb153c3b687030f293c2e2a78d788fdb0d5c3f64f0782625dbcbeb4ef9843a086c79b46818a621a049d34eef9dde3c1c785821d1df13c2e783910304663c2a783c235046e087c78350cf84d6433aa26c57d0afe1a4aa1fc49f2f2540ce16f9032a8730454b065433806e1f3cafc8756a82f153c25d529ba5362d5a92bc62b0d62495a9fdc015000e02aa01ac03502214fd601f8f5a8fdb041427c87eca7df0a3c06d80cf1d814f2e2be94c0a3d7))) (q (ReplayFast.packedGroup 6 0x1cf46f494728bd34c441508361107620fcb4a91f916b221f49aa831721c6338c07586d10bd24f0204acb7b012a32dc657885f110a48245ac872d0cc22cbcbc88cbb1227394c167955c812b2dec094809d19622c6454f813b0ee21544120837b02f215a48dc8913023e107404a4b19813a2dec59696a511f52a7e91f8cb493b7383c633412996f604a465e8cb7153e4d4465f835525122cc41bd87770276281450082410a924c4415083611076210443187d9116223eca7a8c830a02124460889db19352a7e04e8cb093b75c7c1e994c1153e378caaf832c82532dec0948cb906aa1cb4b5f9351165e32ec1b08b19269904a65bd812913b61cb491f931106c2330458cc83b16b2550a4edd6d1166504a65bd8241179a23ec0948b1926a22eb447d872d273a479a370c5450dc2276a608c67108f602d4355845701c218fc9ac4bada3962eb25e6c54516f60d541208bcd11f604a40bc93d512e22cb23e1c4f90e5a4c441508361107620fc8fc93c716b24d542f785ed06360c5c671926d036a040c0388fa10f852f3604e935119692dee1208b7b172b027462f4b7b8482318c630872d11f6232c8e58c46966b120429c885d16692c6647d824102de4d9ca7a8b188253053c0b78128966b13e403693b0964b075c9f94aeb8c2206649a049fba0ea094c77444ef89de4fc24fcc2f304b115e62458578929702c4905962881bf1ff43ec80de902b0004ac847f58e6651ba3f6d2b326e51c9e298853306851a06af093f8850f09bc14386aa8bcb1d5c39a87248ae712244368f230d0109063fa85e5048215242b982e70ee21c9c3cb95c311f610ecac58aea8ae71fd412085e50fda48749b392eb0a924e2465e8cb7197e2cc4641876326d2257426880ad0e6615cc47d84871296326a3f6c7f50482179490e936725d615249c4881506ea4da4268857311f6121c3f6900719711fb63f6872d09f21d8c4fc8c8118fa59049eb8b7b1eba00048268bcc93f3155c60e8c99283a0f24b078b8f0fbe00046ac48158e5a4d9c5978b3516322ccc9af88c110fa4acc29c94d51c662c923fac2410bca15243fa877d0ee21c9c3cb95c311f610ecac583ca8feb09042f2921d25d615249c48815197a32dc3fa8cbe902b09042f2854927124d9c098921d25d623ec4fd84d70fdb2eb465d45e5848215241bf816d11f6179424a92e7238e472c26792a3172a0f843f68b331632028c036835b2b0a3cdc4d98ea08fdb09042f28495238e133c95192e72b4e1fb44fc8cbc8fdb0dfc12085490bca12548e591c7099e4a8c5ca83e125ce23ec3f68814972b197415f8675a2061b2c9fa841d0ce92056643941519091fb6396806d283a540c6608b9506b600048b045e5848223ec0b6854906fe17948e595c307c21fb440a8c11196e3204a848c2c902b2cc49f6881498231fb41bf82410bca570c1f091cb11f6152405182af156e31fc08a8c1100da120407287d30fae48249aa954726ea0414afa4c7fa7da543c641806d0902537c3e980e4985b30a4ba58105114a326240ac115102a2bf2608cc11102b0414a9e47ed8bca09048e5816d0fda1d0463f47ed91f615243b887950dbe472c3f68c8100da387a3f6c37f2b860f8447d80a32396205460e87ed18212eb660e8c86902b1cb4098946f02622adc61688fa8bcb1794120816d102a2cbc65c8cb7254a39c240ac5e5048205b42a4881516662cc495291cb2e96527459a8b19164a11bc464c7630a1f13dc1e4866d0e66143a40ac5e5048204c440a88fb02da152465e88c92e96527466095f3193a11bc5d64815826223ec2a488c913f2472ca4e846f282a205464349f9a82a32fa464c8fb254a0ddc3bb87ad2396133c3948c831bd213dc4648c9a8bcb09040b689f91a6a2cbc2f28cb89a6b09044fc874102da38143a088fb239650bc4fd49f9848205b44fc8d35165e32e4738d415197534d6120874102da34d4702d1cb1d7134d612089f90e8223ec69a91cb24b134d609888fb1dd630b639684f9211e0db44308b95263e1fec000966a93f31d040b683770eee1eb43d791cb099e1cf46f48c2d13f231fe75c8b2e985b0dfc00091f10732478c78e972b07c127ee92c8cb893f313e43a088fb00fe3efc30f8ead2c7a5aa464c45e5a10630a226bd73f06825a62120c09d0482135c9738cb30bca4b9c6598971196a1d8c399837506de1e84470931b117e2e3400082c1072d17965969035282a32d226bc241013a135c2f28115184e041492896271965179604e824109ae4da4268936b06ea32bc2f28cb1254a0c8469a8cb5072e32cc399876306de51b446f88e1258e4c6c95f88bf026e2f8a2f2c09d0482135c65784f91c0a4bec65a800112da2e3226bc09d195e02741209485013a2cb41209035196a135cac68cb089af576c65a424182e223ec04e84d725ce32cc1208cb50bca32c44fc8115184e04141ac8fee93f30dd49738cb31a7a5d245f1828f06b60dbc72c45e586ea4b9c659836f290e458c470800126aa5472120c09d02e20dd409d84d725ce27ec4fc92a50eee4a8cb648e531962438461687290bca5ebc120957289af565404e8c7f196a39c465895df09ad39c604e959506ea04ec65787412b6a30b42a88771269239c4ad28342ab6b23ec1ba813b0ac256e45f180a32b6a32cc2a887711af24d241a182f71be2493479455b986ea) (q (ReplayFast.packedGroup 6 0x11c47388cca9a6b139c0768e7119ce2c0a63ecaeb175a0d5416d85a6975b2bac1b28c7c95d711c407692d71995283e9a795f6854b198494282a4941b4d4459d499b8e6633aa4ccd39119d51f9e39c8781857a2baa2e6c29f052629e2168c1b3173903b616895a701d9169e2ab84ed09364e8493b873306ca32c43ef87e126aa21dc1d085a716b24acc8ed979f0302173418b40ed81da1f9c168477f820e3fba1a7d21b088d03b60768471069e39c43bf89a3134238da3bfd351069f0d3c66683c318850d3e1aa834f175a1e021a7cc370efe0d3a076c47105b603b469a8e3281db4d4496b8a1d143603b22f4c35106aa0ac2168d00705a2283450784710bd21df47388999133603b22f4cac5053e54ec2f45059ac5e3812826c66f2295401e1688a0f054217a608384a7022a0dfc2f48fd6941f2834a9d82d0941b4b5c427847105a2283480340ed86d21ccc93b93a10fbe1f849aa8cb116b24acc8ed85a72f3e0c5c0db80ec941b2834507877d1c6d401e96b8cc683c71ccc0f14fa19c1e4a0c9854f5d8bb2477a2e6c5cd01d93c761a6835117653bae399866d03c53ae631f87929b67049406b97d69a274f8495b43b7888e11241db94e695e7152484f48b988f619b46d988b8918b066468993f7060d1e9e243947a8def0a7cbc34629a82a28e228dc54311890b46238849b1a6a213c6698a29144e155c27683650e6649dc9d087df0fc24d546588b59256621dc8ed883f0b4e0c5cbcf85cd01da0d34b4d838281db1b4427685570a86126c57986f70ed222dc3d388230c520b44076851a9c6f155c24d84ed0e6649dc3ef887706ca2d64bcf85cd27420c5c36887e123b64acc2a18e711c6e4ada756d6ad24ed235e03597e32d71231646288d70cf90d061b584bf02a60d04bcb487390e612b2062c7330aae0314aa44e7182165f1a71bc76915e538ce96b8ccc8f0331f496b8365186d1dfe3c0877f2741387e331964a9c0b0d441aa83ca854b0a941c14dfb86c24efa6f1c2a127a137362be8609268132866508475191132de0b7921c92df19a45ad46e1a5264b1c3704471996e25bc08384ed08e2600c9d081270dbe4d541b0934b107e2d141aa8383053e292a4b7c96f2f9a32da4b7ccb7153e25ba64ec883193a32026d3c5491ab3121ca20496f820e13b42388d3512de333a69ac355197f041c2768cbd86c21e6a32bc2bd0cad32de64c847106c2129c6fd81072c424b5c59c43818702411a658c54324ee4ab46ca4c9d8e7a478a64dcfb520b212a48304c9986fe259a5adcb5b266532165a79332990742b47c04c8186f6473a63fc88316b70dec270949686930dec09d8348940310ac21c853688e32804ad38471094e045439b837f110605ccb06447188e21cdca7d835f2c4511c62388a0092870ea48cd44718e6e5d3c44186830cf619fc05f8c8118fe0d5459d8b2b12864c545ad938708e22c82640d74f0d0602fc3bb87370e1a4fb432985231b4e296a63fc73729f60d7c63ec4ed020e1e6a610cde9184130b66f4868c8ee71dcc8ff4c2baa96030a5e6c66113fe4c2a5d6c10b257528061bf8a0116635d9c0b792ea940b049c9ee96b894035d9c5004a03957a322c1b098088f030d5408384ed0a86049c9d087e125264b1c3c0878a9403600c42792d7166d27fe1a68355160922061a683551869213e276810712dd1e6e980812687a302541e88881109e2cc44ff8367140a28049fe8cb125125b041aa8c2b0f3632f24ffc84f07a2220459886611002239c4ff8a03012a1a5465f862525ce32f232bc6570c121b3a476c77d20760f2a440c8ed06f61ddc4278241012a0f444408cb1140a280442f888926aa60e49ab8c2b06aa53bc65e48ed909e090404a83d1110232c499d8cbe91032204be68cbe91034d4465e903b25fa23ec5aa88ed1905213e04a83d10d2a23ec3d5c29f09f20d8439698090716479c8fc883b107e2d6443e93550636438c09393f9036e166c42780ea8dcf1254ba0451f80da11d407143d1812a090463186e7161a2eb41e8954d18bd0f4612084f90a3e314c440872d0a3e314ca6b9409188e133c1e886690f552eb61208b0d18ce0dccaa3880111ce521c9738c648dcf09045ca86e72f9a02525c7c55509f2583c23a83c90fbe218c6e685068dcf090463189b9136a319c3738c5f11b7217c444935510fa22149598b590e5613e41b7928b307237cc67194b3062e27f4368859b01fe1da42bd46e78482318c04a813b0dce4bf43b8903b188e23ec03688db0fae4d54b0748db825a236cb8880b508de314ca7684c929811b9e1208c6718c6025434a8c650dce23ea46dc12d16aa53fa373c7630e5613e41b78bc90d02236c470887d26aa4c6c3a3960f19c65e7c18b86e701d606dc427c84f10512dee2a2810522391d9605a95888bd3570c164412986f615a204ac76516f617a465b8129012a152c5c78cbb0e561dc409d836511f60a7c6c191e7301232641678c811c6e0f4c1a1816123d12e3e3b28129153e02523b2cb7b0bd232dc09480950eca2cba58cc16f2a011d96098877d0e5a46d41b196c12d961fec149882f18520a3c43e935526360f2c5c790e324da0c6c0cc87648bd302545bd81290bd22c64988883b2566383c54f8cbe963317a45bd96d1166117a65bd81290efa13e439685e8953f04ec2a5855b06f64e2c8e784cf09aa) (ReplayFast.packedGroup 6 0x199457142ad896e03f4be3870b07120ab45588ae2869705ec3858b0716860d2c5588af486970d2c4218b5113ce5dec591432782f612dc07e832702f65c141b184b701fa1c2c1c1834d06a22ac45d94383826249f428591c0864f2bfcbe38b3c82f71c2c2a7932482ab1bdc0a9c15302aa50b425b4155813a054e090815302aa0d8c0bd81312d3e4e5a0bdc15506460d8c1bf817306fa41420aac4b701fa1c3459e97c506a22ac45764153824232bc59695d7196904863b5870d2481039e076806901ce04840a988af1d7e5fc20a9c6e711020552090c38302f60dfc0ba850d13fe0dfc0a98a0509fe157c39b974f064e048438786830dfe030c9828f67016a24aa286c4ff06fe27a449989370e6e5d3c193870f303d0e0e56b928915fa0f0c596417b82f60e0c1a6835513fe220461d8a8906c614321c1d28907051b9e5418abd06c65e721c1c38302a614fc96293d5020a2c020a9c3c31479039e03480ed01ce2774373879d0fd2264438997f306aa04c41b581530ff64d54659935d263a322a3f4c7e913d11b9e4ee835506fe05d448886e711fa501466648fd8e2613fc1aa8d8f06fe1cdc47e938702421c3c29f8a5b121a021c4f246e786aa1b9a488cb4912222cca4eed289141123f638984ff1b1e1cdc9c381210e1e296c47e89dd23861982504ca0913d6282a488c71309fe127c6c78737270e04843878deb246a01fc42c891114b5282e38989e9126624dc39b870f14b528269ab8b2c8e1f13fc38786050ea906b67b081ac915f50141b188af2f3a22d2502d32714070f0c58347e986aa1fa24f5d7e9258927a65068b3c922f1a0cba7491183065c0448b48f9867e50941a248b5a82a30da457d6c118691aa635488b5115e14549a948d786d64c0a1c1cb3715fe041459d88d70dbe0e0c3fc883d1799235e57f931d163613dc15091148fd34cec5a440e780d2039ca02937d1c662d02073c0e702625afcb618cc481cf039c034837f02e62cec1aa8d8f09fe127c3f4832315b259840d9901a8fd32cec1aa904e8def02742e1417b8dee05ec5b046f782f62cba2e1cb2d2d82309a073c0ed00d2039a1c1c355259d05ee150809d0dce4bbc59640e7813a1b9cb5f8b2c80d303b40bd806910d6371cbb3953b2b4e1dc40739059213e3e8461440e78efa570c47d83cb01460aac2378c2f020a4fa42488c8680d303b40bd838300d2039cad385c32d361ccc1b297c9071623e461d45c3ab4e5a6c3898d930b860ed4399836530120e2c7388c8e8b870da45618733200d0f76bde91be8707569c65c806881cf4d44034c38311ae1bdcad3976700d2334c62182b717be01b48e58c9680d304ecbb38561239601a40828c3d29ea306a034c35500d21b7c967883d0fc25ae49ba8c9080d3337c2a38989093e140c9b18d932402006c1d5800f01ce03c488e84e3215a0f1c1ee85c300d2324461e806d09ee4d745ea87e880d315141aa82b72fbe281441e883f09ee4a4c96392cf26aa306c4f489eb11664f843c586f30dca048c09a806891af569c37b898902765d9c46b8cd3056e28d438985470a064c7464b806d09024f94bd280ad07925e5465648d786aa1c4c9b180fd263a235c5d68c9091af0d5446b8a0509ee2e1419191608def569cbb386f715965d9c5629767151624442a38989093e04ec281856119be44748e58aa5020a15141aa8547093e13dc9dd8127159a14643f087e5258e4b3c8f9878b0dbe1a9435193631b2648041d580f126611bde38993632ece03f456583550e264c745d68aa487075d9c66088fb2b4e5d9c1aa8a09141604ec281856119760adcb5c94f5107621042a48c8710c61f64458936709220d846088c9f23a25c7c0b0815d0aba4cfc6fa942282f705ec07683830ded0e261b28d1307110e0e435837f02f223ec04e8383069a0d445f18c2687070a7c1b28733070620ec5ac92b3117e5e5c5c68caf2a56045461381051f691bde076817b2676264437b8881211d1bde65987130dee0d5450146f78e2632cc37b8a03853e4c745014cb3a6a22af24c8c09d11f6264465951b98d76460a63ec68323fd05ee076817b10d631f28dac70b28bd118e02e84632599466e24f8cdf0a9a454e31a97ce98fb03b463e511d8e724d3c31a94a0a1a7127c28b841721a614da856d3ab0ef618d49a79712877b0ef425c417baece05ea65cd3510e2a32e2689c83b107a4acc9498d12a13f0414be2508f8e660d949a892d301fa041425b8c34a0c31c4c09d849f0ac21dc42a797f897c70d943998be3279a32bc803d3111ce34a0ca3647e78c220c8c3f3875a9c6f09dc8824e33a2a6217a69ac467017d0eee1dd84b88edf1dbc25b870b09fe127c1f3801b01e24e9c9a795c50ea932fe3328daa90d7158409d886a98fb5d9c0bd8cbf1a6a518463e92c5020a4df46214c7d986e041463e4d3581fa4b146668c37110231f41b093a9263a2e4441e4cbfafb61c4c07e931d258a31f66668c8d06aa2eb61b084f70f352bae1a683551885213e91086668dcf0274659417b813a32d2076c0ed1ce205ea2d3c0fd028911c62a486e682f703b49a885a681db05ec0768471197e0d547028cd52076213c668499b86c23ab20bdce3315d605ec63e8d3482f738cc63e8bad2366221495980ed08e20d346208355187e04ec4cd8e0f02f630e24cdc99b184538ce0768c7d1866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf421fcc05d00d20f44085834d05b604548328fe2871350245a041558cda1ab445688632566265202ec1551b7201720aad1cb06fe13ec02e815507f226741c48a3d0e8a2a2a1c4c37f09f601740aa83f9133a60b42a380ed02de48349c0846f07121e648978a410b9a290a3ccc99d02aa0dfc27d805d07f21e6452743899492235c562415582aa13ec02e837f07110556076854700ba60b44ce849f13b22a1453e8a8b0bda055429c813b0ee24eac53f49d9869a03b44ec8105268620fc98549d9933a60b4be48ac4933b0dfc4ce816f177a01724cec06906fe0ca427d85470ae201743be849f0626570c215980b079517ae27d85ea870f0e1c8fb91b6933329bc0d349919bc6504237cc02f0df11f763ee938c84f7166413d492b969a03b21a4c7770691244601291a8921b1de4672490985f64db2483c5431b2923f60138d708847123421148af912a03b2034c74100d121fe33f867b0d0602fc2cb457b898a15ea43dc4f910f5210e18f8ab490831c2c84e481387be59ca408c31f14591fa60498bfa8a0f13e428347dd8e824b623e6c5c510fd19de2a289e080bb01745e5436591c2013e95b85110e560d943d2838b0aae13e49df8ceb0cee09b4bcf883316b249843ee88c124da013c87191b707d2166c3e647998a8e13ec07689930ff619823b2c06502451d86bb887de8e9b03f4ba3474581da13e409894e106d61b7ca27931e8e1f04fc21092d480bb60b402e46e79f3a09ac8944625a6f62334422934c8aab0bdc19f415590fa4d0cb7b874480bb055402e80ed09f637a42aa8625194a611c66946258aaa03b48e5872d119648fc64b45cd8e9a14e22aac5cd06aa03b427d8de9239613e49a88ca719221554b0783c90fbe381c28345cd856e03b427d85472fbe264c41f415580ba03b427d91cb1bd205545618aad15961894551415581da0d540aa93a3158905568e584fb1bd205541aa84fb01da37a48e5946308de1b9cbef828f0b9a10cc18191608dcf151c27d883b107e4acc3a68aa527ae2a722e6c35528c617343739161086a0c0a2e6c0ed247e173453c864322911b9e8b0825f05fe0c049b1415582aa2a14076815514fe2a2c53e86258c4a14e2324d45b28f101761bf816f0c920dec09d87770a8e127c02e93ab07b919261bf80ed0e8205bc1bd87770276156c2a3849f0a6e4eac20f83dd240254dc3468c808c4b151c27d84730e9905560768b7b020a146499140ed82aa03b403483d08a1b02c405a8b288713502454f83f882ab14341c481550ee21df42a384fb0ab60dfca0495c307963e5c15580a314891436312838902aa01a42868355053e0d8409d8547093e1c3c66a87332816360c3b086488a1b189409d838902aa151c24f80690e1e0d842868cd525a20a7c3998761133219269d58ca88a1b01a40aa86250e1e04ec24f86490dce507c28694c1255e1d849688a308a1b01a41b0838926a20e1c655829f016a1432387c13b0a8e127c3bb837b27560f7402e844f1ca501762ad8547093e04ec3bb8537083e10841bd943513b213ec2d39489003e525c02e91ed22361bde38d96c68dcf01a49a88cd08c930e240aa8069056e5e1c8e594f519290e26034864915920e240aa97c9150e1c64b7d80fd2f8a2ac470246498c4a05541c484fb28122a7a1c4c15509f601a4563940902aa156c2a3849f00d24d44564835506c20e1c41e87770c4a04ec29b837b1076204c484890709f62b046f1842127562aac1ee86710712169ca4496c91eca05aa1c4c54707122e44900462582aa0dfcc1145c38b5e185a2d3c10f0781147e3dd90251c31143641e88410fb2147c9ed8c948a17151494992c70b4e5ec21fcc16f25210e260828a86870719e43b2436382761ddc1bd9435127a307a1a0c26522090a266dc83d082ab0a24034834102aa0d8cbf9934516050d8e0aa8341051201a461988d7167105561a0933b06820a24076806907a2055434a8a1714262ce41b595471002239c312836319910d06144834100d22d1ca028cca86c7153c1b14289851215841a0815502760e0c42f888926aa0e24c1c8069267631021c4c77101da01a41e8854f093e1c648e486490cb64ee41a2835f25e60d4499d8bfc870703b403483d10a9e0d040aa8ccb2f9230cc1b1c71929690a261a0828900d2332c9a88cc886830d040aa8c9912860d8497980ed00d20f441a6835506c636e44ce84c086c74ff45a2434180d20d0459c80ed07a24a240348a15143205541aa84c119910d2e28b88b2868301a450a8a1901da0f440aa837b183e33241aa837b06c245d2193c3a707522042156c43323190556156815510be22444228885241201a43309311167d0ab60aa806919865b4459c415580d20dfc0bc96fd1932055403480ed012a36e414442a586f6546a144c06926764df466a415581da01a404a8ccb26a25f246648db91865054e2438c2481cf12041e494ab08a6032434b83f880d3039c281806906fe15249e440e781ce054c8da80e702a601a4076809d0b860dfc9e6952b051202741a88b2d171a0d8c152415380d2039c076815302aa0c9c1568771069612dc29f80fd0e162abc93e835106822ac45da434199ce04c41a0434b82f614fc25b80fd0e16153c557927d06a21e643328bba855b12dc07e834b055a5f1c58042ad8ee212dc07e870b0a9e5f1c15683510f32) (q (ReplayFast.packedGroup 6 0x151c24f81050ab604ec8e5835529821dec3bc866f06c2466c345801b1ff90d862819381083a121c09d855b0b1a0f64856815d08cd0d5609d87630a8e140c2ad804f06aa311439988d50cda11ec46f88e121a64d54a8884bd23b10d563b18557020a013c27b8355135e26c439991d927761f7c3f08513026604d49598877259e142c3cf835d8b960f3437286f3014219aa1aac06d06a319b43478ffd2a0a3ac214cd5a70ec6155c082804f138e271439991cb189613dc9ba93bb0fbe0a6428992b310ee315c3cf83c7090e51f2073c04f18f6039cb048c6681cf013c63d804f1536013c08295a718ea151c2a291cb18a213dc9ba93bb0fbe1f843f285170a32218c96392cf0a1647cc3c586df013618fc6c98d590756039c62e434d9fde541475042a18dd6041496787e119c50a7e0838fe4853315143ef87e125664b1c967879f0f161b942d042939812264c4708e0e836b1d8c1b794b3132623820a5c7ef11c25ff208dc1050dd652e2076c54524fd027e5e5824080d349bc750405da10e0902027c069280a01a402e804f13d20d449038a7080d30a6408d804f0542027c457888911224d5442280ed02960d44988806915dd052e9ab809e81db0a7c04fc29902360b6c02780ed09f201745768931126a0d44149872d06c24d343cd899b278e1e6441d883d01fe166c5ac9293036a0c5c368809f0df60d7445b409f820603fc1a8854501d6209c3dc809f026a052a150c299009e0a841b092f306a24cec57a42a185320dfc1be805d02e6013c57682a106a2415a034c06924ee0f4432c8f1e85330a6409d88af1b1e0a7c4449355110a2d64076872d06990a7e02785e926ad0a6608d8299009e609214cc13b05320d44149838d05320a4c16d829e869b1dc4027806924ee0d841e88317287e0b3c04c8346853f03b402e872d107e21f48db90e30b364d5441d8b59107a0d4427c8acd24ee0d8414f831701d61b44414875f0df64d4466386e10f850a7e34a80ed09f20d445668103107e4d54936887d236e438c2cd883b16b201741b087ab063606cca4883e913fa2afa14cc0ed00ba1cb46c7804f00d22fcc1b49351247e0fe415883d10ee250fc04c9101059e0c5c5ac931b10760d9208dc06902360a641a6805d06fe0a7a1a6c8af110a2d6407695671ca50a6608d83c301da01a41bf83290e5a244a08dc355069a0174076811b05322bfc9a683612d29046e034837f06520f4408a811a85330a641a6804f01da01741b196a11ca60e34167883b16b2558a1aac387069b013c02e8f1c85430d9c1b48b3c809f0d341aa804f069a22041b080ed0e5a1ef402e806912560f44c01927713361f7c1508b592a862cda495c71915611ef63b587bc91030d341aa804f069a03b4396836101da017403488811b720f4493b899b0fbe0a845058cc691031dc43dec0690cb64ebc1e88b9327410d361a6805d00d20dfc4b3829f82e60a7a1a6c0ed0f7a0d34396806906fe0ca40278881122703b4457888910fa438c2f18891108a4d544428b5926760d849368dfb12560c6c0328b6b051e568a440c0ed069a1cb427c805d00d230dc1b4923f07f230c41e8854f13c21b7ca2389d9141623023dec06906fe19861949160870f19840e180ed0e5a03b427c805d269a0d8441d883f2d2a0e1c3cd8b59256621f49aa8c3702060c6c70793f324da27f43d5859b07d25242330d35700ba03b49a6836110765a545ac8c37117e2d8a152c19d1b99013e02782a506ab0d84457888926aa03b4936806509f221f49f985e30e5a22145ac806906fe24ac18d93b5051e06c4aad832c809f0a9402788af110a2d6490480ed0e5a19849ab891313fd0a9602780ed00ba0dfc15283550f7a33144b382a128022cea3dec6950f562af2152c04f053203b403482a503321cb427c934d06c220ec1c3879b16b24592152c37f065a4d341b093b5107d0a6602e888101da13e403492890532041465e429986fe0ca41528afe809f03b414c89e9140a1cb40cc804f01da22bc444887d236e1b7c4428b59258a03f41b0937f0619013e07683550e5a0d340e1805d042e33341b4923f198a0fe415e87bd141620ec46087df009e438c93688e10bc6019498d933494172d64959831b04da5a423dec4f9281627648fd909b0ece167c3de8ce10df528268c790db1f3927a602e837f071705e4831429980d20dfc02e80ed065a27a41aa8a05053222bc44480ed06c24ed214ccccd17360a641c54a0580ba2bac99d888093d30dfc034832d22c1279e0ba905493cb12a404a49e18cb647221c5c369071620ec959948716b222fc5cd49dd842e086410e90092ae23b6a4cec54d1f2d265600289948e2b1d8c95f41b5836a0c6a14fc37f2df9017602e8715053d017602e806907a20fe414f415588e617b40aa45cd9af238b4327429f853e26742e6877d05260f2a2e6c99d0b9a150c14f80ed2076041c97b86df2f420a843d58ac493b31cb48fc499d86c23ab42e6462589d61ba4439429f80d20a7c02e83d101da48fc1fcc0ed24ee1f7c9aa92b3107e013a14fc29f3006173214fc29f0c4a17341fc8a8915962934083836106f6394c7f982f522c518961aa8624932b1084a8c429f8b9a0a7c4cd47bf88f61efa46bc63f1ab11e6639687988c4b173431280ec8f334f4c3a346258dd213ac3124745826628422e6c06900ba) (ReplayFast.packedGroup 6 0x2af21e6c77106ea58949b492e309a21c0c1f343c186e6348ca9a43b389f6147a1d6c15518490e363f887d927c50e1e6eb90ba814349eca4c401b80360284188c36d06f9028600d80a1009e1984a0a831101fa04140838c0d06ff12dc60240a18036013c6378c0f020a0dfc63c983f18f6152c3b880a086ff013cb168c0e86fb4584a679174862304c414994df0fd64f82149c3712381052ea0a82b080bb277caac401b8036052c149805d15fe15844cb83510a9e458482594370e163c8c3b7879480bb006c0a5829306fa2bb459e89371266041439987711c1a01747048fef0eda45842a79789234e57f48d5832b2c6235e49a48b3922aa0aec59b864f0dbe12bc8949269288e571487488c1230e0c44a92437d8036052c082877106ea04ec1a1805d1fde1db48d5436984ca3e72149c77d0add052e00d804f025a052c6038af7009e303c14981150efe3012149c86b009e302c27d854b009e40ec149414b809e006c082814b161e4584194886b1fd10d9e1b28a5500de2a321b2c06d00d62db21b0ca9b00d62dda1aec66f0cf2315a1aac41d2c690d2e151904c8297152c082877122c20ca4050c7951fde1c2c08a401b8036052c0508c3515fe30dc1a580fb16c60d74a2c434babba30da08ec0fd020e5d4412040a18036052c0508b3b06963332050c0a10036052c08e8355148d0d761af8bc911c24c6c45f4355820a05c41aa832515b201ac7da8e57234e4faa1aac171209d047608e834b86ea5162150d161026b0e54831411d957e158409d8a2314420414b048241093e13fc66f854d026a4c741da86df0dfe4b3c8a987e1023904d61b08c8c8143006c0a580a102472cec59e88d3167102860508abd01422afc073c8d3157502861aa80a119923334662872b1196322c07380ed9d460902050c1050542332c5098a170ec636a4120834b07be4c741da86df01da4b3c8be88d90fc21fcc4598145026604d405083ad10921ed4033812286ab0d541588cc9199a0afc39580e704820d741b1d72119150d76073872b09f2287450d810500da048c3ef87e10fca1f04959929323e623349f081452ada1d2c3cf809b01421b8c37685e30bce19a42a6865d2e5e1b24651846f079219cc1d983f686ab0a845f78ccb0ec636a4120834b0a9a0ed4a30865d09261a44223837507ba02a4088434b8542322403681050699052e0a5835506962c1458387630a06569c58091cb2e96471c57c8afb08de143a1a8c241022a1dfa1a5c14b06aa0d2c52691cb2b4e2d045a48105164201b4ba5835116550d2e0a5835506ba0d2cad38a4906c6472c52043638ec636a4120946308de2324ba58a428697569c1b18aef23965d2c573834b15d10d8e8e58105069a01b40358b1d15a60aecb1d435d820a293c8e5836116450d560b692f906a9052e1ae814b16062c14583854506c60904083862486c72c0c39587630a8a13e42a384fb06c62944580931d076a518436f80fd259e504c46f85e327ae395457d4363947a13ec5818af9305a2c0459a8de915f5052e1ae836316922d14073824109f64734395810513260dbc0a54363820a0d741b181150e421f747ff436386ba0a845a391cb149613ec58f982d167e0d2c6f48b2886c301b41a6435d82da25f41aad4390481039e39594dc8037013c096866100362c3c0278c0718da31bc3b18da918be1514073931d0dbe1e2446c87f324c24c7437f83b519be153427f849f0ac2041402789c3137e22cc0979153023b17fc3b297be81cf013c63780e718d20474549429988e6143a08ec04f1892301c4de89c106ba31b2073c04f180e31b43b18da918be337c27f89c3137e039c98e83b50c1e124ca6986ff0816107c73340e7809e301c63687631b52317c0278c4909ee301c4e189bf18da04ec9578c550792155c39982988037013c00d8b15162e013c57b80e723962c22073c04f2b4e2c4427b85570ec6013c39993bb23b2144c3ef92b310ee536446a83c70cd21e9c585401b809e006c53d804f2b4e30242a48c0f181a1d8c2a289811306261c281855b01ce045460281070a361bc408e83df26ce0d54601971f07a647442ae816102b605741b7933f1a82138a1aac10709da126c33688d5261a237c1e7929323b605140a48745120d047602783631801039e8e5804f2b4e30243b18c010902143c60180e701fa0d8a073c41d090e337c24f85491306261c28183c1023a0d8200dc01b009e0d5463284ed0936039c2ab8105009e1ccc8ec87df0fc24acc43b9293078e4f843cf86690f4e569c62d866d18e50d561aa80e686970f241a543558ec636a447d81150ec636a4027813b136e26ec4dc89b5020a140c2ad95a70a9231841ae8c4726ce0d54629971f23a215740b0815d215a0dbc6a043558e661d8c23d866d11aa0d5447084bd27650d763998557020a13dc9ba93bb0fbe1f843e08513026604d49599293259e131ca6c835d0289006e073801b009e2a64082804f2b4e472c6398c4f06c74dd4b2c87de86c3140c2ad813b21590d2e24081050cda4dd43ef87e110c64a4c1a5845286ab1d8ca88879f0a2e512c46f401b81ce006c2a38355009e2a548e58a8d09ee1d8c2a28547009e47643ef87e125664b1c28588d50f16026c46b8a8e86ab155c027949d14a2123c5468733151e13dc1e48299a3b21d849dd401b81ce569c14c8cdf1312))) (q (ReplayFast.packedGroup 6 0x21c4379825887d31a5417691870d9e172489481cd080e3a84237918d0b32381c70585a91e6e03540108a6114ba524429f84f107d2159c28388848b5300f4894826b1f3a24d4a9644079d4246342cc9129217608c448888711016097c41c85f7086a5f02176d129231a013c2d487c31d42101c1358f9d231a44a430e85cf05da45f44cd80372bdd266e43890bb04be00c41ef882c880f4634894861d10e21b2c203895784d63e7403d882d006e097a3e1c61d10e21a54026826d231e1adc8c180db0572206c40288ff21761f0c3bc8f37126b0924370461d842e08dc1188f371a5642ea2d4d129038a072c03490bb1d42458417f80370b662fd47f791910b52440c176861d22fa102425484b907a116a67068e09080e18742d4981d2b891f2e3e5983c9267085c05547b5809a1ed2498d16120c60e540bc492b9936090246bc8d70f2d176604c868f24ce52fc2ec49138352069c2bf95d491b3148491848d78a42531246ac5232a45234e0278b729197013c634416782f2059a45bc5b3245922ce3b794ba8fe343ec8ae8225214917662ec846680b31fc402c48afa1be3a3c0e390a480c3107403048a5a5565c0a449c8931149229e380887e914b45e41f88e9891270fac1f68e9c910342948ad81d51d1d21be0dd81b90afa000c0d548539f363af411e8f6a909708f47954849837206ec0068d86908b57a49e58692907f32944528c8e907b03447c0483ba50e486a37fc6ff24e120a61089488904f34ac0d381ab06421c443ab48238b6648aa3f9c9e30ead1fc62b0980082d752240b547e182123ed22ebc5d70d251f7634180bf0cfe19ec5a78d9f1b611f2e3e58f7904c23dca3e5c265219d1f0e2e785b30c3919163228e9b01a639121e9c3d304191ef63d384cd1bd11ee601e804508951ed601080708f57351c683479f94b201bc54e479b80da2e0a3ccc06d19251e2611891848e8b169490988fe8c8b036c0678f988bd3036c91243a1819e48920bfc62b0d6a091c9dc87710eee157433340eb84860b1a024c6bb272615bcb3785d7110500b62cc876f220a05fc313802d217600f41278049038657940d39215232245f41d080eb1d42336487485c90e8903ae0e1921522fa5b848b08849134a0bcc4118fef01d64552024c02d2176093c3b7910500923a8466c90e904ee17a2024c02d2176093c01e804921d21dbc88282772a5a3e72024c0650bb6076cab581bd242a3e74024917d2f825b8401388530f9601c406891b9058d00b63b791050c4e08943bf8ea119b243a40e48cd921d21dbc88282250c4e166413b8f9d00a202bc22e91830d421914453880512ae00b47f78a9122c11dfe2cc89111012202c42888a92dc219148be86a1086a460a3bcc3df109a1f1c0158ec522fa10048c1476f8c6e1d7a2acc2851f3a54342ac47658b8a3a8421d843f230645f4be0869b0b3a3e2cb70476190063e723a2d161134a0bcc3a28fee8cd73a84335917c8ebf0914acf4745a2aa48dc36895b28e1700cc8f245e993663e7202ac055225217a48748261220a147e124926a80ab44a48c7851f006e01540ef807680f7014403d45e7880e179a37dc1612cfd1bce2d186a88dd7036c21f8d3722fa070c01383ed0dd6461c353859d292243a4376c1dd22c11baea3391608dcb078441b46c984d21b22371c8931f3919aebe096e1109619aa370c26122091b266bd917487630ec488246a984d63e722f3c6b70bcd19ce1b4956b07b30f6489443b184c243a20cac1952a9e0ec2335c6971c551986bd495690bed193e0e48f552c9e2a02312c5b904a2355a2ffc243297d17a60ef8cd68bcf173c0fc886e8b9709cc8c745a184fe463a2c6c3d9220915e61408f9c8adf11748f1451f84da43a2166c2170599146e142918e8a335f048c345178a96227a287c5010af1142e0358fba898f131c05880b7151d131e51f80b5161512f68c78f9d04fe4412034c1cd038a072c8c38069217512de7648f9c895f088c79b447384c209941338a0887b3099c8c743879d8e3b742548ee686a3364c219920c869b16042c7866682ab4d549ba40f3a7f204949ba8b7700ca50ac628405d8262017200dc0f301ce006c10b835101fa04548d094e91e6e028c1c38a83151659a432c9463239642ec5428433090e0d3453e822f286e29fc0aa8e7686a3085c7f78107095e0d441ec8a8301463cdca308472895f013c60383d9180903ce073801b020a3fbc08a91a10a9e12bc01d811101e603d4b2e44af842e3cdc1c396690c9a42ec111821522090e1e10b918d0f2608f41c343cf822203ccb0043b385be417a164c22f20110ab610b82c881cf006c07383b306a2085c1568a8301463cdc23983cf28c111ce5418c1308a701b475083f98066606a156c21728c6192485d83d9234253a479b823d04460ab48c691051b26125431894a487b3085c32490bb28c634241568e191e6d0ab611e82ac8767039c00d804f180e085c0278a7b07b2028c7f78f37020e30142a483b281cf006c0828fef07f2468408a821729d23cdc0518abf01ce337cbb290bb047a088c8c6882522090fe68d08115042e2f2c32494e907b2565c78243d9842e045432490bb28c611bc27d91a1009e53a479b80a3047a2a6c54c91cb281237a48c685452a0a2a3454a8a8f08665f0433683c90d510f4e0198bc6879f4684a7440e781ce) (q (ReplayFast.packedGroup 6 0x463489482310b4a013c34a814d1f3a3ea40524245810a013c85d918d225208c4096825f0046463c138827322ea3e740fc906283cb021489480230c8e463c1398760814b3a8401283a0810b42ec042918d005a09143b78f370046079475081c30149091601181e7230e46348c786970c46070c0168341048a159a042c0230c8e0a840424225847a3cda042d18f004600b485d918d010a08948c6918f0c46013c161812d048a0d067138f368587085c1614085804645846b08d29293d00b68c68023010a00b41a091290d461b948c34341805a021434a80230542076c16542258d2e20dc8c3402d810a4634011802d22521a8c8c3834124863e72016d0bb010a463401183b10386079c0f291871d421a5c8c7802d1e6e029620383e8810b4414027802306d20f640e1822503b6077c0ee91292a4e3a841cf839906823e740fc8f37010a035401082b9014a2062112c3d9231a44143138023217608941ef912904ce463c1a083e9829a3e721efc1c303ca1d1475043d987b24414011867322510f661508368877f04dc13ec27d1cb10da6882804f00460da41df81db03c2077c89495271d4204b41a0825b1f3a0f6471886cf2306036c54a43bf86d246348828627009e008c85d8225025a097412c81e703ca461c3bf8ea086d3441401183b122520efcab58368877f0ec42c691288763008c3239105231e418c13e827f096e45d20fcc05b02c2599a03dc64507d239fa034c57d0afe34140de4055955219e4562402b8006347a011c02303864634874838b00aa44a41d880691e6e00ac8c385990d4609ac7ce807b077e109a015d18d22523cdc11b804f038609ac7ce807b03f207dc750839904da03548c785cf0c6e0ddc93386930d2a184c35b82b9230620ec40d917d109a0fb4015407ba252097c2044069a25243a403d826b1f3a11cc89490e900d2081a03dd129231a01ec34a86990d4a463c8c185cf0ade1b9a100c217042901ee89481c304d63e741f990bb00f63a8410087e8876301541d8912880ab0e2c874918d00460a3c20291870a3e441402a86970d42463c8c180491f3a0a0422a427b8aa235e202ac1c30576159c79b859905820a3c13d90bb03e201542ff918f0506115202acf371d4200847ce82850502463c02a917484f708f4540864f17da29cc40583df08fe22a48c1906304f6126472c918f08ba15e22b3c59924d647948c7803f006619aa28fd0e9051e09d613a8454884f38347048ea101aa0084a4883df2f820fc490d91830a9a109c3644341868244a2239c249081352fc0e2407b8b4a08c4027802504da48948c780db23061adc03d4407950220243e8823d004a020a202c02303fa45821dfc1f50fd1044601e93fb02220efa1f9c08d049257321f4c83d223d01561c9837506ee01542ec8ab92922292423783f327e1020e0418e1685db1dacb17407d849e573203dc5cf0add015676d80c91ebd00c60278a94804724c4027918d21d244a402a8023230e1a8c0e68b73006201f401b82ed10e20fa412d840504d63e742d1807b231e0f7c3e64405a252073479b918d0d46460c06c8a5e87d344a48c381cd10e20154027918d0d462dcc018893500f90bb649890e900aa008c8c3803122520734027918d0d462dcc03e8037042e549c11b81ab2aca3cda03ed129039a463485d823110e2097c034c26904d645d47ce83752cfd00c689481cd231a1a8c4ad804f16e625642cc85c91d4200c4034887104da463c03e8f3704b60354010863704d652447ce83f12f82460c2df966f169e4a8a03ec1cd081101a6894918d042e549c11b8f372aca349a018cea1231a166489486a3009e42ec2038231004a17a48c14023926243a402a9129231a013c30e806910e20bb40118ea1006249bc03e8b7306420fa412d87e90d510fa60278b7306420e641cf887104921bec3e5407d8d4a1a648c185e7231d00c60118ea1231a44a430e805500d221c485d825f0c3a0fa41ef8405006245f2011c055225201a48c6807d0046460c136918f116e0f7c200917d08e63cdc06a87b5299200aa239c61d00d2102649a887080470134034861d009e1a9406d8b9704da0ae48c7881b116e1f1c3bc83df00e2008c7f3885e80fb4634894861d00d221c485d825900fa23fc1ef880910a209b48c785cf245a16c48be88fd230615bc35442eda31a44a430e80691c1a382430f83df05da3a84b368405081245f401890bb29466074b7942ed8c3e0f7c8c691290c3a01a4438807d10460716136918e80fb0134894918d2176096401288ff10121f2413680711e06463c06d8f9d0b9e15bc8c14069838a072c03490bb1d42458416d85b317ea59c417991911fde455436882ed0e8201f41ef84050df245f2176cfef2322187c202840922fa12e44f24055a252463434a80550e820bb48c386cf0d8e17242cc81cd04d617d47ce8839104211cc2d186e088e744a40e685c9009e3a842038473220a147ca5f8f37042e035415c42eda2524634027860f0c3a01f443882ed12ae3a821f4c82d0d510bb6307807d0c3a1a54136918f0d6e460c06d82b91036201442688ff11fa42ec8be921b24461c4cba882ff22c101f67068e09038a072c85d8ea122c200dc3a9874f00fa014c94f4055a252463417691870d9e1b1c0e683e90ace015479b823710e21bcc12d4567a25207348c690bb0462) (ReplayFast.packedGroup 6 0x466a2fac04f162d17a60278b0e8bcf013c63d45cb809e274c4e788da823b4f8436f811c8b93271c4e288da8b532ff42ac8ac88b4b0c8c38895808b433f5489984a9228d16360c48187069115e696b809c8acb01bc2b285f103b2203c44845598a8a15621dec4fd0779159e16f9074877713f41dd4559a362221c94992c712a5147e33e82408a37129c390811520ca466225bc1fb0eb912ce1518e8c8933518c12040a182620282239cfbd20de41e2234c04f18ed11460278c5a889b013c6394437809e2c52213cc19297a30920a5c14b17ad1026151867108b10fa66258c57077f155c03683c90e66536a123c131048d0ec6a04835d899e4a8a15cc06d09023aa214cd4692985015e02b91e884fb13ec954827580f2014e029805723d909c6276810726420512137c4fb132509b65468299151d09ae27681070249098631f9216848f13b49de8107264109160278b0c8447013c51f41eb809e2c220a6c04f1519029e053866d0299011e054804683af17b48a041cb86ba42820c2d4bf2c8d05fe396831a829b12cc45640a78cda11ec3c6408588f65eea041c421014e11c2038c10709d61ba42a0887280d3035c75d406181463c1a02ac47518b10136035806f1541012e0368b84804b0e2c011cea10046013403880250d6a1b0416086bf057e463c8c1918707e20154438804b2a1a109c88290bb044607aa025d18f1f3a0344228804a80ab01c401180250d7e0afc160804d10de527a025ca5727862962012c071051e01347068e090046009402a9105009655ac8fa8427231e527c1df82c68097008c7048e0d009a01c401280550096441202ac631048e01a4333855104e5012e7ce85a1004a191c026402580e20a3c0268023004a5434882814d231e09f483140259d42008c7ce802501a203240c240259f3a3a84026807103b642ec01281e7230e0aec0e18061231e09fc88280992976012c8c184690d360152025cea11f3a012c011843322fa5f041d840619f3a01c402681e7230e076c85d859f0576070c75080230c56176c346844d220a020c03081c081070094011843b1e6e088ca8388090fa2020a038cea1004644a4042807103ae461c358918f04e20df2038c17f009a1d840bf80852252013475080710b950716125921480e3033c0258695009e008c35986b12306461c1f880710f92207c15c8265042e1134882417fa2523a84011817f01aa036c0c2cf370876460a0bfc1cb231e05fc0e180850d2a44a4750804f004606140e29186839705fc0a6804c82ff0214894804d1d423e742e58f9d2252033c0bf918703861a5402780230d66460c1f881cb220a368479b97a90f92207c15c82170899072e7ce8265225105fe01186b102fd05062799492810b008c0268141029a463c8948ea1010a461c0eb81cb01aa07ae3b28f36839744a4011814d231e1a740eb804f038b099c88297850812085c1f490ba828344a47ce85cb22523e7402680230c56176c13784730d15021602685d5028202149138185809a07840f59682810b463c0428f9c82ff02148c74141804606140f5839906ee495a026c02321d2050402686b5086d01368749129038a43a47508141225205fc8c381cb0d2a013402780230d66460c06d83f104d63e7412282b904c2206c88287c71b4209b20bfc0230d6207120a0d0e9028209d40bf44378ab2463a13ac28f004610dca868275220910de0118f9d04ee441412382c684d30944163417fa1d244a40e290e902821b9c750912903960134027802302fe461c12282692306036c35383f1057256ac038426984d211ccb374245842e52fc82482451df105fe01185ad0c32495a038c0231d8a01c479b80251a6e42ea0a0c17f0282008ca86851f220909b67628f36828305fc0e18ea121d201340278023225205048c180db04da463c21b8499230e081c35383f1048a0ae479b92bd10351266894802324ae09a4239c37722e910de8948023042e52fc82486eb1df105060118141225205fc87484371f060714011862b08ba02fcb378b4f0eee1eb41af837c886f44a401181c50c561174a8b417fa1d23e748de82bb02fe10dc140827722ea44141bb85d8886f146c7ce417f9f3a43a428d90e9237a3e747068e09004610dc0bf8e36884f076c128886e88372934b048a3c81b3224c06c440984965e120c2c81d0026175492e85ad0c3614140c2862b1e66595c9a78858880f18c412585b928e910160278c7087635394b7042e9809e31aa09cc187027220a417440d9a2fe3a6c1f79176819b0ec406c80cc87d3167c012922487bf013c4df43d9874e0ea469a43b187623af2066cf81019a447a139c63104e50ec678880d31e5d0e86006957a86d318c4a3a40d981b2032c7cc43419b0a37141178d0684e71dc49dc424581d2564c69b41f99d963cb42548f3483cb1bf4c2040a58b6a3f6a02dd8131db500b608a892a8047016c01186ed0046191c011805b005a463c3b09219010b09cc894405b805a008c04281e5048a016c2ed80a524ce11341bb8777254647c41cc841b01f6003c8d38e5f1f91029605290ba80b709140f28085225200b4011918f06825584138827322ea3e74198805b03f20e7cb3d8325063e03ec78581c12a6e404a1a0c085004600b4894918f04e61b8a122c1e5217602140168023048a176c0529267029a31fc89140a58386)))) (q (q (ReplayFast.packedGroup 6 0x4b042b2811d174e259419086d10bed04762b1885f11124d542799837025629e4032811c828b028c1ad8144823f0dd434e84f305ae5b3c443888923b621f49aa939b04820ff4370926d023e1bee5328ea300951b86729939525460bdc17a84cf2659047e9368df3023e073c86e43fd85ae0dd434e96cf110a4acc39587f685af02041ba97490d3a14fc96082d707fa394c9ca92a305ee0bd4267932d0acb4b5c12043fd974e2b240d9829b00d655440438e6d08de11e464a865d195647441ded4a32bdd0b5e1ba869d304a2e9c5fe81b306b65eaa15ac35b026a437a093c1d52135047e592926c823b0d6c0114081823a020408f83790e124a94667872d1ca60b3c27982db0a7e049c07d83fd063254c4419412786f21c249528ccf0e5a394c16781270df65b2415d97ae824f2e841fe831910662b0c9309836823f020408e82db024e394c08f80fb05ea14fc043885f25ae22241209355306e51845bf411f810204749528127056a13cc3bb83791c5a4a94384885f11124d54c1282bb1086047c37d8065144a049407e83bc856b217c4449355306e2e7c4c5957719c62dfc16b8240824f020408e8e53059e4a943a28ac1024e0c7c15d86fa824f2b0452f885f0e5a06cc67d8884810304741bc87090102120c3a2870f056a049c37082bb033246c4448888b0fb622c42b246e18906510c444887d26aa60dc5d28ce31be649dc07e874f12f5049e24182db0a7e03ec279944311124d54c1b812724ee021c07e809528c22e0a354d4cd12d10ad63a2808109060474bbe889111161f6c45882b505760c7c0cc856585460a721ded6c90426394c16a860d03320c3c3c2871b28aa321215ac6a90102120cbbe88910fb622249aa8745056a0a8c1de8395026d0ef608e808109065df4444935511221f6c354870f056a394c17a888b116221f409a83bd0aca1b840568fb902863f5a2b2cb81258a15940a18fb8856b01ac15a83bd02691aa604084830e1e04741bc96c90d5231fc8e7804922d11aa635482a309065df44449355111622c443e91110dc202b47dc86fd19c51b865ad86690d561e0ca2346a98546120cbbe88910fb622249aa9111077a01ac5c085651f721bf49624565815a02d48e88b86877b13cc24180e50286049214ec6a90dc225ba09ac135225102063a2811d01020de48f84081823a1d1442f888926aa21f41bc853f0dfe0a7471696c91ca6084c10882d315ca49dc671928b2d6a23ac04a80fd0dbe295c24f83bb077a13f45a78080853b217c44493550a7e298414e81b3258a159493b80fd15421d3ea3080948df7217c279872d25161b7c37d4745b04a0472387c6ff0239061606381852d911bfe1bc97f08dfb050c88846fb911221f46f985e32aad04762b1811c8c4f0a8c31341cb8d2a072a37cc03d104d1bce30087f28ae715cc97246c989aa1b22376c21716a9091612082448dd71cd437f457b90e20b0409643a3874615ea00bc0170e1d0edebb183b68dcf0c8c3c04573977215ca372c1cf29211b2626492b489b3136c99f42e589b20b92358c9e32a6d1ab636f87190d9119ae4868bab0eb5047608e85a99b720904ad788ce85430a8c7a84287813250fc120411d850e0a3c08e82a119a6289c51488db06ea5d2466742a18b520476143811d05461e44358411d850e0474960866b053a0a8c1508a648cd70a8c53c4287823a0a1c3358cd30562217c4428b59117e0a845d0466b850e16a608e84f310be22249aa92c117f22b149fc8ba305430dd48f84287823a0a1c158885f110a2224448888b25661f6c45886b1090619ac18f91f1057606641af86a90dc22a9c7c8827f276a43dc66a83310da20c22143c11d10be2224445935511621ab496086e5063e1b9c241837523e216a4150928b19c64ed43c18143050e3ee2373c31f14f22b248f8835f27691b9642f888926aa14fc3729837174e1cb4abb898b04825c845c246e595922b9453246ad90be222c45888910fb60c843688757251e178c1ba92c1292e02b492186e70906038c35686af00ca009437287830506465a373ca7923e2402c53246e58eae43bc2f19316823f0dd40cc82bb12d25a0c08f46e1815a4a34b4146a98d5a1aac2f1863f041a201c12f469d900606e408fc11f292d047608e82970d3a0a54561469d89e60d6c012885f00ca23ba28fc35b20c5047608e851f05420d6c6678cd31452289c46d42a1854244a228fc51f09e6217c442889125661f6c35880a309061aa407280ad00da383c05a8c9723a232b228fc21706b644a4163831f22c104762b083210d3a0dd409d85a5023a45841ad8ac301461b84443889123b61f6c37280ad292e138494792730dbe147a372c4f30a7e47548a280dd08de323c03286e38c2a2292370ca2b1c5a43e4a218c8f08f24f3c65284d5223a4d3cb8f863703d1047608e84f306ea0c8442f86d1110a4a3c95994970d6202b435446d18dbe1c4c364c8cf04811ac67078aca823b0d6c321885f110e4a4c96392bf023a1e1a354c53f0146120c8ea469d8642085c163911106b619ac5618cd3174219ce27986808cd714fc42f88852566383c5659755175107b6a6381ec8c9f0c8497d4627816a5b721f2c49b020e241c43b83e50249188e33c84588c3b221444392b325265f843d045ff809e270a2fbc4ff093e04ec2b0854d19be4474486875b0bf2) (q (ReplayFast.packedGroup 6 0x1cb4b908c148523217c44391db053a4e6c1208103010e06041bc97f1209622249aa85630906338c07e8291084a45a2148c29d03021ddc42f888723b64e6c120813b05210a76043885f11124d540c083792fe2040cc1b904b111622c444887db0eee04eca1a8c39133e2d9c2418559176e0aec72996c90512084410982a3053a4444124819d03362d3c1e7816b26663c3c22e81431fa5040e043818106f25fc442f904b11124d5443e888502765abc3bb8553150e37cca238ce324da166c85b8103056a1a548708def21ce21ec37242b5950a5ad47518a7c850f262c60c418189e6217c444935523b20604973885f111221f444292b30302021c14382c5056a2e4ca2342c5af121592143c375027606043b883450ac24b5c14342b59872383c62041a5857e06945c142a7977e184416093410b7a06bca198003038236020c0c85f11124d542798087054e06048ec8c4283030ad4153885f11124d5427982c523b2021c4d089a30302236c61f418190be22249aa8885256613cc399836f306e1e945b486690302184416084890d990b16153885f11124d54279808723b2217c44292b31c1e30ea15ac2a710be22249aa84f3010e476454442a790be22249aa84f323b2217c44391db010e4b0415382b5058a31049cd824111124a2c9aa86df263a4d7460d42c586ea217c4449355306e2dac1929590856b021c96082a706ea217c4449355187a15645dd82b5188238945b580fb235d0ad6043837510be22249aa983716d60c948d742a790be22249aa84f3010e4b048ec8a8a85430d5ca894291893e4a62144c3dd0db1076693182b0839f236c60541a58cba4ba20c0c6792afa30920bec04f01fa041c1bf412b86de4652079c9770e61021e079885f11124d540438db924ee0f42043c087197e03ce07980810ac6259a079c12b0d2a158c040817910be22249aa887d110a021c10b82db0aa6013c0798d7502fa31e454d85071be6338c936887b306e171c1b0818f03324052079c12b0102217c4449355010e013c0c08a9b306e2ddc19180f318ce1c4c27f87e6830304ac040885f11124d544428b5909e6021c027873306de0604308832303320af41028a0712d206c4032831d024a0b3c3a6412b8ac602040bc906310be22249aa8087009e06940be8c7918f631d454d928b19c60a8c3c18143025506962b1808102f2418c42f888b116214fc02781a518f631d454d975516ee0c8c0798c670e2641e43ab87830bc60a82079c85f11124d5444391db09e6013c4678107120e1b7c1d580f2834b020402792c1154e31ca0c0c4f3117e55f45ba412b93f6411a043d8250256021c0278081025a06041449483119d060642f888926aa21f44428553009e49dc1e8817d18f631e41ad872d1c0e5c8443d8c5082fb13cc0be92c10b9505f6abe8468825727ac2bc40878256021c0c0412bb04a04aa043c17d245241843868087064602042a9804f09e6217c44288871112476c9aa81a518ea31843998107120e04941f283ab00ca50ac62541a590be222c458888926aa221c8ed84f30e1a0c8c027812d154e319c14b8107120e04941d580652856314423e83ef1d721aba0bed767025713cc040804f025631d4abe8c7282570204027812d02fa0d6c095417d8ac60e2a043c08702fa060642f888926aa36e493b809482fb021c9148081009e217c4428b5902fa217c4449355110a4acc043922920c20204027927713b505f663a88bf16e504763b59360810f04740278081010e31cc1bd812b954e31ea043c081058a13cc08e804f025a0d6cb628887258e021c1bd812a823b013c040853f023a31cc5ba97551531047608e8081058a13cc027812d0ac60d6cb628887258e021c095832d0e6e16ec094411d81020b14027812d023a31cc5ba82970d3a434208ec081009e04b4162811c825731d45bb82a9225104761ad804f054e44a2043c35b009e1c54a458b728103020404382c1063e578a043c08125ce05f4040812b057e047429f83751c5a06045318ba912c236c404386071705060615f818106ea34f415f8acb158e394c370872d03660b3c12092772b360c620c0c53f00d60a6c0d998372aa21f94237880d03b2178c32e86ce82fb04ac040817d0cb658441ba919305ee506a0bec0810256047429f83751a7a0602095c11d010204ac97382b0825705f408e8081304a4b9c29f8ba909e60a4456580a3025601ac9fc9551192e1f9423c87d9195a5bc406e417d81024b9c0be8321023a14fc0c0c4f305ae1cac6b2888511122d649aa82b5030260dc2fb417d823a02040278375304a1a740e7817d25ce2ea40d98acb014601ac77f81a51cdd073e1588db907c24bea0bec3750d3a04ec08e8081084605f432987710d5a36e444683450f260b4c4128407000a044c187417d87fa028c0e790e700d605f42fbc95f11b5108e04092e7010204741ba869d2bc613cc1478e2d0a7e0b5c1fe80a3025617dc4b08b8325da183c27087390eae525c98a80ad0846475423c8b888bef04741ba869d0ce60ff68348a6285af2b1c3408ba4856b22fc53141cf9e52069474b412ba1f2047e8b896d8823b0dd4040811d063e564208ec37501021a7408f828f057e609442f88871112476c43e9355023a4e6c12092c11be649b437d885f11124d54c1b81cf056a29e208ec081023e0afcc1283751c5a) (ReplayFast.packedGroup 6 0xbac08183750e6604d41ee93b706de0904a4388e126360c5c167939f14ba4d54b07899309fa2df209ac3fd02070bac07b8047199a04d41908102826b0d0c00d410399960dd401a832b05a21a740818035173a2afc14d806b24aa39b409a8cb485d7021c07b4103872a408207bc047006a0bac0818363064203da175c047006a0bac6b993fd15c24b0456f42eb85d60c8402382ef07ce0f0c58242efa5820f9c50142eb808e00d4177804705d610542118b451282251446d44239e725d7220ac3e716910bae02383cf25820bac5a343fd917e0dbcaa98bc887cf04c44179421097e45421b1c363167a2ce40918b3a86c70d8ca0a93c519910d8e09897b719950d0e6668359186d0bbe1778add15c2245448c88da85df0f3ca4d8ba8824722fc1b7931b11c2521a07bc0e70246039c17780f7097e131426180c519990bae44a888926aa13c49fc8a4e827b0d640734103973a2b64a0a8b9a81ef0d6445a408195060d6455e404786ee53ec08192a5006a0cac72982f302761ddc8708c7f01ee0f7409e873b0f5e38b4023868310fe181c6fb804d03a21adc754808119422aea023c3770eee4a9401a8103065651fc72982f305ea04ec8708c7f01ee0f74a7d813d2d921cf426e84cf0f5e32742b780bb008e0d0c0e841c985fe0c04179939f2651040e1bb8103057e108a081c03501ee0f9c0b8836306ee0e7417581030eee1ecc83990210392405417f824f07f90bae01a83770eee0baa1f3d2a507cb00d419542eb8f6603dc95282ea87bb021c5cc42eb8aca0baa1bec019001a001400a83e486c74a9481a8adc82074a9430f84fd02050bae5cc8469167103de1bb8e2d254a1ddc01a80f704820bac72996c9027a0cac17b82f30f5e53ec334872906c61f74341865d0c0e097c1be85e3010e0f74a188b9a87bb50c455e8ca319160a6c22c437d8d9e10d42e0436385d604ec1bb94fb0eee1ebc07b8c7f0e7a1ca426e84cf1ca64a9401a832b05e60bd4a3f90e1027a5b241208c9d0ade02ec0438047068607449db8b9a8687598c1a195ee808f4a943bb83772d12186402383e486870ee420542eb81ee0904952877706ee00d4175947f084a05c43d9834329f60e74394828f06c617bc08c943b0c3216cc2d8970127fe11ca1b1c56505de2cda1a1c56511450bae07b92a520c903de952803501ee0cac370813d872a25c209ad6e52cc5048e57f83591675046683983952285040e952837702320f7430c9605273e16ba07bc425006a040c07b8b3714922b6ca7e885e81ef03dc56c9641148d040e0b8903481ef1cb4752853f25162b9436f931d15a500d6000849f057603ec18f81030a9e1dc407b855b09f654cc17396ff006903de00081030a9e1dc4b188ab701ee16ec07d831f064a04d41ba8b390246006a09ac0010206153c3b89631156e03dc2dd8325026a330c6658b391c1e1ccc1b7813b11c2529c1a14135820603ec39681052c661052091c72d167a2cdc1b78e0f11c221f498d9639288d040e07b85bb01f60c94081837506ee5bfc091410381ee16ec15d80fb063e00041928103089e0cfc109813d01ce0d641ce816d168a0414396813502da5894b19898e826b1cb409a8b48827b13ec2a38dd90eee171c1f387af2a6e30b2081c5bb01f60c7c192810301ce0d646668cc90e5a041409ac36f19c63f749d24103863e1ddc09a81030b8d04d607b85bb0eee03ec0008325027a2ce4664813b21c20d6409a97ef06f904f6082811b198a1cb467187c1119a4d7c1b140f7ab860baa01ac3e70eda35e42e688f9049603dc1a18fc9027a469c01a95fd106a571410340f789f6156c24f924f01ee003c93495c523d6081a175c5bb01f60c7c19282eb06ee5bfc2e5801a85d700040a782eb0b8e16ec07d831f064a039cc1685cb86b204c42fb45c79c5a250c6d885cb092a195a175c1310b7603ec18f8001064a171c07383590bee13ec49781050ca6151c175465399aa1fd466742eb89f638b40a7872d19c64e943ef86df24120f9c4c794990a6a0bacbca8e488bef333466483710e6613e49ad45c78b7603ec00083250b8e151cb1686528b8f1ddc0a785bb000203ec18f83250b8e1b7cafd95370bee518c3d794fb27261a3426e91e88bef17dc329d83f199117de08294b88b8f1ddc18f85c70001172e15d84228b8f0d741f345bb878603ea20ad45700010f9e20a923d07cd15e605e8d388ab32d945b38c390be2305a234c1b306da43aa1eec61f0c3215f41ee4425857e0ddc211c17107390f3e09883ce87fb215c83143e59c5a1c5a1eec61924b60eea1e7c36d25fd0dfe17c932c86c31c1c6db431d88863684222431989e655fa16bcf1317f909a638694771b560c84187897f03e609a2080d0211ece0a1483b40ef820203ba162c1070ff21fec94993551b650ad65438f3915150a46386817c850f019493240478cc6528c02340e3854602d407141cf88f2315a0bec189280503b653383590561021e1e180ed0ac6259c076804f010e26044c28c0f039e021c076804f0ac605e442f8885181e59646048983130e52a40be8a7726e1060672e904701aa3ba2076c3c3010e06043bb80ed02070de4b0e87af0d060f7472f8e5281db040c043818106f25fc442f888926aa5abc1488c3f050e49dc076429dae420902148c10310be221c8ed8087053a4e6c12082911316))) (q (ReplayFast.packedGroup 6 0x1b7c9d08240824f17943ae40f18a92156c9a0860b01e2097c12b84a1085235ea078c5490ab610ec2158259030e084c19b92d480a700d409a81230576014c0cc805f81e20a948e5982d00be36ba078c12303320aec01a91cb01e213ec2a381bb1022170c2e885d504ea080a078c12303320aec01a80f11a5e281c1e994cd2d3a58aa078c1990f0a017e9a386a880a704d4029982d00a6048c09a82bb006a4e540e4405385d604d414e816d006a048c15d93950ab60a6c102819b024e127c27d80f12a6e1b4c1718053041637a402f922e824f09043908115024e0f94374829e840b0a7417a835f05360bac09a816d006a048c15d9395040a4d041068a0707a617742ef86b1299a097c15f88a10c7e09041a183e50a823694b09429b85d604d414e816d006a048c15d93950bc654e417a835f073a067430b85d10ba60afc120812705350e7617a82eb2a72178c09a829d02da00d409182bb272a15241a184fb07390d0e1af8241022a228414dc34305360f965438c39182e53cc58143dd8e4e0c7419f439d8ab6127c4c793630b5e5a1400795fc86c70e9c1d2840a8687150462081072d021cb43a4431780e6570217ac123006a46ba175d1cb02690b8e03c87fe81e313ec24f855b131e4d8c00780f12a0a20d410542bf931e4d8c07891ec853b048c01a9678853713ac175428186da293a0d2d3b50ff504de18780f5061104d609a8123057600d4af1413582460aec0b882f48247048c18b8135026e298c0d28b9b02da2b7c09883dd17521ccc0f1866907821ef45c441a58a7e021c1ee8adf1752352479c846f08fe06945d241bfa55a4dd209bc13502460c5c0df816d07ba0d0c01a95a7026d06fe09a803507ca0f9a09ac123026a298c5d08317037e2ea43998281173605b41ce42818a7e021c2418d4915bd06fe9528123026a298c5d08317174a1cb40df816d15be30741b69623053a2e0a0dfc123026a298c5d08b9b010e120c27893f115bd04d60df829b062e048c0b68281068600d40b68d73057e2b6c5708e0f0546238472c935506b22b3c09a91cb0482142c13542bfa82a2e8c8e594f317090a6e18b8123037e05b41408343006a04de6b9813715ba2b8408d8362826f551ca0a81370ff64ed45d34281862e06fc0918035254a05b41bb92a3297660d4267828105362b72140d25522c6439c120828128c64e4c7ca429b853602c41b695451f450a6eaaa8a38837f048c18b8171037e021c5ce80352bb906fe952831702e2048c0438b9714ba2e643968c1d24aa0a745be41358e2649cc3ab873924f1048e20a855b006a048c2818df12cc2402a091c317082a05b401a8123057e0a6c09a806b1d2e34a48054135837e04d214dc317006a10540918393306a402a091c16d272a106414d812328d60b8a20cc419053604d65638acb09f204d220cc16d053606fe09197b9037d0a6e14d9118882b0f9c01a83750d3a402a1f3c171062d0f961ba941a87bb00d4b93439da6f22b7a1b1cbc9282a238456e93b5159d0d0e531862914c90c5e01a905485ff1ddc922834485eb00d41cf42eb8e561ba4b6f9486837f0ff456441bb89f6169a023c857003500d6ae18035008e06b60b6961e826b25b409a4137826204dc5b384d716d504de841891b2f39049e12081152a7d00d60238035026e0e540938321035a569c9528d730376472cba5868f037e2b841a58ada837f551c3fd935526ba2e0cc1f8b5e8377294c531979d147106b601a80470ab604dc09383210a0606ec1ca91cb0a92471c03f81ad0482045408381bf00d60a6c72541bf820e13b46b1841a835b337c0d681d105d61d445ab41bb837620dcb30857d0e725e643aa4127824e011c0df82e3b05a09020dfc127037e011c09b8395094e0722168ceb31d4e12a47284123949e29340918a4a8393472c24a865d0a9219d2093c1bf026e00d419581c90482049c6b981072c46258c56e4127826e00d419581c9048206fc1718047006a0cac0e4829b072a0e4401a91cb0a9201fc30f82d11d1a049c08c41c9872a0e4402384fb28c60c0c0e482eb88664f7a171c10709da358c1758a4885a30bcc90d872705a20cfa0dfc047026e0e44a7d84cf281204dc1c894fb0e7a133c3bb87af008e00d419583951bd2478c346833f0c5627e209bc04725d6011c01a8137071e2f2c12083e5037e0bfc18082e3178a0bd2171cbcb04820b8c17ad21b08e50b8e1bb855b0a1e540428080c30d1e1474b3082e2837f0f940238137071e0ddc01a82f5037e48742a48577090e030ca7142f5a43a2f2c1bb855b0a9215d42bb84c9090e030c34782f5061a4f2c0dd82e285eb0cd419983310a6e10ac12b4137808e00d41f2839d026e0d0c18b82f5037e4e7ca808fc086870bcc121833e862f011c5e58241006a0c5c0dc8003179606ec9e5857d23960f142394317862e0e74b808136862f011c1f291cb2cc50bbe5a794fa837f06ec0dc81bf0bba4d1c02f91ec85d7293c5268de514950b461258249089504d656183fd1589040e2c082d881ef06ec0dc8589001e0b62040c79b14c5011e17580f706ea04ec0238035020604d4190801b0d3a0b445cd8c35117e0dbc0d9810510623f2c40b8419041e020486a828b057e19bc662408185360202168c35907fa2d8a09ac10305d600d409a8b9b199222fc41992611c4a2af209ac03501ee) (q (ReplayFast.packedGroup 6 0x2eec5da805d175d03c6027812d254a031a065c04f018e0f8497540c781e2047406380cb0562048c09e8bb7271e2eea091c0cb018e03c402781a503b2129c091847314e9076602782b107c21c845d89078834b047406380cb01e20ac45f790831765032e027812d156e0474078877d07962ecc5f780c717e60dc4a3240c7823a03c4027812d034a0764063850f17dd031e0d282b1009e04b4078811d03b20b5c396940f08d2048c57680cb009e04b41bc83592c8e031ca5f810513ea0d2446182cf10560bc216bcbb31bb22b8a0ecc2b1027a2ecc2618bb6834b0474078804f025a1df41e58bef17662bb4a0784690196153c1e6411d81e2013c09680870aca04740d28ae303b2153cb8741a5a672047607883c3176d03c6027812d08b203c45f780870aca14fc578857b023a13cc16b40f188b2013c09683bb034a16a422c83bb009e04b4b578bf30b5e0f842d8800106de03c22d8c04f025a5abc5f984f910e21a0453845af809e04b4b578bf309f229c42d7868110e116be06585ae8b5311641dd872d05624edc23485a9019616bc438941d1d462f3a2d7c04f025a0c7c82a45a988b20eec027812d034b2bb4098872d05b6069441797ea87770b6c027812d010e159444a888910fa1cb42d4857b1246247ca2392c51be61b7c07e85af15ea0ddc2d8972510e236c4a0e83bb15cd16c607e804f025a15940439461308516be04385a90af6247449088da8b53013c2d4812c8af70f3c158456f95da50545f9445988b2130e09183cb0986230c8ed939a89870f2ca2e812288b31164261450f9bb22bc2261c04f07c229ac23483cb025a130c5788a75282a2ff41bb839b0002204a261ca6b009e04b46ec936910d2134408384c326ea29d2261ca6b09d2126c3ef8b5327022f7222cc04f08b2013c53a83cb282a11cc5fe4459979604b40b683e115e2129c09143fb864619aa065c561093e013c043812d01962ecc08d82b10a9e0dd446887712af1032e7518087179e032c1fc804f025a29c40368e97063e384c43840cb810e2f3c1fd82db010e013c09684f914e225cc4ba88d10e5a3074b07941d17da1f7c438857b255e03ec5ed8b53171e032c6df43fb810e013c0968a71179e01b416d897312ea23443968c1d283a2fb443892af01f62f6c68183c91ea5048e234856f08d20fec51d8469009e04b42a3812287f711641fd8a6b098605b45e043fb898613ec2a383cb0a1e11646ec811b07f62b8c438831f06ee564460e8aee8a1f130c2878af50adf25f422c450f8986143c2b7982d15dd15be1e5897d254204b2287c4c30796143cc0288e12daa146e57a816d08b1143e1e584fb27021efc5f0872b300a238494e44c38262130c27d8547079650544c987fb2ab22f842878bf9091e15c2287c54709f6264c3fd84c307965054098955917c21df460e96bd0295130e903847282470db40914473825a0ddca5d84fb0a8e15c40a793932bcd11a61208459809e04b2212c72d1c29108ea93821b046a443220dd0450836432c114908c8837088411d910c8833021c4df4415809e260a1f3c47b08ea312a1f2c33119dd0f4e043801a873b0e7475b823f1edd0e7611d82391d850e5e1cb823b04723b8a1cbced1047e40421c4c22721fd0dfe11c822721190d564fb821b20650d0e1a1822d0476410a1a1d003046a4042182c23f22910bd676b8edb045a3b42175c0930132478429b42e38676026477e42bfa056497c70042bb85f60dfa152d21506090a76a2d929a853700d4163405bb02641ac02d423da02a41d411e8ee88097012c532428189ee50a213ac6ef234909be0988bc32a8d0836389872e834b0db40d29384841760b45ae42038a9e5a4a09ac36f0501048eaa396230ff609bc12040f186ea414202fc48506a900d6ae180348023004405e8c2a80a717c4649403580be048c0298199057600d495280f10269017e09a812300a6066415d803500bd03c6106850301e247c2029c13500a6048c15d8035041a082c1018a89160a09d4ad38c3a84eb53cc8924203826a082c09182bb006a08349ca80530406569c5a48a4d0a062d0433782a3222e37a43474203826a082cad3820b026a00d409182bb07320d7c8a7824113121bcc101420b806a048c15d8135041a4e540298275053630fc58283712c46082a14dc053026a00d409182bb272a083413a829b168a57c409896f509ca5024329429b8536146c082824119c613ec3ef92b31c1e0e2214dc39906be519213accd5188658b45a4420d82da0dd41cb420ba81a09020ddc5890c021ce49834053826a048c15d8035272a014c1cf850302da0e640dd819901e308143c085790a06081407891c6840b1804bb441bb826a014cad3813500a6048c01a86f305760e7c0b693950af206ec101c0350dd6518c15d8399272a156cba58cdf01e21a3c0c1919b1c3e18d42cb8533066e18f20ddc1bb006a048c15d813500a60e643799395073e05b42bc8503238e03c40ce81830c6a1524120855b040a096c2148e1f0ca24b5439a83330405081601a8053026a140c09182bb07321bcc9ca839f02da15e48e380f1033a049c0c186350482084c1988bab269e080e86686dc8377048c15d8135006a014c1cc86f3272a0e7c0b685790a06471c078819d030618d42a4855b04aa5d2c34782491b3610ac29b8333024e18f45d5934f0dba) (ReplayFast.packedGroup 6 0x570c02e409d84b2380402e40139c5a00d402e8187030641241c7801280ef01dc0598b01013a30c40b68bcb05ce027461880b3160205b401a805d187604547a6835b1f6902ce03b809d186202cc8e58c14816702f404e8c3128c611bc27d803500ba04c454280a300da308405980df2ab102f601a805d150a028c05e8c3d18523d342a1837304dd02f6542804f181200d402e80a3013a30c43bb80bf160202f42ad904b1e0e090427d899d1e4a0d6c55b8c3a817f02746188dd900ed02f602792a51811027604395b1160101de0278c088033002c0c395ca802700d402e90af22c2088487f401180161e4c052854b0a06414a005c0130016048c00883a5003203f4b1f941680bf21f4b5a4019a58a004e008800b00262adc04e83a51446006449b805f0e323d64a0b84e501fa566202fc00b00262adc04e803500ba265c00ec35700350066008893d0015004e02780770022002ca949533135a262c2ff400b802202fc00584fb1bd1002e00880190a9a02fc1d2800b0752004c2ff801d088a121403b817900f23ba472e80c900bd007600e80190bfe10ec1ec80ad00bf013c04380bc803b0064008854d003a02fc1d2869100be5d8c0bc809b023a0a3c027811e803300d40058019015600d400880bf074a0ea42c885830a9a0762091c01d0282048c50c4141837a00d4005801901560522091c01d024628bc04383cf127d048e00e8123013a2862091c01d037a021c29f8ab7127e28cc6a481e308de19a4232409daa660046027809d283e00440a089d5006a02742c885830cce2f42008c011024600d42c885830282199c5e8809c8023004400e94af1399048ea0f809c802302742ca801d0b06050438e80bf074a0ea4008848f08ca15245e8831d2322443c32e86b500ba086c8a640118022027405f8591074e162c34587a6802302742ca801d0b06050438e85910b1600445e881492396376433396a3135a06f409189c904a6075a04ec177003a05040ab85950b061c74043809d02ea41e20dec01d009e273204ec17702ae050400e804f013a275437489cc82ef17fc0abc03500ba05042b28a1f06b6007450c888f0b2a160c38e9190828305045dc8156802302fc2ca83a70b061e9c00891e882832adc02780bf00160e9c4dd814117a205248f486652a59050602785ff010e593449340bd8282249a00ec0bd02ee17fcad3801c82ef02f427981bd042a05dc5ff88f282ef021c00e958f017a098c4d6847f00da158c005801300f202fc0bb84891cb5098e10a93190379085605e8215009e275a10ac01d122e02fa0dec1bd003a02fc1d283a710da561c51b41bd809e06f405e8087124d06f600e80bd037a2ee44ea41bd89e60dac94a8d1711ca1e8c3348465064e11bc056845f0ad5007605e8077003a03f41d2804f020e04144dd9211130d01de02788f2803b004c00581bd00ee02f402789c9129e01ac00e41bd817a02fc0058013037a019403c85050c2a0d8c237848b0bfe49d427991ee837b02f402789c9280e007600e85ff24ea1f8a00ec0bd017e0e94005801d13125acc08989ad0902121c727411f91e627244e189ad023e46c20d2c23b213502f647b92a5017a15e469c8035001600742c18113034a06bc0d58321037a09a4a3b816103e60e620dec583006a02f42c88667006a164400c8215001602ac95280bd0af25d8c1ba81e8834b02f42c880350b0606f433381a4837b4a9405e815782ae15e20d2c0350016006405581a4817b00d40058019015602fc1d48591074e08540de89ed017a0ac423641bd8b2200d400c8215001602ac2c18375037a052c16081ab034906f60de86c10d6a11920dec591006a006410a92a50016162c2c19749035e06f419282a6837b02fc005858b002601dc0de826305e2123435e82d685e3004c2c581bd001601dc2328d5324ae0b5e0e8895085631acc35d814a84bb0d541d9425b8aca006a0ecd763088a122433341a58b22006410a80ca82973bbc12d805c829302fc1d283a92fb104b6211952721ee08a48a441239c7a00d402e8295052e241208ecbd1017e411c83a804f11e627244e184830d4641c483984852d0d03c621d91c681db0b7c82f902913ba40f2065c25d1afa0172063d50b2e9e1694453405d80ba031c08e80ed12e6052409180f10276032c5d983a524e61bac26d8739233503c602e80ed018e048c08e897301e20524096856f056104b61d28f231081048e02783e10292017407680f117e6013c09692fb0245032e07680f1018e0b6c065414981da03c4063804f025a0c84065c0cb2f12052a076c04f025a031c2b2978905624a94076411d818e013c09692a5023a05240a5c05d009e04b42b284691766042c9b8804f07c10526027811d07c20474027812d0aca01745f981230c9e031a091c05d15da505439983712a920ac440092e711ce51b45f6411d818e50dc08e820d019504760639437056203b604383cf25822bd2065c2b100ba04f45d9405d818e013c09685630796032c97c816d2e96569c0768d9301e21c4c02e40ed809e04b406391cb2b4e5d2c065946308de4be40b683cb0ac60eac21980f100ba0c84c24871301fa1d5c2f180ed0a362ba457788c915cd03b62a2877d0262052c07681490fde217408e815514d904761e484f707e903b60618cf51f5e1e0c7d5405d8efa039c09e80ed15c6))))) (q (q (q (ReplayFast.packedGroup 6 0x18f610b899c8c6b085c32446298dce0172253c4a700b9186610b884e8c2f085c412460d842e51d2238c47100b9182e10b94948c0f085c81f45ff842e51e22fbc2172b9917ce10b93b88be3085c9fd45e59d9e01722efc21723b9177610b89a48ba7085c4d345d1842e33722e6c21726dd172e10b97848b8f085c6ab45c3842e40c22e0c21728b516ee10b8e108b63085c8ab45af842e55ba2d4c2172f5d026610b80988b4b085cafc45a1842e57622cdc2172b6d074e10b81d28b33085c3e74597842e34aa2cac217241d164e10b952c8b23085c44c458b842e3cf22c1c217113515ee10b8dd68af3085c4464539842e49aa283c2172429134610b884687d3085c8f0425584aa0172128c25100b9066e0cd805c835f085c0d7424984920172127c24f00b90936126805c815302a402e424b84960172121c24300b9084e109805c8333066402e41a9842e06a20d5c2170355069e10b81a6858f085c16342bd857a01721f1c65d00b9097e12f805c833b067402e425784ae01721b5c2170ccd0846108805c850f0c440388203035a0dac04f844d07d2155c1f18c710e664dcc27681070936237c47091db26aa21544839375024a0f1c1d5828718951156462805c87c7027c2ab874107c50fa627681070936121c24883e886d701c41018311035a027c2ab836b07c505a60b4805c88a7199402e436b9b8e12441b58c4a87c7126c20292770fbe1f046588507119a0eac1e38df30bc60f8c62585010922102a1dfc077003a02ca1b5c50306d637a462b436b820e13b424d83be86ab25aca314203809e31820d6c0710061027e0278c7480e300d402e8311003a01c404f807706aa334c0d68b4106d6333c28191cb1bd2080c41f436b944e03fa1aad53b2bda4d2c0b2d0cd07a1027e03b89011586240c562845905ce2b0407f8a4880e300d402e801d00ee0c440b28355149205b4038864f158101c60b68035158a01741ad8071013d0d56a0a8ac482cb05941aa9415006a01741ad80a323963cdc2298b1c86ab05b41b54165806a01741ad877d0146152422a8b4306ea04ec0b6895d02ca4bac76d84d106aa54b43dd824088ab00d402e814f0cee1fac3f7920926aa526405692032e964744668960f19210c46465803500ba06dc662835b08aa0c4459b4455919600d402e81b7198a0d6c29c8cc706de115414a8ab88a73232c01a98248a370bec17c821c8a1f4d2417b8398836f232c2a881b727da330c6dc9349048212e636f8978836f232c01a805d00ee0d5c55b801a831f06dc0c743cf806a017425c84a8815700ac05583cf011a0d121c4c48b0eb508666dd8389043608646c243899b8a08846bf43698a7208cc10d8e38845700d41b485bd1a4e15e483d851b0e321c34902822b1dd20e4c19f422b806a143c28d857900ba0e24882822b058e19648c64389806a0e2402e4579806a0da42de81ab000a15e42a588251af115e601a836920f61c6438692050b7a2b54011851b035600146938825006a01748c983930adf3ba411f90748a7314e471d456ba396187a29cc2271ce9146e13d803506d216f40d580051a4e0174412909686d30da401a92150f2616e40d58041282e001469b805d0482209410e44e5809a2e021b4c035242a1e4c2dc81ab0082505c69b805d0ee209041b4838707264f621b4c0350f2616e41b444a9848207e60fc84e5046608d479f8f4509523b32287c0350f62143c79e87928a1f00d44cc80350f6200143c9882505e600d43d89080870f326c1c38227205a3ec4254903689cb168411f8e8083f33f3c0fc82371fd645ec254918a874746048598231223d0d0e1a1905f201208c481e420381fa041cbed824081ff04c427c872b0aae0dc414994df169655d4b1085110ed21d9c46080ff10aa1d1c3a5859b0745002e005820289bf002c7d944db80163f12177c00b05dd0fee00583fa80b3002c02c4139801604e226cc00b09bd05ae005816a8987002c3b944c18016283a257c00b22a5005e0058016894f002c70f448d80162fa2245c00b269d11ce00592dc88db002c26c4469801636c2232c00b0981117e005948888b3002c7ef442380165d1220ac00b2e510fd600592d487c3002cb5b43d980164aba01cc00b00710f3e0059244879b002c30643cb80164e9a1ddc00b26290ece0059296821b002c08643a980162d3a1d3c00b0c690e9600591ba86f3002c2cb401f8016007a0bfd4872aa605fa1b5c0350a3e01721b1c8550a71014e0298ccf0be6323a029c5ef00a50d56669925519a10d261ad801a864f16142c942ff847e42aa0e3c23b1d26071c87242f19de208ec79342d786b6322a158c00b05fd0a9e8b590af03aa3a5a137c26f216a1e24890426f84de08b411d913e84df430c11a909484d300d4acf425b806a01741ad825a84c742e486482352131096601a8f0500b9007616d801c84a7483c065422fae765e2c54942259b32346c1178dde843b24a40ec821d042b3d2c4a38f4083b3443c7e684a9220d075e6dd81bd9bba087468c41778996136c3ac415787e216643724149849e48520a0c24f03b6349a091c035023a017208fc11f044212ba08fd0bb044e3bea06fc0df21763bec11f90ca81bf037c112918c81bf08ec06f411da0c64054110903881bf08e47a340bf9b16363429b40bd8cb60172009c013082a060c0c490f08167) (q (ReplayFast.packedGroup 6 0x34488940838172020c15e8161a812064427d81c881bb175c27140a98152066a041c0a1092a569c1058191058a02e41f183bd010602a421191e5051e026c0c6816102b602b42a4855b28c615c48e584c9097e03743e9886308e21b14319854115e6161419f82d309b5150634993cb0a1b1b94754845108ea09c2238c0a1058a569c10591cb097e1254a3185490d723d6cc1887bd08861b9420b84512f9609c2211c19101721254a3181c88107472c05c80a102c2020c1f18495088e60b490d408388e2107c1f18495088e1524a2095a701420b140c680830196061cbde80c100061c9c16a832d0846518c9a3951f061d108e24a8501084622f21dbc1870b0e163c31883b6897f013c1b340b9814202e42c9815b02c260b42a484950ae2472ca8c85310e4e01741a240b98142056c05c8be4882b052c2fb809c86e7013c1ad8357181902e624a9463014202e42a48373001212fc01f8414897f10742a484952882111430b83b924363bb435a87bc86e710742a484950b26472ca8c42c582da4872050c549092a028420e91cb196e00d4a049463099a47a490f82c485b7013c62642c58b265462028c41d0a92014209ec2db027909c60278c4e8143082c0508dc9018609c40c88549092a082c6568a511f4e11d464b4271809e082c0508dc90186569c24a837304e212fc39592db18ee126409882c51f4d0dce02780a10a92082c58a8b2b006a294414a8623164109c624a820b2ed61fac1388451026200d424c80a32fad09c61b98d248143569c24a946323961c54356850d07a215041388b1f020e0d6c050427180da028c1ad82708d5b1ab438ad21d006a05ba356c49528c6569c1d8c3d1053f1ba43564191a812133c2a484950762220c0c84275a35a17da0c6c32f0e2a1524ad3849504160a7c90e8a5128c605b408a872107a21c5c1ab810b1f863fb40c682748e2f01fc38b835b020e393437f8fec8e2f2c140308a88853f569c105982d053d0cbead38495041600d4197470f91420b8408a80f5131d0a7e3908115009e0f447e8829e865f0cbca3191cb009e1c3a38ac49524461c541f18083088e01f45f386ce8e2b488c33a858b088d1c3e390807f1fa20d9c74a47098fe21c24842823b21f91c26110822921551bfe3748e768dfb1be46bf86fb9b2208d46c246f98df208b411d8dd48df337fc1188dc48da714b429586d3202e37f2373c549092a026418e86e7011a1baa379c08d092a152404c831d0dd700fc49946e78132152424a84490c2e502428084fb13291b967508eb30f063aba14fc32f053d1b8654d941515311b7626694088337066c12f4645845a38fa0cac64501a2033c8a68fd3212644dc0ca91308c8b19147a78f851f1e3da40ca8f888c8b036c322822d1ed9187636e913880d3187403442f58dc21b9417a8e608dcb08c411a8e648dc33a24734822d1d3d1b7611d909287c3107432a83e085eb08ec73f42c98dba0bd411982c88dbb0bd481e82392005009e01380e68db3021c63546d39c3a386c29b46d19ba2374c29b418586f6061214cc0871525015e82d8edf04724032028c051053201e2028c05100ad1876068861c80d33b0406d80688d6f013c5ca46b1845e1ac4b8f81cf88ee073c54a46b186225c7c23b46af809e2dc223bc47718aa11ec5494477890611dc5474193832614c463e46ad820e19f48eb81448d53170422546918026362230ed3ef1d82032478b45c98b720daa2d4ce090b3b34641198ddc8aa7021c62f44d78b525b221dfc04f010e31b21a8c5b903560f8a143c5c1088506b6074909681cf16741f585c51139027e04f8071006a159404380e706b606b449c893b16862d04bc488db167d06b604f80712936027c038803501ce0d5c03b835b0a7e15942a98cd32caa153cbc48719239222144448cd110fa4d544c98ce309fa03f40a18c911f8e53ac43d8ba301f633fa073c09f00e256c404f807110be021c5a187330a7e039c1b7861c81cf027c0388087006a028c524409f809e06b4604828718e60d64073804f050e31cc04f808703162c42143c04f035a302404f87710e660a1c0438b1102624b7c1b88f390ff21fec638929326360d4463084e71a8a58e455943518a9e2fc2143c3bf035b013c04f869118e217240278691164e027c1888287093e13ec2a381ad16220d4438c8fe102761dc4bfb435198e6151c27d81b518e106b6188804f050e06b43488c71013e04c41a884d718e50d460a785470e3205bc1a891c88d23013c04f869116221aa4a4d831106aa0a1a354c04f0d222c4404f898d013e013c6398763009e1a4458892e1013d1a46027809f010e0c440d6828730920d5407e8c732396312c9ba82178fda1f7a055c21701551a3610b87b084a7085c1294679842e491a193c217064d19d610b906685d7085c17542e3842e3dea152c2170549017610b82e28017002c02e429d842e0a7215fc217057d19cebba805c89bf137c02e41a3834601720e4c1c900b90df61be805c806b00d402e40f3842e03ca0c2c21703090fe610b83f88cd7085c8b74667842e4bd2041c08300b9176610b85d88ccb085c4894663842e3cc2088c217022100ae10b802a84e7085c139465d842e2b5232dc2171a4d195e10b8848827304e402e42ed85da01721a6c2170699194e10b88788ca3085cbb2464f842e1be2324c21729d1) (ReplayFast.packedGroup 6 0x1e2194c39500f1096612c8395026d0c3668c8272860b365c6cc8536860733f41168cf6826f45847948239215d03d616b813701ea0b8407742ff806a06bc18f81aa85e30c3416e80ee850f166c14340e78b0e15f407342d7861e228407740ed86664932074c0e901d90b163b880aa856b35bc6a5823b1abd095e12b848309020b5a12bc25708fa0d6c55e42a5a17a3cec11c9172852737247248a4c851f3aac74e82291cf109f68279027044e3b620e4c09903921aa2073c4ff01cd09e60cb827284e308ac6b34221a05e416c110900c84bf403c770823920b9095e1ad8aa284a745648b3823b214d091e1108d4a843f16e402081aa823f00d4895811f0069082e8e787ad0b2a13544f941dd813235ea069c03509f6151c31a831f01a5069e01a83010d1a18d4000419384523d1a08fc193023e3c320c9c37f006906462a58d78831b18c405440ef801203ba081c39d10a503de05880b515f503be07781dc81d3097407b8233045a086c80080e91da903de811822704423b5c074900281df06340c88193006a0b04105833f01ee001c08186db068a14cc09f81a725e21b0435a83db01de40820d3c18d04160cfc08186db11a20d12081c19102e20634105833f05b2064c01a82c1000e17c402d4007834e06a400381028417064c160818d006a0e4c105858b0cea4072105c1930726063409141dd831a064c01a81a3834641220e4c617000a5e320c6c19102e206320e1d129060a3c820dac2f1038e0bfa0c6c193006a06346d0808d040215fc2d7819302fa00d20c6c193006a063414a81b50c2e0014049859b05920b0435a865703863b4c75a82851dc9070e0c98035014606320dac035047a1994160903d1dae08fc8214191832600d426b92e7010e06420d6c6c30d7a01320c9c04f0012301c0e1804f0012301c279818d0026064c60792db0ffa482443388852d8a142460685731805064e0c695a9009e002460381ad0d22303429e818d112e512460084790326300a0d6c04f036a06b20e1c08715ed06d60278c0b09e206340438af710c23ce49048c0f110a532cb628c0c835b002460341a3835a04b20c8c34918690636004818d147a021c541418d809e29ec0c68a89156e06440c68a89009e29ec00982b517a615920cad0490b5e425a0c6c18d03230024541418d809e29ec0c58a8b29764a943418a87070a29fa0bed06320ea08ec80a4161811a080209cca89084e2c12099c3b5263a27c46de8703083e0de207fc54704f903be0d8827881cf02841c4405d867a0172071c47b01c50376029897a81b713b4ad040d3854a0a72067c13301dd033604c80348173193c01a40a9840200d2050c17d0025020e984801280fb062436b837880f700d409c4079a12e095a034c3cb0f2d015606285130a220a4a026d02b04bd009e290908a8013013c00485492b4e12541058027152e2b1c01a8a5109320b141ad946314965e04123835f009a205453040278012152401380552c1623ec27d81b480ab009c02780090416242c54c82c5149a0dc4a3280fe804f00240c895a700aa009c5644055801206441058aca804f013c0048191092a2a6c92a8498802f1b84111400980124872007cc51189e31349588c468013020c0048017051e472c050820b03220b1400784510bce188c138400f801e009c24a94630106002400b828f23960284ad382c50dce01a402a8353097901561e8835b014601b4083829f00aa1f52034c3b105b500be0278c44801f009c24a94630106002400b91cb0142569c10582c507c60af4362807f097e60c4372845104e211d40078e46804f152424a94630106002400b91cb0142569c1058191058a1ad40138845005e0af403f84bf0a1900be20f85490ae2518c21085310992156c2f9802f069e094a017c42100fa106a013c6b50892110c01f944d0789005e36e91e8801f02d4228400982c21b9c05484950142569c04191cb00f604ec00b8655001201a403c800f004e518c1e240279dda152422285ff0a62044c1a39205043a0f4200bc0a90c96195424a95a701420b1410581910106472c03d81a3038604ec00485490d2a156c01586631b420fe4499843f07c2005c2fe802712d241fc1038329060647f49c193cb032a0334069802e804f1254ad380a1058a064404191cb00f6068c054864b0a92156c32a80091266005c2fe813b0cc60f8421f83f91b42070c34a85ff2706036c0138ea9031a00be7258e831d163a1c01780e6804f070c067802701ba077405c40279f1a3e247c380271f090376068912d2275036e8fe80dd019e3e4406890f304ee435a067c0cf01b6086c7be40dd9d5203740c6c21b01a6390206ece431cea09dc73640a9892a569c05082c50322020c8e581a3027600242a4855b031a0afc22484430306486c1f9802b0b7e170424f84fb0c7a0aec1ec83a70ef60cfc2fe815f0d8e43d406e40098a92125400280a90012063420a86f30891002624a95a70416028416291cb01520724041807b0346070c09d8009000a15242ad86550c96185c034803b007a00fc2178d0920fe0fd42fe93cb032a0334069948d1cc101a60348368839300141fc94a3006e185c77641a38dda0cb403f80b881530f8c0d180a9065d03363228e4280f703341fc807a833736ec0cd821b045237520cdcdc5043e37fa0c6c4210132105205ccf7f1cfa))) (q (ReplayFast.packedGroup 6 0x38246cb823b1c5d0a3e8b6823f1e5109de282875528a60eea137c631284d099e1528267047e08ec77a4267909642c2132c08d0c920b5a12ac2391a31094618480ee849f00140d54249810e2dc2031c24900c507c604d91cb001200d401d8e190482000430f826f1e0e1882069c03d05fd018e8e5854903e2018c127804d0296034c90d80cd0895093e2a4824f00c509262a480630492093e1ca9388849307c4124803504970fcc096424983e200d404e808d0b2a52ea0f8c063001258541ca81f10b72082c1ae91c6841700d421d8f0483e300d4c178391064e19e426c4063a546133c39e8063001237a478d94ba80c707c401a81df0eee0ddc55b839900c622cc105939f1212037a031c3771c5a018c12341f1a5461cec26a80350abe07c43bb83772976092406581e911f2181c18742498eee082c2ca8547273e00549c1830f05b107c62a480a1006a1ddc1bb820b00c70ddc1cc94bb0eee4a8c39d84dd09c2133c6ec803511f207a42b886bb27260b1c0ed81f1033e018c15840dd8dca03741474247883600d2101c2272071077e9528b3083a707fc25b41cd86060d0411982391afd0716433845a837b2c44b118202837706cc52a41a7809e27420cdc04f098d052679c8a96822f021ca0a82228227140c01a8325072a01340d385070bba0f3a06ac45906420a42022c6370d8d00963fd9384803f37c400f81ef049e19d4179803d035615fc297852d0ebe0d1a00fc1ef004a007c2c58250804b07bc297852d05e6007c2038346803f147424f801924363e4a00cc025003207bc0a44019803e009408b80190a0e07d40fb8f7103be099200cc02501aa0bcc297852d0a56147400c83690ce5006601280d505e614bc2968369022e1eac00c8d3f028633f200cc02501aa0c0408b81d300321eac3c1801f033201142df82ff0306128c6a38d0f086607142538dbb04ce34442e785db1a1a33e41c481cd11a5035608b801f008a16fc01282ff00321df424f852b0946134c28e84c90b82488c3928f7503ea3dc42098673086612446ee819b02261bd47148d1519d2388406a86a30061044e297851d00ee1b4c3518112833723ec10182b71729045e00f8045022e0096012801f0a0e00d48e5819a8293007c28380350a5614740a48370804b00643be801f093e16fc25184d3099206f40dd92cb03e607c4209849309220ab40cc8725004a38d471741bb848e06ec15a4247837a00643be801f093e16fc25184d503321c949298246837706f400c877d003e127c2df8183094613240ef8199094e1c940dd8247809e3f446f641df803e10fc2d441bd803e00d41bf801f006a00643be849f0b7e128c26984d509924b2c2e381f31ee2472c9e780250e3a06f43c18e2e837b345411f8e28833705e46ad40c9ad362a641518c728033007c26481bd003210040648035238e091a064c01f04aa141c12581f31bc2370411a8de6803306f400f8045030614bc296852b094a132413b83850032114c95c824909be0c5c1d783468033134c2648413003e01142df81830a56128c25284d50a3a141c2e3807303be066c00c83f3076e474422483790cb217848e382cd01910e1626481bd04aa007c24f85bf094613541c24277837a095424f801f0b7e128c26a84c904ee0e163ae871c84ef007c219852d08d503260bc80c884ab007c02285bf0a5a134c2648bf5060216ac2099799086611aa0dec01f008a14bc2968df104aa3dd40fb82f30a0e06f41a34255803e01142df8df105fe134c26482550a0e07d47b8841329ee032212ac01f008a37c4296816904aa100c0fa838504ee0d4436742779be214b40b48255003e011420185bf05fe113413b91cb02f10e266a386a71a150e1624f852b09a6147426492cb049e112213bc49f09a613246b58d6d0d4e1a846aa92cb1add095600f80450b7e0bfc29584d30a3a13247b884130ce6124413b967102f2095469d4277803e134c264841308663dc40f78e231c5e37746768d190d460354561426584ca09dc3d5424b89a6127c264801f2596141c0cd86031fe906f6124824b1fed066e6dd819b087e06f21bfcdc11bc208d41bf843f1bcd0dfe6f082331a010dc633982ca86d309241a3434984ca341c13bcd0f046a33f2132c2651fe23712132c233047e37520e9cd471a29044e83e8d0e803f09940e984910926121429584d309aa1474264801f089616e413b84110c4a19740de81df1b763fd46b385e102260b3655b868e84ef09dc0f982cd04e20d246dd82271a3109de2dc81bd1b763fd431886030c19007e13281d30876007c2cb81f307e6066a00fc1d3087600f41328183094a134c264841106d2066c0468277003d0da60f8835380563c5215ace2f1c1208d46ee427787ae34c2132c03503a61244123c1791aed044e0bc8183093e129401b81131a76091c12a83f3049e3c046dd8d5504ca347212accf30286357a123c1410191074e29584d30a3a13242218445081a102c2cc82548193127c26984c919e6357c11f8227046635bc6dd8d550b724b2c5fb950d19b63474064824703e6074a123ccdb1ad2134c2648d6d08220fbc0a64141848e00f41f983690b2636ec2dc8d1d1abe086c6aa814104ee353a123c2b506a6091c6af42b5856a0da61f982df1add0d4e6d08dba869f08cc88c430386060d021a4c03500461894a13432f8a36) (q (ReplayFast.packedGroup 6 0x8dc99e8d790f1e152401a855b0be6047a035c0090a9202441ca8393022a05b40538063006a156c281974b00d6058430081e52d1e03dc19f84a10c2e09cc04b85d081ef030c133810301ee04d20f2c0a700261b5cb8e83a503210586004829b012101ae00981270eba079439c806a812300d4782809112aa00d2048c091006a0afc04e80050a9235e409cc90f0401024608a824102da00d409c82bf009a098c3c98033007e0bd42a4941923960244a4e811303e22282048c035009a00242a482bf007e027437e82410ab610ac0b086390a6e0cec19b8399012224a20b0c04d04d2027209cc0a70012152401a9049006a18c49a4836a81f318c41b540a7806a029c31a81150272018c2b1800900e203e405385bd0b721e4c2d980350b8218d42bf857d2832472c3448e6b216e00d4157824102c20a643748c19075a310a0b0c1091f6d04e60318563001201c407c80a70b7a16e43c985b3006a170431a857f0afa05b412081612832472c34483f90271058601a80a70c6a09040b680630ac6002403880f90b7a16e43c985b30b8215fc2be81f90b2250648e58689027339ac85b82d102261bd4377879882271bfc09c40f9814e16f42dc85b3006a170431a85810afe004c28184730eae02e412080070ca607e4089838f273e15d2053c55b02c216d42d6854904b20b740538503014a6054a4e975b01e203e421494d10651029e0b085b52d8e004c2be8581091a197c16e8115041642a4120816d2396018c2b180710afe00d434587bd0272029c37481071ffd082e16e81610b6e152401a83950416412404c831c85bb05842da96c725d60b74832870e84b305842da8259200a0b76009857d0b02058424685490b5a15dc01a843b25d6472c09b80fb0ab20b1c77b429984b630fa12cc161053210ec12c40a7814e04e212cc2590069029e6208a871846029c581429982c216d4b6385b7022a0b740b6857f06120e4c19f8549006a0a64100430982c215242da96c70cbe15c4264949d022a09048e580350ab6412438b83091e3105862bf8035053a058420d4355a33a461c11d90c4853b037c01a41c389f6152c2ad876b26c2004c14e863d08ca0ab403c417382e6070a1a0c1f3301d0cbe20f87b8864b07d432e430983ba00d2181c303118e320c11f88aa860723d439f4301895200d217fcd510e5e1c4c92442cd86ea0cfa15ac035056a0cbc12042b7810e2e6a15ac54d13dd0a6604694ac84c7597c131823b0462449a13ac0370b35073e0e78477062109b600f827483f707ec161413389fa04cc1da85fb2ee508de24f9736836706cc124422d809e318a03bc0ef00ed05ce0b98237046646320b9cf47046a3cda0a4cb7914ae11ec5bf409184da0274026808d0a72052484885a102760afc015809102de03ec2688f7682930e4404e804d011a0cdc67883e902e628040a441738df21bea0a4c09d19e207742a481731ca6052404e804d013e1a9434f8539231208b4863426d813a013404686491f91085e0bc8566837719b48514147809e028c150814702622bda0cdd2491c3105a633e91d72fad05261d1861d046a08b485f410b87ce315c2408c4480df015453d801711e200740ba877700de2a5c063974f18fa191c0dd80c303363d5a037c01d147e3c2403740c5803a448a02ac05515320d640628105152600747cf8a3e818b015454c801d147e005c0ef9083152d015602a80c511f6153c00e8a3f152e005c3b5810b2a8e1fec43e87950dbe052427a84f1151a472c5494149a6f62a5a08bc62b0751042e00e836d147d031602a940f152d015600b876b03be4a04549835f02f623ec273801d021628fc24e8d4506ae1b7c0b44017802e2a4c54d801d147e052400e8a3f002e2a4c29f805511f62a6c47881171a92078c54c866917a61ac202ac0171526139c29d8a9b1e260a6200bc01700aa085c47d4055803a28fc54d80c52e962a3c02a8a8d25fa3bac54a4055818a5d2c547801d147e2a6c27483c900a9031624d801d147e2a6c54b84eb03c6031433483c704da2a341e482fe84db007451f92fd04da2a5210bc355042d0a6600e8a3e84db575c54d4017803a005a10bca97003a0b3454a8a3f2bb62a6a00ec217003a23ec14c877126261b7c276867d12f221d454b87c12a76476453d4217803a23ec1368217153509b600e88fb0532077c54b826d24aa2a62136c1df056e2a5a00ec01d056a2a6a00ec01d060609b454a401d8e661e74043829914f6006c00e8359153221ac4768a97152a383c470887d26be472c0a642b585320c0434a829906f6394c09d8777093e09b4a60828884db1a5414c84fb0a8e127c2b088f10dee169c1368a9b06c21ddc09d837b095e53044f9873d08be4364999426d853213ec15a8a990ec637a48e5826c8607002414c430180122a5217fc7a7151d085e54c821724ed0b3651f8a9b0012526c549424d95260a640bc806f147e221c44493fd23b64d541af82cd15324e6c83188fb06b60bfc36f8ce301fa093442b42ffa5162a4a126d0790f0641d412681e91f8d0b3654983c314f601bc444935519c6041c47d854f01fa514418a814c856f23ec15b829928d628fa15bc4b92f410ad638c82990f26364c24f842d062501be44a8a9280d70f2c1d287968097012c037806b15490ac6b47830701dd01be037804a854b430411c8f428523) (ReplayFast.packedGroup 6 0x3462cf85c50d3607541f88660818b127c2af889f04e6070a037c0091acd01862af806f018a053c0b780610a9611848e988dd2df2227c26481dd0d660ab421d980c80c301bc2a480c5026201bc0ef80d109f60f44030804f152e2a641ad939881a303140a7816f0aea01ba062c0c509ae05ba062c0c500de077c02787770abe06141118b13086e028c14f835b048a3b6c27d863c818b01bc3bb931309ae1b7c0b78bcb27420912037c04f02f201bc062818501a217a4082848329962c42082c53f009e2494a248887252604d40828107048a11940bd8146820b14fca24888926aa013c67181211625034603780a3018a05e4027877702c60f7c0c980d101fa041c0828c5f180e153c23293af0e3205220c9c4ed09f2317c0bd8c6a81a3058c03780a3018a03441c6816307be04c403780a3018a013cbeb8c5f08ca252c0db40d187be04c4051804f01a25f5c1508c5f180e119438c931d2f1503463f587ef24124d54a4c80d10249058e18c806e82930c5425d8fc7045e10cc76f41478a7e028c0278b1310be221c444889125264d543ed8b11055e5b640f5813524ee338cb8583d0826b013c57b8105028d03160bc8185018a147c21b40c580de013c0bc851f063231b2037c04f00de00c41268a97026a2a641ad80c4826b013c02a812114f501be027806e823300244f3833f0b9615a206ac57b1e0a15ec4aa40bf9a5a380c1428da2810318bc318862d017e36d44a6922080a740bc110821b03e64102025c0530096018c2b18009239601c404081630c3e59d2040c06500a6012c000803501720c84457802b103a2202029c04b00c6000401a80092396027c029816301aa140c04080f12e61014e8e58009006a1d0430f918725860abc16391288097018c00080350ac6026c02985490012472c038804b00560d6c04080d52bda35e417381631f7e13e4078849b099a0464b3391e8823304d408c8481029104d608c82af0a1601b40dd8b7882331cac2ab8a570f3e0f241b1405380c600d42b18065001201c415480531a6e03c428181630ad617bc08c82a680a715246bc803506b6472c0048035026a140c029861f233a08ec11490c507e6442a09ac0350be200ac0318563001201c415491cb00ca04d4029861f06aa04640bbc3f32e5504d68e3843523960024000855b01720c8417f96e7061e0c1c38881770eba04d427084d52d1505de01a861b0baa1c240e3833d1b2e0cec5004163a39613920b0c35b077d03d607a841a828305d41a140f581be023432482f10662002407a809907d20cec0b084390912177c2b481750282353429b416181be14e407a816105861b2a0b0c0df0a721b2c06f808d0c9214e416b81fd0d8903d607a80de82a70b8412840f581ea0afc20d808d01ea00ec1788cf10dfa0cf419d8a010b0503d620d8265072a05f2050c75702a602842fc860502ee03d427f83a70c7903d630881530b2e03d4b7382d682a706540b1815302c21814308814b032601320cac1610c0a184436181ad0296064e0d585cd00820cc4185416382c6181430886b90296013431b860c82c7058430886cb0726111c283823c82c318440b083990d86037c283844682c305cc0a9c611058504e609c910d047e3c3209cc227032504d6748813529e2398a09ac1d51259044e22f81628213027c048c091233e467434c91428207001409c40f38aa20722053c63705dd02468d191490d2e1a8c8a5406b9ff63ff434b8ff880d30c4c0b74047811a03ca022c045029500b62da80f8800301ac975806b000200b40818bcb022a018c2b18046805b01a43c9400180d62f2c120802d00ee018c01a829909d6096c8368c43151202441cd800116d217bc2a487b702a615da048c07706ea575c582402d81220cac016409180d62f2c000802d812200b40358bcb014e045438795a51fb1024601a802d00d62f2c0538651035216bc00082410226042481382271d8d00b60358bcb014e00d401686510fc20902016c09100d62f2c05380350ab600b4390823700d2152c1399426805b01ac09a85490aee10cc5e5802c826b01ac01a823d012301ac05380350b5e040c048824680d301ac5e580a700261c84391858900d10246048875f00d62f2c01a810303221c8405385af0b1e04d417091ab114104d60358bcb20c9049e00482c6820710ec80f409180d62f2c832839e80d701ac2a384fb0012040ca768127086612d48d08091006a18d430b9426820700d40358635014e0244081812780d600d431a80df012301ac01a85f1033501ae0b680a700c600d4120811500d617040d78009243e049c09a809111d25cd40b04135a696049e053803500d606a40898195072616ec2d780010b82049c2a588d70f1e5cf2093c7210a06049a089c0a7006a06bc00286170402152419740f7840a0eca048c063014e00d42d786791b4e1a3a035c03500c6029c120811501220e5403582d701ee04d408991e50ede00fc3de88e902c3096c0f64113806a029c0b68241022a02441ca806b05ae1c3c07b813523960fe42a4802b083619e421d843f0f7a23a4a4e82d103b25914089827f1f5d04d606f810384de0daa07bd34b00d702441c980a700d615248e5952101ee10eca4e87230dae0f7207bc091032200d42a48393014e156c48787252e3a5e6436a85f3067d01a62a5806880d7029c2a4806b0e42)))) (q (q (ReplayFast.packedGroup 6 0x13041bc94810cae06e4001800d1266509a013c007006a02840028189030e06bc0914007a5ce00d40038375004e1a74805835b056d009e002803500460d4c06f4007800a0a740038005006a199c046841a800f00d405080050046001c01581b9004e1c4c80580350aca0d6c5cd402786ae03ba003c023254a032c01a8657036a35cc1cb839304cd001601a806b0456141c0138041009600141c980b9000e06940828727273e112a022c7570eba1ce41dd400780d600140938034800b01ac01a80070b6606ac0258005031a165c0b9400780960104035806f000e01141a880050319001e1388007064200d41cc875706ee16f40d58005012218dc0844045800e0c8401a80450eae02442de824e80df012c0358d308097012c004804100d602e401381a5059a05c2025c06b006a010405c8027009602ac037404b80960104035822b006a19ac05c80070642009c8e593370eae1c7c1c9819e80df069419f404b808201ac05c8138808300d40358507045602a406980411a6e196c2cb83f30bee0d4c2de808f0a92110c248804b01b90106069803500d6141c2ff8241015208ac02080cd0a0e052c10f85b104390106069803500d6141c2ff80a9045601bc1638241006a141c07481f900824e0c0d5857f012103a611580350b7a57a40d580050121034e054802701a606ec074806b04e200d4075817281d300d4055833e81a701ac01a8d3707e604b4066c03500d602a41634007806a000433a800681530024013803500d6141c05485b90b1634dc10f83510cba06ec01180cd0af222ec1ca8241125208cc10a40cd80d602a469b8035004e08ac203871f01570e4c84b40a9804e01ac1158035015216f432d80ab02960e4c38f40ab80d600d405485bd03560014004822b1212009c1f4964902e102a601a80a9025a0fcc0b940a98012009c01a839502ee009c1c98395006a01ac00381bb0af20c2c19f857f040200349f580cc812302a40a540278156024401a806b0a0e08acc06901d043e034c0dd8027058e1b042228beb0a660d1a069c035203a17fc00492eb048216c41c340ab80d6101c0358091015605ac8b040cd82d6008a055c0350a0e177434680ab03760bcc00040ab819a112c2a68301071e4e7a048c06b006a196c2bf82690122415401a806b0cea0e3c179833e812300d40358d3704b901ae01a8091027e01ac1cf831f01a615fc13480e880d701ac0c98091007a01ac01a855b00025bfc0d085f7011e022c0558549239600249c18241078a052407884c9022239ca0a4c0350122092c09fc06b0726024401a83f3027e11042b3413f80d600d4048813f072607bc6ae826c827f01ac04880350bee04fc0a483f307260b043bd85c90acd052600f803d006a15443058d790ee2065c926409180d602441c9816320c502460358377006a066c2ad8001012215240cf95ed006a425c04c818d1af64e0c0a4419f80de425a0cdc007063e0e7c035819386ea05c2048c035029602641a4806b0ac6156cb7f81dd073e15b40b6800900e2176404881e10606024c1ed41498b3a1eaa088c5370f1e1862055cddb0bfd01ae01a806b058220541cc831f0222066a035c06b0156001c01a831f029206ec19f8d67038502ae01a8193007a060c05582c50ef617220c9c3f3006a04b40cf8192838f05c41cd419f83d200d42f8803d030602ac298833f29620c7cb95419383de0e6c0b8806b830600d42b1855b0002018c038831f0342067c1cc801f03e6064c1f985f7067e07a4162813f23960be430c8e1904822bcc347810700d5064e000831f0732058c8b0414982921dc455b8035032619643268551013e425c14b8ddd1bbe17ca0c9c193029309ec115800705820c7c0dd80350aa2052419f839304f906ee00382fb26ee00d400382f30376070e14791608377001c17c81c3032e189408281bb00460e4c42b41c385e600d41cc833106660cd40eb8b8b24660ad2082c5b91ace18c41608104837706ec17988d1073506ee2dc81e9003e00d41a286190a620b0436085070889069600382fb05e600d40dd81a5053602863ab86bf014106960d28034837700d400382fb05e60d040d2c3990662425a003c1a50376001c01a41a5834a066c01a85910046058c01a82e30cca009a0ddc19b006a16440b18022834b066c01a859100460694115816383de0b0401a8163044e3ca20d2c19b006a1644011856506ae0d6c61a419b806a064c2cd8005031a068a0cac231231904e609c8034832705cc01a4169846a069209cc139211104be2a883cb025e1c143ca412f87960e9423540ed81da047405940ed8166509c0ca81930aa24d2407683910aa903b60ca85510326066c9a48771005202cc0d7812f043203b4287412f832a15440c993490dbe36e4120877101360e4c1a2812f02d106be183833f072603520d6c395023906a60438c48832b065405982ad2091065605986590835064e0c981950166106c32c82ac832b02cc0cd93770f1e41240ca973c8337106c0594195872604720c9d049016506160278087180d05ee02789ca812f509c30b8097013215443b883050472346c186416b851e00d20b1c03503de0a3c01a85b921fe03e42a88149803e16e407c82790391051e0a3814907da39ec10d8e8c829344d410d9106828f44f410d9108826b0dec0b5412187524cca082c60d0485) (q (ReplayFast.packedGroup 6 0x178c31f80470812003a023c5490a0212442098fa511aa011a040c00101022c4c041d1cb000d02060008009080a01fc033867100e204c48e59541001d01fe03891cb00fb121c00780512ed901c60008009080a1204035d1cb001d019e000804f18b1012600082e8806b121c0288e9a805f00040b340078022013c441800109aa13841bd94970abe133c87681df000e012c1b3832d00fe50f2003c37b1c5a001c26b819d2d92320426a84e1292e157c26790ed006a012410385a3005d01261bd8e2d000e320426a81df02761ddc30494c10f8900d6640837b09c2525c26796c90092471a017c20700a2457a008c88300020dec2708948801f013c000814d0002004401a856300d6313c09e8c01001e140c0178c470a8631444d484ed020e1a049b98b6d11be238419182052526476c9aa8145095a0acc22a8125033218a436f86f1059e0b4c0338c4b061e033c33796e7142217947a44011800200bc623803500e22c24276800f00d631444d5873306de1a045b6801118020f4c06d8fdd2b59004638683230021003e000802f188e00d4987800100d631441b7802f188e041c007402f800200d427d806b18a22f2c0048de9189600bc0e5868f016a0d2c7d68ec9025501ae000803500d6313c2a597a1113e1b7c9d08081188d01ae000803503be0b6c0359255188d01ae000806b189600d40ef82db00e22c2408d8c010ab626ac24f854709f604ec0308e532d921ddc1bd90e10426084429b96411326105c5b6886500fa043c0868135015a02ec041407d89f60aec2a3936324760bdc03e81210752173c07f8208810700bc08595828103031422940718002523c6238035029e608a035c009006b000401a81eb2b6201aa037c001304501ae000804f1891018e00082ac805f00040174057800205e2025c04f0002012c1248ad12b621aba025c00923960004027804b16de018c02b404b8002013c5b68001009e2954204804a80af0004027805700fe29541b288d305960a8c7424063800201fc0278a5506ca123c46982cb0965015e0008b6d14aa1204025405380020b2c151868f2275012e0048b72808f2364172404180020efa01ac001035100b60008179030100ae0009122805300041c54027a70e19fc33d83ba804700041b940159e0a000400a8b270b7a425c0b980f90c6215443c785a90be500560d180150a9a072200ac1a301e6040c2d2400799020dec05396c8800b03b42a88da1004d000e53480068003000400a8395000a00d47828001002a0e540028035000e36840014015805200ac01180030002001401a82c9047a0b1c30b834d005a0c7c07d801505b24012014c02b000a00d401482c1059100a600180350052185c2e5802b000a0b2436086b50d7e015c12f8ef300773ba480a8f6720ee034472e4029805200ae0018005006a36840be4029800a08f401a4023806a000c011800500521544013c027012e3832014c0350006008c002823c80471dc46d0846a800700140008035035a4122000c005006a008c20d80030002008c002803502e205f2001c0290002000c0118005006a15841ba813b073200ac14880df011a17c432482c72bd602643af85370afe15346d78046805700041ba8399027600d42b080290006008c00280f50132037c046875f07d257a424f932e8053008c13d4001804606440118005006a106c00080630ab6158c0118005006a00242a480710052023429c809904020fa43de8587007601041cd816d0c9200ac2ef8e19060e0704120833b0a6e02fc0258d3304763482025c293020e190c6a140418ab600d41c981dd099215d201dc03507321bf40ee4027804e03b2011c0230053001409b8034804f09cc04b8e08804700a40028da1006a008c01d833e804700a40138023085e110401a85f1296205c2014c035000a368408e4027800a368409180231b420014014800301da10fc2178441006a009c041830f060e5a742da8707093e12d446884cd099e3bf430c84af066a0e642e182c10d7e178401581b8804f008c6d0843f088200d43248089004d00ee1c99048804f05c49c18375059a525c17e83fe804700146d080ed0876110401a8001293a518cb4e85f12dcd001e0038023032a42ea011c1692c85001e89481692291000e0208005000e000c16080350076029407c866b064e0e9c011811f087e11043ab86c9004e17c401582ff121e00a48d681c10cce0822011c03b008200d400180070582029407c8005284e001c00181ff0046010401a82c10076009c05280f9254a0014220843b0c2a027c12b808111a2014a020c00500820274026808d006a000c015866712d1010600280350096010403585610276026406f82910ebe10e491c406b808200d404c804b000a037c6e18291087235ec0e3404b800601ac160803b254a001401a804b0836037c046809f0cce1b8c12b406b800a00d4011841b0e16037a025c035000a094a020c005048d00ee00180050ee211ac01a864d01da15440c3934901ee132426582728007001c001829a804f02941b54003800a00d40018399004e0f941988333066a086404e924d00f1009e158815301aa013401d82be800f0e641ba8171073d000e00280350142001c052864b0d7e1964001801301de122c3ae84ff2e3a0454b47400d830e509a001c03501421c0400386bf0d6a192c0528005004e) (ReplayFast.packedGroup 6 0x1a2006c025002a023c3b8801500a6154437e809d19e200f431d800d0a6d00f600a8053013a33c437e85510085009600a80530049005601e83f325ce014c00a403d80a6425c0338d37007a182c0c18053034204b421d843f0c9a04bc0418589001e01ac20740158aa200549a44083828e000a012c551004a09ea035c5b3079a06aa033c0530259015602985510b5209cc84b4053a5ce018a024c183030e03b2021c7710be50106027804100ce002402185030ab6020c06e85490922407c02480c300a65c7c8e8855d02b605742368055094a136c1dc8e5524ae5062029c01700ce12442a48009019a010c281808301b60314336847b054602d434780532f763e9430a8317115a030405782610d5501260418009019a036c098806b018a19b4024406b80ce020c06d971f0cd2078a033c0670106036c00496590199019e00480cd002e0a8c04180db0cde003c2408067018a1f4c45686ab0c7e190404d8da680cf003c00480cd0106036c00b80670705010e041804f011a010c03580718012027a035c04f002e0234021804700d60314038801680d71efc035408d8106036c02380870a7e030cace8d648107020c02780418082030cad880428107005c04180c30262077c023942106da02c43fe88b12396003c00494bd019a032406284810bda5aac04d93e71b4d01e627b81bf0565015627194231eb900fe0fa8d36801b04ec0064003811a000c02a803f00f2018a02ac08d0132079c02a80628007000c031808c80bb013c02e408f9b4203b2046c017052a44a2045c52501560a1a03cc4930a32003a02ad0e90d72463c1428f9d20c63b241419174807f103c06c800e80730244003805700c21ddc729837b2d92163416982d506fa084c01c8c9c804b01e411281cd04e50076191975e802f023c0278017003a02340538055007e009407197a10e320d7cb1188fa804b023c027801703be011c00e872d011a04c40458549276e23ec27d8024811f013c04780ff2b6202fa07fc04f003903ee98e800e804f183c9c387370a0a60ec013871104ee161c26140e38a2e5e842da938b022e51c203bc0f701c6519438c8076804b264c01240f98bd60c4207bc04f005903d639b86850d0e0eec1fd4081809e0202000c00102c10186000806081e700040c24069800201a2075c001036503a600086b681c700040de40df8002042a064c001019101560008054803b000400e40178002005a06ec001034d036e00085e681af00042a940d5800217a2069c001039d0346000822e819f00042fa40cd80021132062c00108a1030e0008436817f00041114031800200c205dc00102a102e60008b18816f000409440ab80022c9a054c00116e1029e00088f0814b000449240a1800226fa04cc0010585025e00082ca812300040b7408f80022a4a046c001147d022e0008a988113000462940858002300a040c00118b901760008c5480b7000463340458002317a021c00118d900fe0008a7a80770004603402f80022c3a016c001162100ae0008af6805300046304023800231ba010c1d1040e012a001c0030042008c0018009000204ec0ba856f0055008e00185350a5214bc2918009087e192c2f9800102f200a41018ee88043022c375400d80020502001c0210006003400085c101022c9c919400d8042000c01f808e8007008421e86590c9616dc2198003007e0024016808514d200bc006800109160e9c01d817900b6010c011802880870c8c022805d060d00ee021808d03a60222017c02d007e00340008021007e10cc2db802d14d2149c296843d0cb20024a13950d03ba0cf41d38091012e07ec017803a812f054ca8a93ca80770084219802d007e021453494272a1a1ad4004803a812303bca979012807700040148175054a00ec12f40858d7e0212016c001030600842db8433000600fc00480912436184c04c832503de1b340bc8097301a0ce40168381002d026604c8f29069e458204cc1830c26076c2e386b5074e52049254091804210f421685b70866000c01f8009076a003c04c81f30b8e000404840998002002400780990a4e14b484b833d1af6046204cc001064a07dc048c17920e639741f890708043000404885c10042002401f80030862020459381730d76076c0bc901d05d6040204bc7a908d1008601f80910b7e000c34a817303b607cc2e380971e6e43a47509187231a460c01080d702ad025e0018091007e05cc0f7828e812300fc06f408f811e346c6cc82391c19023e21680df087a48cc18282551c11000e00082c30005023628292a6811348d492584b0810b29a446c40038a0e000a01fc43f001200fc1f98001042d00fe21f803f057e10fc01f91e50835020624f8019243501fe000841880fb00040438c6e808b0c8c0224071a396003c240807c808f013c0008047152d019e43388e31c1d012605b87432a6a0f0428a87fd098a0712023c00102f6011c02486d9162604c4033807108de120c23f8405001e5c5463c818b2e7e31dc9048133110a46cc11640718002011c36c8b13009201c40008067008e1b640ba848520e1019e00080470db22c4c05881750092019c06184792d623d8c33884050926000403380470db22c4c024847900e313bc007404780020024202899100e201fc03380b50ce2020463c868f010a1f4c45680e301c24d9435580650136))) (q (ReplayFast.packedGroup 5 0x640278545003e005400d800f00da1204204802b1c1e238447193550fb24dd413580e50112050c01a402b80da013c02d8081020e09ac03c87e507561524243841d0fb251142224015803e00648e5877d0ac604f400b800f0812013c0158015010900ae60e8047081213dc240806d3092083407e83ab26ea05543f287d711c247cc6d68e0f07ee02b4a5b8080803f005c3be80190d2a077c02392552c82025402581df000e394c9b38039089d006e8e580198032007c003801b008e021c0278ea3008a00fc9d04025809e13e4671927723b203f402283150075007e00c804f00fa383c470935510fa006c023801f288e1b7c98e927701ad007e00c804f00fa383c470887d0036011c396935f001d006e00c8087009e009403e8e0f11c24c6c00d88bf0151006e00c8025009e01f41b78e0f11be238c43387d9102e006c0078695002e0344151801f0056005c47187d911c24d5402b937500da03940a18e568057013c03f803700ae0e84a7c8112803f0064027802500fa383c1b788df11c6219c3ec88171162006c00b869501a219bc15186ab0c7e4d942f191db003e018c02780870166010409e803b06461d5c36f87130cfa035a00fc04d013a083c146828b015a06c410380330ba6015c03d401b8c2a14148ed80170546013c03e866f010e1a54015805d01a602d445c8627092e038422b863f041e026c20b80cb0296066400f80f300360c4c1ac80408057013c72a83ab076a241c06b402580321a5401280070c2a141439b804f00fe158405b813b00c20dec72996c926661ddc04990e108c600ac144975b08ba4b2403a805880571854282832301ea066496680730411009600b82a30032001c2828737010e158434a804f015203ac04b80b72d924ccc40184631b3a138c0ae84aa80070d6c001401980560db400c80252c4603a2012c03d008e00940208545008601243ba801680931c4c027983f0075010e1b68131263a003c0ac8016807b0db4a1087fb2412221444a803c807f1b7c374932b008100f69aa887d009e5194b5a92770076003c02296e5276900ae06a853f0056217c4448bd9251621f408386df084a03ec122402b81aa011c02792c5078603f4083802b2fb60912012c00505d9006600c80cf154e035200cd5d706da013c9fe8022802b121c00b800f00a20ae2006c55f0e7a138a002c27b001a001413a80ab00aa36840068033002e014c2a880490cb203b421d843f085e00fc0458015126640643b5809f055e446200ac59909a600646dd8f0108ce003c00a82ab0436037c6fc40158a5e14b46e58dcf07d61b42006c5511af200340128551087610bc07885770992) (q (ReplayFast.packedGroup 4 0x4c020800d009e005418880a1005e5054c1f9421004603bc3fd80c726aa02a40138281001d0056020801710be22249aa84f3001a013c18c802d014a55f4c1c9837019e03bc063804a80274b9c01880f7063206da002c013002a0014023801701625084bda87fb26aa0094b07800e800b00540098005008e0034027802d01aa02f49d6928a802b004c002800d009e0054476802c802b004c002800d06da23b4023804f013e01dcbd04013808e00340278041002e004c07b942124aa02c4bda87fb01f200a2009c009002e004c05881310082011c396836d28425edc3fc87fb00964a4c43e931b09f2609c8e286771be60c6c0778065057a06642f181b10041004e00b8047009e0354945898b0dbe03ec05d400d8d2a006400a8013001a011c04a801b24aa010200dc0050056003c176801b008d00ae2a580b8801b00640ef8013002a003412280cf10b6383a006c0150032077c009800d009e551c40088e71c1e588c02d401b80365084067965b2d69006e02f87fa8027006400a806e801b0dbc1b680ce8017145cbd085b50a02474c002849f0e32004c071800b02be0f540064015802e0054020801b10d6011c60e8ea3001d007ebd081df02c9006e00c80172396003c00384810546013c204935d0fbe4acc707805b0a8600aa00ac0170546) (ReplayFast.packedGroup 3 0x680050002000c04f800700120104005801e8013027c0ef8047000e013c92a8ea30051000e004800180020014027801100f9000600b800500260dbc0438057001e1df42a287631792237c963801501460004001878b1db6174c16f401586de2f24470935507fa012c006879d013e1df409e80ef009e066415e80150c220c8c314801d00ca09ac022871301cd00563ce809f01de0ff4025819906de2f24470935510fa011c0bf960f19c637cc0c79014801f00343ce800f013d004e006879d00e1003e9738040800b0034002800f03be01c2007c005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39914 : (runProg 6 (evenMask 217) (s39914,get4 s39914 0) p39914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h64 h72 h76 h78 h87 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s39914 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7294 u16 16),(R u1 Z18 1)⟩,⟨Z1035,Z4682,Z1035,Z1035⟩,⟨Z1875,Z5608,Z1875,Z1875⟩,⟨Z2663,(R Z6588 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3737,Z7411,(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1165 23),(R Z4832 u72 72),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2068,Z5803,Z2068,Z2068⟩,⟨Z2819,Z6821,Z2819,Z2819⟩⟩,⟨⟨(R u14 Z466 14),(R Z4033 u72 72),(R Z7599 u94 94),(R u14 Z466 14)⟩,⟨Z1348,Z5243,Z1348,Z1348⟩,⟨(R u107 Z2273 107),(R Z6062 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2976,Z6956,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4429,(R Z7783 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1627,Z5387,Z1627,Z1627⟩,⟨(R u113 Z2508 113),Z6304,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3165,(R Z7109 u94 94),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5634,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2680,Z6682,Z2680,Z2680⟩⟩,⟨⟨(R u14 Z258 14),Z3800,Z7442,(R u14 Z258 14)⟩,⟨(R u23 Z1210 23),(R Z4873 u72 72),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5844,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4195,(R Z7655 u94 94),(R (R Z559 u76 76) u91 91)⟩,⟨Z1452,Z5283,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z6110,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,(R (R Z6981 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z924,Z4461,(R (R Z7848 u64 64) u128 128),Z924⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5413,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6364 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3234 u64 64),Z7149,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R Z7337 u16 16),(R u65 Z69 65)⟩,⟨Z1121,(R Z4775 u72 72),Z1121,Z1121⟩,⟨(R u102 Z1989 102),Z5651,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2736,Z6735,Z2736,Z2736⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3858,(R (R Z7478 u64 64) u128 128),(R (R Z349 u72 72) u87 87)⟩,⟨Z1245,(R Z4898 u72 72),Z1245,Z1245⟩,⟨(R u43 Z2216 43),Z5862,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,Z6895,Z2882,Z2882⟩⟩,⟨⟨(R u14 Z677 14),Z4245,Z7680,(R u14 Z677 14)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5308,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 Z2335 45),Z6202,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R (R Z7021 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4571,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1775 102),Z5467,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2574,(R Z6454 u28 28),Z2574,Z2574⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R (R Z7368 u16 16) u94 94),(R u65 Z130 65)⟩,⟨(R u23 Z1149 23),(R Z4796 u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2038,Z5775,Z2038,Z2038⟩,⟨Z2778,Z6781,Z2778,Z2778⟩⟩,⟨⟨(R Z377 u16 16),Z3883,(R Z7523 u28 28),(R Z377 u16 16)⟩,⟨Z1314,Z5207,Z1314,Z1314⟩,⟨(R u107 Z2240 107),(R Z5992 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,(R Z6927 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z758,Z4308,(R (R (R (R Z7740 u28 28) u64 64) u94 94) u128 128),Z758⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5346,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6260 u16 16) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,(R Z7060 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z1019,Z4608,Z1019,Z1019⟩,⟨Z1838,Z5493,Z1838,Z1838⟩,⟨Z2626,(R (R Z6534 u28 28) u94 94),Z2626,Z2626⟩,⟨Z3433,(R (R Z7247 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R (R Z7298 u16 16) u94 94),(R u65 Z22 65)⟩,⟨Z1039,Z4690,Z1039,Z1039⟩,⟨Z1883,Z5613,Z1883,Z1883⟩,⟨Z2667,(R (R (R Z6598 u64 64) u94 94) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3760,Z7417,(R u65 Z221 65)⟩,⟨(R u23 Z1169 23),(R Z4836 u72 72),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u102 Z2078 102),Z5808,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2834,Z6825,Z2834,Z2834⟩⟩,⟨⟨(R u12 Z475 12),(R Z4040 u72 72),(R (R Z7622 u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R Z1355 u94 94),Z5268,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2299 45),Z6072,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z6963,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4444,(R Z7791 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5401,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6320,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),Z7113,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R (R Z7323 u16 16) u94 94),(R u1 Z41 1)⟩,⟨Z1104,Z4715,Z1104,Z1104⟩,⟨(R u102 Z1972 102),Z5639,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2693 49),Z6694,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3817,(R Z7448 u28 28),(R u102 Z292 102)⟩,⟨Z1214,(R Z4885 u72 72),Z1214,Z1214⟩,⟨Z2175,Z5850,Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R (R Z6873 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),Z4220,(R (R (R Z7659 u64 64) u94 94) u128 128),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5295,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z931,Z4553,Z931,Z931⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5417,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3252,Z7167,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7344 u16 16) u94 94),Z88⟩,⟨Z1127,(R Z4780 u72 72),Z1127,Z1127⟩,⟨(R u102 Z1993 102),Z5756,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2762,(R Z6748 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z354,Z3862,Z7484,Z354⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z4902 u72 72),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2226 107),Z5866,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,Z6905,Z2889,Z2889⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4252,(R (R Z7684 u64 64) u128 128),(R (R u14 Z694 14) u16 16)⟩,⟨(R u93 Z1518 93),Z5312,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3076 u28 28),(R (R Z7035 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z993,Z4576,Z993,Z993⟩,⟨(R u43 Z1789 43),Z5471,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6464,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,(R (R Z7201 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3686,(R Z7372 u16 16),(R u12 Z152 12)⟩,⟨(R u23 Z1153 23),(R Z4803 u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2046,Z5779,Z2046,Z2046⟩,⟨Z2787,Z6789,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z411 1),(R Z3984 u72 72),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u1 Z411 1)⟩,⟨Z1324,Z5215,Z1324,Z1324⟩,⟨(R u43 Z2244 43),Z6022,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z775,Z4334,(R (R (R Z7758 u28 28) u64 64) u128 128),Z775⟩,⟨(R u23 Z1581 23),Z5350,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6266 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3119 45),Z7070,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1023,Z4617,Z1023,Z1023⟩,⟨Z1847,Z5497,Z1847,Z1847⟩,⟨Z2639,(R Z6556 u28 28),Z2639,Z2639⟩,⟨Z3439,(R Z7257 u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R Z7303 u16 16),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4696,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1887,Z5619,Z1887,Z1887⟩,⟨Z2672,(R (R Z6626 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z231 65),Z3764,Z7426,(R u65 Z231 65)⟩,⟨(R u23 Z1202 23),(R Z4862 u72 72),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u102 Z2086 102),Z5813,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2838 u87 87),(R Z6843 u28 28),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4046 u72 72),(R (R Z7643 u28 28) u94 94),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1371 27),Z5273,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2307 45),Z6090,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2987,(R Z6973 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z905,Z4448,(R (R (R Z7796 u64 64) u94 94) u128 128),Z905⟩,⟨Z1657,Z5405,Z1657,Z1657⟩,⟨(R u113 Z2516 113),Z6334,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R Z7327 u16 16),(R u1 Z45 1)⟩,⟨Z1108,Z4726,Z1108,Z1108⟩,⟨(R u102 Z1980 102),Z5643,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u113 Z2714 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3829,(R Z7453 u94 94),(R u23 Z308 23)⟩,⟨Z1218,(R Z4890 u72 72),Z1218,Z1218⟩,⟨Z2201,Z5854,Z2201,Z2201⟩,⟨Z2867,(R (R Z6882 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4233,Z7667,(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1503 93),Z5300,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2325 109),Z6152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3016 43),(R Z7004 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z936,Z4563,Z936,Z936⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6416 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3262 u128 128),(R Z7175 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7354 u16 16) u28 28),(R u65 Z115 65)⟩,⟨Z1134,(R Z4784 u72 72),Z1134,Z1134⟩,⟨Z2006,Z5760,Z2006,Z2006⟩,⟨(R u102 Z2770 102),(R (R Z6763 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z360,Z3868,(R Z7502 u28 28),Z360⟩,⟨(R Z1279 u29 29),Z5198,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2230 107),Z5870,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R Z6917 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4280,(R Z7695 u28 28),(R (R Z746 u11 11) u16 16)⟩,⟨(R u14 Z1533 14),Z5320,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6240 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3093,Z7045,Z3093,Z3093⟩⟩,⟨⟨Z1001,Z4582,Z1001,Z1001⟩,⟨Z1807,Z5477,Z1807,Z1807⟩,⟨(R u113 Z2603 113),Z6474,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3378,Z7230,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3710,(R (R (R Z7387 u16 16) u64 64) u128 128),Z164⟩,⟨(R u23 Z1157 23),(R Z4808 u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2054,Z5783,Z2054,Z2054⟩,⟨(R u23 Z2797 23),Z6798,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4010 u72 72),(R Z7569 u94 94),(R u65 Z434 65)⟩,⟨(R Z1330 u28 28),Z5219,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2248 43),Z6032,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,(R Z6936 u28 28),Z2963,Z2963⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4348,(R Z7770 u94 94),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u27 Z1591 27),Z5377,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2482 u128 128),(R Z6280 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7085 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1027,Z4656,Z1027,Z1027⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨Z2647,(R (R (R Z6566 u28 28) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3455,Z7266,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3546,(R (R Z7310 u16 16) u28 28),(R u65 Z30 65)⟩,⟨Z1096,Z4700,Z1096,Z1096⟩,⟨(R u45 Z1904 45),Z5623,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2676,(R (R Z6669 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7432,(R u65 Z239 65)⟩,⟨(R u23 Z1206 23),(R Z4866 u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z2100 u72 72),Z5839,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,(R Z6849 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z510 u78 78),Z4191,(R (R (R Z7651 u28 28) u64 64) u128 128),(R Z510 u78 78)⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z5279,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u45 Z2311 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2991,Z6977,Z2991,Z2991⟩⟩,⟨⟨Z920,Z4453,(R (R Z7831 u64 64) u128 128),Z920⟩,⟨(R (R Z1673 u94 94) u128 128),Z5409,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3209 u94 94),(R Z7139 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1112,(R Z4768 u72 72),Z1112,Z1112⟩,⟨(R u102 Z1984 102),Z5647,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2725 113),Z6718,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3843,(R Z7459 u94 94),Z341⟩,⟨Z1227,(R Z4894 u72 72),Z1227,Z1227⟩,⟨Z2205,Z5858,Z2205,Z2205⟩,⟨Z2873,Z6887,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z659 109),Z4237,Z7674,(R u109 Z659 109)⟩,⟨(R u93 Z1507 93),Z5304,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R (R Z6168 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u107 Z3033 107),Z7010,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4567,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u102 Z1770 102),Z5441,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2555 113),Z6440,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7184 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R Z7363 u16 16) u94 94),(R u65 Z125 65)⟩,⟨(R Z1143 u94 94),(R Z4792 u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2021,Z5771,Z2021,Z2021⟩,⟨(R u102 Z2774 102),(R Z6771 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z369,Z3878,Z7507,Z369⟩,⟨(R Z1304 u91 91),Z5203,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2235 107),Z5960,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z6922 u16 16) u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z750 u11 11),Z4298,(R (R Z7735 u28 28) u94 94),(R Z750 u11 11)⟩,⟨(R u14 Z1538 14),Z5324,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6253 u16 16) u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3101 u128 128),(R Z7055 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z1014 u28 28),Z4596,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1827 107),Z5488,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6484,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3395,(R Z7238 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3719,(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1161 23),(R Z4812 u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2058,Z5787,Z2058,Z2058⟩,⟨(R u23 Z2807 23),Z6813,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4026 u72 72),(R Z7579 u94 94),(R u65 Z449 65)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6046,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2970,Z6942,Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z4356,(R Z7777 u94 94),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨Z1608,Z5383,Z1608,Z1608⟩,⟨(R Z2486 u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7098 u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1031,Z4674,Z1031,Z1031⟩,⟨Z1860,Z5505,Z1860,Z1860⟩,⟨Z2659,(R Z6578 u94 94),Z2659,Z2659⟩,⟨Z3462,(R (R Z7286 u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7295 u16 16),(R u65 Z19 65)⟩,⟨Z1036,Z4683,Z1036,Z1036⟩,⟨Z1876,Z5610,Z1876,Z1876⟩,⟨Z2664,(R Z6590 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z3756,Z7412,(R u1 Z195 1)⟩,⟨(R u23 Z1166 23),(R Z4833 u72 72),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2069,Z5804,Z2069,Z2069⟩,⟨Z2821,Z6822,Z2821,Z2821⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4034 u72 72),(R Z7601 u94 94),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1349,Z5244,Z1349,Z1349⟩,⟨(R u107 Z2274 107),(R Z6063 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2978,Z6959,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4430,(R (R (R Z7786 u64 64) u94 94) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5388,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2509 113),(R Z6312 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,Z7110,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R Z7320 u16 16),(R u1 Z37 1)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5635,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3810,(R (R Z7443 u64 64) u128 128),(R u14 Z261 14)⟩,⟨(R u23 Z1211 23),(R Z4874 u72 72),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5845,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z6857,Z2853,Z2853⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4196,(R Z7656 u94 94),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1454,Z5284,Z1454,Z1454⟩,⟨(R u109 Z2317 109),Z6112,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2996,(R Z6983 u94 94),Z2996,Z2996⟩⟩,⟨⟨Z926,Z4463,(R (R Z7850 u64 64) u128 128),Z926⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5414,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6366 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3235 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7339 u16 16),(R u65 Z70 65)⟩,⟨Z1122,(R Z4777 u72 72),Z1122,Z1122⟩,⟨(R u102 Z1990 102),Z5652,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2749,Z6736,Z2749,Z2749⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3859,Z7479,(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z4899 u72 72),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2217 43),Z5863,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2885,Z6897,Z2885,Z2885⟩⟩,⟨⟨(R u14 Z688 14),Z4246,(R (R Z7681 u64 64) u128 128),(R u14 Z688 14)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5309,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6218,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3073 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z989,Z4572,Z989,Z989⟩,⟨(R u102 Z1776 102),Z5468,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2575,(R Z6456 u28 28),Z2575,Z2575⟩,⟨Z3351,(R Z7193 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3680,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z139⟩,⟨(R u23 Z1150 23),(R Z4797 u72 72),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2041,Z5776,Z2041,Z2041⟩,⟨(R u102 Z2779 102),(R Z6783 u28 28),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z378 u16 16),Z3884,(R Z7526 u28 28),(R Z378 u16 16)⟩,⟨Z1315,Z5209,Z1315,Z1315⟩,⟨(R u107 Z2241 107),Z5997,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2950,(R Z6928 u16 16),Z2950,Z2950⟩⟩,⟨⟨Z772,Z4310,(R (R (R Z7747 u28 28) u64 64) u128 128),Z772⟩,⟨(R u27 Z1578 27),Z5347,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2435,(R Z6261 u16 16),Z2435,Z2435⟩,⟨(R u45 Z3108 45),(R Z7062 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1020,Z4612,Z1020,Z1020⟩,⟨Z1840,Z5494,Z1840,Z1840⟩,⟨Z2628,(R Z6538 u28 28),Z2628,Z2628⟩,⟨Z3434,(R (R Z7248 u28 28) u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z7299 u16 16),(R u65 Z23 65)⟩,⟨Z1040,Z4692,Z1040,Z1040⟩,⟨Z1884,Z5614,Z1884,Z1884⟩,⟨Z2669,(R (R (R Z6599 u64 64) u94 94) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z7419,(R u65 Z225 65)⟩,⟨(R u23 Z1170 23),(R Z4837 u72 72),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2080,Z5809,Z2080,Z2080⟩,⟨(R Z2835 u87 87),Z6826,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4041 u72 72),(R (R Z7626 u64 64) u128 128),(R u14 Z478 14)⟩,⟨(R Z1356 u94 94),Z5270,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2300 45),Z6078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2984,Z6967,Z2984,Z2984⟩⟩,⟨⟨Z883,Z4445,(R Z7792 u94 94),Z883⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5402,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6326,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),Z7114,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7324 u16 16),(R u1 Z42 1)⟩,⟨Z1105,Z4716,Z1105,Z1105⟩,⟨(R u102 Z1973 102),Z5640,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),Z6696,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3823,(R Z7449 u28 28),(R (R Z294 u72 72) u78 78)⟩,⟨Z1215,(R Z4886 u72 72),Z1215,Z1215⟩,⟨Z2177,Z5851,Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z6874,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4226,Z7662,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5296,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2322 109),(R Z6132 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3005 43),(R Z7001 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z932,Z4554,Z932,Z932⟩,⟨Z1731,Z5433,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3258 u128 128),(R (R Z7169 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7351 u16 16),(R u1 Z89 1)⟩,⟨Z1128,(R Z4781 u72 72),Z1128,Z1128⟩,⟨(R u102 Z1994 102),Z5757,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2763 102),Z6752,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z356,Z3863,(R (R Z7485 u64 64) u128 128),Z356⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z4903 u72 72),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2227 107),Z5867,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2890 u128 128),(R Z6908 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4254,(R (R Z7686 u64 64) u128 128),(R (R u14 Z695 14) u16 16)⟩,⟨Z1530,Z5314,Z1530,Z1530⟩,⟨(R u109 Z2358 109),(R Z6234 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z995,Z4578,Z995,Z995⟩,⟨(R u43 Z1792 43),Z5472,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2587 49),Z6466,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3688,(R Z7374 u16 16),(R u12 Z158 12)⟩,⟨(R u23 Z1154 23),(R Z4804 u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2047,Z5780,Z2047,Z2047⟩,⟨Z2789,Z6793,Z2789,Z2789⟩⟩,⟨⟨(R u1 Z414 1),(R Z3988 u72 72),(R (R Z7545 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1325,Z5216,Z1325,Z1325⟩,⟨(R u43 Z2245 43),(R (R Z6025 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2959,Z6933,Z2959,Z2959⟩⟩,⟨⟨Z776,Z4336,(R (R (R Z7762 u28 28) u64 64) u128 128),Z776⟩,⟨Z1582,Z5351,Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6270 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3134 109),(R Z7073 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1024,Z4619,Z1024,Z1024⟩,⟨Z1849,Z5498,Z1849,Z1849⟩,⟨Z2642,(R Z6560 u28 28),Z2642,Z2642⟩,⟨Z3451,(R Z7261 u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7305 u16 16),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4697,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1888,Z5620,Z1888,Z1888⟩,⟨Z2673,(R (R Z6628 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7428,(R u65 Z232 65)⟩,⟨(R u23 Z1203 23),(R Z4863 u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u102 Z2087 102),Z5814,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2839 u87 87),(R Z6844 u28 28),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4048 u72 72),(R Z7646 u28 28),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u28 28),Z5274,(R (R u27 (R Z1381 u11 11) 27) u28 28),(R (R u27 (R Z1381 u11 11) 27) u28 28)⟩,⟨(R u45 Z2308 45),Z6092,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2988,Z6974,Z2988,Z2988⟩⟩,⟨⟨Z906,Z4450,(R (R Z7807 u64 64) u128 128),Z906⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6336,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7129 u28 28),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7328 u16 16),(R u65 Z62 65)⟩,⟨Z1109,Z4728,Z1109,Z1109⟩,⟨(R u102 Z1981 102),Z5644,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2718 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z3830,(R Z7455 u94 94),Z309⟩,⟨Z1219,(R Z4891 u72 72),Z1219,Z1219⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨Z2869,(R (R Z6883 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4234,Z7669,(R u45 (R u14 Z625 14) 45)⟩,⟨(R u93 Z1504 93),Z5301,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7005 u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4564,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R Z1756 u38 38),Z5438,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2552 113),Z6420,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R (R Z7178 u16 16) u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7358 u16 16) u28 28),(R u65 Z116 65)⟩,⟨Z1137,(R Z4786 u72 72),Z1137,Z1137⟩,⟨Z2017,Z5768,Z2017,Z2017⟩,⟨Z2771,(R Z6766 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z363,Z3874,(R Z7503 u94 94),Z363⟩,⟨(R u93 Z1286 93),Z5199,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2232 107),Z5871,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),(R Z6918 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4291,(R Z7703 u94 94),(R (R Z747 u11 11) u16 16)⟩,⟨Z1534,Z5321,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3098,Z7047,Z3098,Z3098⟩⟩,⟨⟨Z1002,Z4583,Z1002,Z1002⟩,⟨(R u107 Z1815 107),Z5478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z6476,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3392,Z7232,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z177,Z3713,(R (R (R Z7391 u16 16) u64 64) u128 128),Z177⟩,⟨(R u23 Z1158 23),(R Z4809 u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2055,Z5784,Z2055,Z2055⟩,⟨Z2801,Z6801,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z437 65),(R Z4012 u72 72),Z7572,(R u65 Z437 65)⟩,⟨Z1335,Z5220,Z1335,Z1335⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6038 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2964,(R Z6937 u94 94),Z2964,Z2964⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4350,(R Z7772 u94 94),(R (R Z826 u76 76) u78 78)⟩,⟨(R u23 Z1592 23),Z5378,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2483,(R Z6284 u16 16),Z2483,Z2483⟩,⟨(R u109 Z3143 109),(R Z7086 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1028,Z4664,Z1028,Z1028⟩,⟨Z1857,Z5502,Z1857,Z1857⟩,⟨Z2648,(R (R (R Z6568 u28 28) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3456,(R (R Z7271 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7311 u16 16) u94 94),(R u65 Z31 65)⟩,⟨Z1097,Z4701,Z1097,Z1097⟩,⟨(R u45 Z1905 45),Z5624,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2677,Z6674,Z2677,Z2677⟩⟩,⟨⟨Z247,Z3774,(R (R Z7433 u64 64) u128 128),Z247⟩,⟨(R u23 Z1207 23),(R Z4867 u72 72),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5840,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z6850 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4192,(R Z7652 u94 94),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),Z5280,(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u45 Z2312 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2992,Z6978,Z2992,Z2992⟩⟩,⟨⟨Z921,Z4455,(R (R Z7841 u64 64) u128 128),Z921⟩,⟨(R (R Z1674 u94 94) u128 128),Z5410,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2524 49),Z6352,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7141 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R (R Z7333 u16 16) u28 28),(R u65 Z66 65)⟩,⟨Z1113,(R Z4769 u72 72),Z1113,Z1113⟩,⟨(R u102 Z1985 102),Z5648,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z3847,(R (R (R Z7460 u64 64) u94 94) u128 128),Z344⟩,⟨Z1238,(R Z4895 u72 72),Z1238,Z1238⟩,⟨Z2206,Z5859,Z2206,Z2206⟩,⟨Z2876,Z6889,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4239,Z7675,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1509 93),Z5305,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),(R Z6170 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3037 107),Z7012,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4568,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1771,Z5442,Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R Z7185 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R (R Z7364 u16 16) u94 94),(R u65 Z126 65)⟩,⟨(R Z1145 u94 94),(R Z4793 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2022,Z5772,Z2022,Z2022⟩,⟨Z2775,(R Z6773 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z372,Z3880,Z7508,Z372⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨(R u107 Z2236 107),(R Z5966 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z752,Z4300,(R (R Z7736 u28 28) u94 94),Z752⟩,⟨(R u14 Z1539 14),Z5325,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6254 u16 16) u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3102,(R Z7056 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z1016,Z4600,Z1016,Z1016⟩,⟨(R u107 Z1828 107),Z5489,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R Z6489 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3399,(R Z7239 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3722,Z7399,(R Z190 u72 72)⟩,⟨(R u23 Z1162 23),(R Z4828 u72 72),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2059,Z5788,Z2059,Z2059⟩,⟨Z2815,(R (R Z6817 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z455,(R Z4028 u72 72),(R (R Z7588 u28 28) u94 94),Z455⟩,⟨Z1342,Z5240,Z1342,Z1342⟩,⟨(R u107 Z2269 107),Z6048,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2971,(R (R Z6945 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4361,(R Z7778 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1614 93),Z5384,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2505 49),Z6296,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7099,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1032,Z4676,Z1032,Z1032⟩,⟨Z1861,Z5506,Z1861,Z1861⟩,⟨Z2660,(R Z6580 u94 94),Z2660,Z2660⟩,⟨Z3463,(R (R Z7289 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7296 u16 16),(R u65 Z20 65)⟩,⟨Z1037,Z4684,Z1037,Z1037⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨Z2665,(R Z6592 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R Z7413 u28 28),(R u1 Z200 1)⟩,⟨(R u23 Z1167 23),(R Z4834 u72 72),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2076 102),Z5805,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2827,Z6823,Z2827,Z2827⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4036 u72 72),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1353,Z5245,Z1353,Z1353⟩,⟨(R u107 Z2276 107),(R Z6064 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2979,Z6960,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4431,(R Z7787 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5389,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6314 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3179 u64 64),Z7111,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R Z7321 u16 16),(R u1 Z38 1)⟩,⟨Z1102,Z4712,Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z5636,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3811,(R (R Z7444 u28 28) u94 94),(R Z270 u38 38)⟩,⟨Z1212,(R Z4875 u72 72),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5848,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z6860,Z2856,Z2856⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4214,(R Z7657 u94 94),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1457,Z5292,Z1457,Z1457⟩,⟨(R u109 Z2319 109),Z6116,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,(R (R Z6992 u28 28) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z927,Z4464,(R (R Z7851 u64 64) u128 128),Z927⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5415,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6372,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3236 u64 64),Z7160,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z7340 u16 16),(R u65 Z71 65)⟩,⟨Z1124,(R Z4778 u72 72),Z1124,Z1124⟩,⟨(R u102 Z1991 102),Z5754,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R Z2757 u38 38),(R Z6739 u94 94),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3860,(R (R Z7482 u64 64) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1249 u87 87),(R Z4900 u72 72),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2222 43),Z5864,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),Z6898,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4247,Z7682,(R (R u14 Z692 14) u16 16)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5310,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6220,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7032,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z990,Z4573,Z990,Z990⟩,⟨Z1781,Z5469,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z6458 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,Z7194,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3683,(R Z7370 u16 16),Z141⟩,⟨(R u23 Z1151 23),(R Z4798 u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2043,Z5777,Z2043,Z2043⟩,⟨(R u102 Z2780 102),(R Z6784 u94 94),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z379 u16 16),Z3885,(R Z7527 u28 28),(R Z379 u16 16)⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨Z2953,(R Z6929 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z773,Z4312,(R (R (R Z7753 u28 28) u64 64) u128 128),Z773⟩,⟨(R u27 Z1579 27),Z5348,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2456 u64 64),(R Z6263 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3113 45),(R Z7065 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1021,Z4614,Z1021,Z1021⟩,⟨Z1841,Z5495,Z1841,Z1841⟩,⟨Z2633,(R Z6552 u28 28),Z2633,Z2633⟩,⟨Z3436,(R Z7255 u28 28),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R Z7301 u16 16),(R u65 Z24 65)⟩,⟨Z1041,Z4693,Z1041,Z1041⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨Z2670,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7422 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u23 Z1172 23),(R Z4859 u72 72),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2081,Z5810,Z2081,Z2081⟩,⟨(R Z2836 u87 87),(R (R Z6828 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z495,(R Z4042 u72 72),(R (R Z7629 u64 64) u128 128),Z495⟩,⟨(R Z1358 u94 94),Z5271,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2301 45),Z6082,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R (R Z6970 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z894,Z4446,(R (R (R Z7793 u64 64) u94 94) u128 128),Z894⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5403,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),Z6328,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3184 u64 64),Z7115,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7325 u16 16),(R u1 Z43 1)⟩,⟨Z1106,Z4720,Z1106,Z1106⟩,⟨(R u102 Z1975 102),Z5641,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2712 113),(R (R Z6697 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z3826,(R Z7451 u28 28),Z300⟩,⟨Z1216,(R Z4887 u72 72),Z1216,Z1216⟩,⟨Z2178,Z5852,Z2178,Z2178⟩,⟨(R Z2865 u64 64),(R (R Z6877 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4228,Z7663,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5298,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2323 109),(R Z6134 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7002 u94 94),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z933,Z4556,Z933,Z933⟩,⟨(R Z1753 u38 38),Z5434,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2549 113),Z6404,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3260 u128 128),(R (R Z7171 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1131,(R Z4782 u72 72),Z1131,Z1131⟩,⟨(R u102 Z1995 102),Z5758,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2768 102),(R Z6755 u94 94),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z357,Z3864,(R (R Z7488 u64 64) u128 128),Z357⟩,⟨(R Z1253 u72 72),Z5193,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2228 107),Z5868,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2891 u128 128),Z6913,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4256,(R (R Z7687 u64 64) u128 128),(R (R u14 Z697 14) u16 16)⟩,⟨(R u14 Z1531 14),Z5317,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6236 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7037 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z996,Z4580,Z996,Z996⟩,⟨(R u43 Z1793 43),Z5475,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2591 49),Z6469,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3370,(R (R Z7226 u64 64) u128 128),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3707,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u12 Z159 12)⟩,⟨(R u23 Z1155 23),(R Z4806 u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2048,Z5781,Z2048,Z2048⟩,⟨Z2795,Z6794,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z423 1),(R Z3990 u72 72),Z7561,(R u1 Z423 1)⟩,⟨Z1326,Z5217,Z1326,Z1326⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6026 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2961,Z6934,Z2961,Z2961⟩⟩,⟨⟨Z813,Z4342,(R (R (R Z7765 u28 28) u64 64) u128 128),Z813⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5373,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨Z2476,(R Z6274 u16 16),Z2476,Z2476⟩,⟨(R u109 Z3137 109),Z7076,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1025,Z4620,Z1025,Z1025⟩,⟨Z1850,Z5499,Z1850,Z1850⟩,⟨Z2645,(R Z6562 u28 28),Z2645,Z2645⟩,⟨Z3452,(R Z7263 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3539,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1091 u87 87),Z4698,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1889,Z5621,Z1889,Z1889⟩,⟨Z2674,Z6640,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7429,(R u65 Z233 65)⟩,⟨(R u23 Z1204 23),(R Z4864 u72 72),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u102 Z2089 102),Z5815,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2840,(R Z6846 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4189,(R Z7647 u28 28),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R u27 Z1382 27) u28 28),Z5275,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u45 Z2309 45),Z6094,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2989,Z6975,Z2989,Z2989⟩⟩,⟨⟨Z907,Z4451,(R (R Z7816 u64 64) u128 128),Z907⟩,⟨Z1668,Z5407,Z1668,Z1668⟩,⟨(R u113 Z2518 113),Z6340,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7136 u28 28) u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R Z7329 u16 16),(R u65 Z63 65)⟩,⟨Z1110,Z4730,Z1110,Z1110⟩,⟨(R u102 Z1982 102),Z5645,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2719 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3831,(R Z7456 u94 94),(R u23 Z310 23)⟩,⟨Z1220,(R Z4892 u72 72),Z1220,Z1220⟩,⟨Z2203,Z5856,Z2203,Z2203⟩,⟨Z2870,(R Z6885 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4235,(R (R Z7672 u64 64) u128 128),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u93 Z1505 93),Z5302,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2327 109),Z6156,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3028 107),(R Z7007 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z4565,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u102 Z1768 102),Z5439,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,(R (R Z7179 u16 16) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1140,(R Z4789 u72 72),Z1140,Z1140⟩,⟨Z2018,Z5769,Z2018,Z2018⟩,⟨(R u102 Z2772 102),(R Z6767 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z365,Z3875,Z7504,Z365⟩,⟨(R u93 Z1287 93),Z5201,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2233 107),Z5872,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R Z6919 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4292,(R (R (R Z7704 u64 64) u94 94) u128 128),(R Z748 u16 16)⟩,⟨(R u14 Z1535 14),Z5322,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,Z4584,Z1005,Z1005⟩,⟨(R u107 Z1818 107),Z5479,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z6478,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3393,Z7234,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z183,Z3715,(R (R (R Z7394 u16 16) u64 64) u128 128),Z183⟩,⟨(R u23 Z1159 23),(R Z4810 u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2056,Z5785,Z2056,Z2056⟩,⟨Z2804,Z6806,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u72 72),Z7574,(R u65 Z440 65)⟩,⟨Z1336,Z5221,Z1336,Z1336⟩,⟨(R u43 Z2250 43),(R Z6040 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2965,Z6938,Z2965,Z2965⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4352,(R (R (R Z7775 u64 64) u94 94) u128 128),(R (R Z827 u72 72) u78 78)⟩,⟨(R u93 Z1601 93),Z5380,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2484 u128 128),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3145 109),Z7091,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1029,Z4668,Z1029,Z1029⟩,⟨Z1858,Z5503,Z1858,Z1858⟩,⟨Z2650,(R Z6570 u94 94),Z2650,Z2650⟩,⟨Z3458,Z7276,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R Z7312 u16 16),(R u65 Z32 65)⟩,⟨Z1098,Z4703,Z1098,Z1098⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5632,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2678,Z6676,Z2678,Z2678⟩⟩,⟨⟨(R u14 Z249 14),Z3794,(R Z7434 u28 28),(R u14 Z249 14)⟩,⟨(R u23 Z1208 23),(R Z4869 u72 72),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5841,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R Z6851 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),Z4193,(R Z7653 u94 94),(R u107 Z551 107)⟩,⟨(R u27 (R Z1386 u11 11) 27),Z5281,(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,⟨(R u109 Z2314 109),(R Z6106 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z6979,Z2993,Z2993⟩⟩,⟨⟨Z922,Z4458,(R (R Z7845 u64 64) u128 128),Z922⟩,⟨(R (R Z1675 u94 94) u128 128),Z5411,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2525 49),Z6354,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3211,(R (R (R Z7144 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R (R Z7334 u16 16) u94 94),(R u65 Z67 65)⟩,⟨Z1114,(R Z4771 u72 72),Z1114,Z1114⟩,⟨(R u102 Z1986 102),Z5649,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2731,(R Z6732 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3849,Z7464,(R (R Z347 u72 72) u87 87)⟩,⟨Z1240,(R Z4896 u72 72),Z1240,Z1240⟩,⟨(R u43 Z2212 43),Z5860,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z6892 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4240,(R (R Z7677 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1510 93),Z5306,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),(R Z6172 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3042 107),Z7013,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4569,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,Z5464,Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R (R Z7365 u16 16) u94 94),(R u65 Z127 65)⟩,⟨(R Z1146 u94 94),(R Z4794 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2032,Z5773,Z2032,Z2032⟩,⟨(R u102 Z2776 102),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z374 u16 16),Z3881,(R (R Z7511 u64 64) u128 128),(R Z374 u16 16)⟩,⟨Z1312,Z5205,Z1312,Z1312⟩,⟨(R u107 Z2238 107),Z5972,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z6925 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z755,Z4304,(R (R Z7737 u28 28) u94 94),Z755⟩,⟨(R Z1541 u29 29),Z5326,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6256 u16 16) u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3103 u128 128),(R (R Z7058 u16 16) u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1017,Z4602,Z1017,Z1017⟩,⟨Z1833,Z5491,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3403,Z7240,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3724,(R Z7401 u28 28),(R Z191 u76 76)⟩,⟨(R u23 Z1163 23),(R Z4829 u72 72),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2066,Z5796,Z2066,Z2066⟩,⟨Z2816,(R Z6819 u28 28),Z2816,Z2816⟩⟩,⟨⟨Z459,(R Z4030 u72 72),(R Z7593 u28 28),Z459⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨(R u107 Z2270 107),Z6054,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,Z6947,Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4363,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5385,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2506 113),Z6300,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,Z7101,Z3158,Z3158⟩⟩,⟨⟨Z1033,Z4680,Z1033,Z1033⟩,⟨Z1862,Z5507,Z1862,Z1862⟩,⟨Z2661,(R Z6582 u94 94),Z2661,Z2661⟩,⟨Z3464,(R (R Z7291 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R (R Z7297 u16 16) u28 28),(R u65 Z21 65)⟩,⟨Z1038,Z4688,Z1038,Z1038⟩,⟨Z1882,Z5612,Z1882,Z1882⟩,⟨Z2666,(R (R (R Z6597 u64 64) u94 94) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z218,Z3759,(R Z7414 u94 94),Z218⟩,⟨(R u23 Z1168 23),(R Z4835 u72 72),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z2077 102),Z5806,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2830,Z6824,Z2830,Z2830⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4038 u72 72),(R (R Z7617 u64 64) u128 128),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1354 u94 94),Z5246,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2294 u76 76),(R Z6066 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2982,(R Z6962 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4432,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5400,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6316 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),Z7112,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R (R Z7322 u16 16) u28 28),(R u1 Z39 1)⟩,⟨Z1103,Z4713,Z1103,Z1103⟩,⟨(R u102 Z1970 102),Z5638,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2688 49),Z6692,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3813,(R Z7447 u28 28),(R u102 Z283 102)⟩,⟨Z1213,(R Z4883 u72 72),Z1213,Z1213⟩,⟨Z2155,Z5849,Z2155,Z2155⟩,⟨Z2859,(R (R Z6868 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4216,(R Z7658 u94 94),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5294,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,(R Z6997 u28 28),Z2998,Z2998⟩⟩,⟨⟨Z930,Z4468,(R (R Z7852 u64 64) u128 128),Z930⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5416,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,(R (R Z7162 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R (R Z7342 u16 16) u64 64) u128 128),Z87⟩,⟨Z1125,(R Z4779 u72 72),Z1125,Z1125⟩,⟨(R u102 Z1992 102),Z5755,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R Z2759 u38 38),Z6742,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R Z352 u87 87),Z3861,Z7483,(R Z352 u87 87)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z4901 u72 72),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z5865,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨(R Z2888 u128 128),(R Z6901 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4248,Z7683,(R (R u14 Z693 14) u16 16)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5311,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z992,Z4575,Z992,Z992⟩,⟨Z1784,Z5470,Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R Z6460 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3353,Z7200,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3684,(R Z7371 u16 16),(R u12 Z146 12)⟩,⟨(R u23 Z1152 23),(R Z4800 u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2044,Z5778,Z2044,Z2044⟩,⟨Z2782,Z6788,Z2782,Z2782⟩⟩,⟨⟨Z406,Z3886,(R (R (R Z7530 u28 28) u64 64) u128 128),Z406⟩,⟨Z1317,Z5213,Z1317,Z1317⟩,⟨(R u43 Z2243 43),Z6020,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2957,(R Z6930 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z774,Z4330,(R Z7755 u28 28),Z774⟩,⟨(R u23 Z1580 23),Z5349,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2457 u16 16),(R Z6264 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3117 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1022,Z4616,Z1022,Z1022⟩,⟨Z1843,Z5496,Z1843,Z1843⟩,⟨Z2636,(R Z6554 u28 28),Z2636,Z2636⟩,⟨Z3437,(R (R (R Z7256 u28 28) u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R Z7302 u16 16),(R u65 Z25 65)⟩,⟨Z1042,Z4695,Z1042,Z1042⟩,⟨Z1886,Z5616,Z1886,Z1886⟩,⟨Z2671,Z6620,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7425 u94 94),(R u65 Z227 65)⟩,⟨Z1201,(R Z4861 u72 72),Z1201,Z1201⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨(R Z2837 u87 87),(R (R Z6839 u28 28) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z505,(R Z4044 u72 72),(R (R Z7632 u64 64) u128 128),Z505⟩,⟨(R Z1359 u94 94),Z5272,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2986,(R Z6972 u28 28),Z2986,Z2986⟩⟩,⟨⟨Z904,Z4447,(R (R (R Z7795 u64 64) u94 94) u128 128),Z904⟩,⟨Z1656,Z5404,Z1656,Z1656⟩,⟨(R u113 Z2515 113),Z6332,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3189,Z7116,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7326 u16 16),(R u1 Z44 1)⟩,⟨Z1107,Z4724,Z1107,Z1107⟩,⟨(R u102 Z1979 102),Z5642,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2713 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z304,Z3827,(R (R (R Z7452 u28 28) u64 64) u128 128),Z304⟩,⟨Z1217,(R Z4889 u72 72),Z1217,Z1217⟩,⟨Z2197,Z5853,Z2197,Z2197⟩,⟨(R Z2866 u64 64),(R (R Z6880 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z618,Z4232,(R (R Z7666 u64 64) u128 128),Z618⟩,⟨(R Z1465 u76 76),Z5299,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2324 109),Z6140,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3011 43),(R Z7003 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z934,Z4561,Z934,Z934⟩,⟨(R Z1754 u38 38),Z5436,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2550 113),(R Z6412 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3261 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R (R Z7353 u16 16) u28 28) u94 94),(R u1 Z92 1)⟩,⟨Z1133,(R Z4783 u72 72),Z1133,Z1133⟩,⟨Z1996,Z5759,Z1996,Z1996⟩,⟨Z2769,Z6758,Z2769,Z2769⟩⟩,⟨⟨Z359,Z3866,(R Z7492 u94 94),Z359⟩,⟨Z1254,Z5195,Z1254,Z1254⟩,⟨(R u107 Z2229 107),Z5869,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2892 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z724,Z4276,(R (R Z7688 u28 28) u94 94),Z724⟩,⟨Z1532,Z5318,Z1532,Z1532⟩,⟨(R u109 Z2361 109),(R Z6238 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3087,Z7041,Z3087,Z3087⟩⟩,⟨⟨Z999,Z4581,Z999,Z999⟩,⟨(R u43 Z1802 43),Z5476,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),Z6470,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3373,(R Z7229 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3708,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u12 Z161 12)⟩,⟨(R u23 Z1156 23),(R Z4807 u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2049,Z5782,Z2049,Z2049⟩,⟨(R u23 Z2796 23),(R Z6796 u28 28),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z429 u11 11),(R Z4000 u72 72),(R (R Z7566 u64 64) u128 128),(R Z429 u11 11)⟩,⟨Z1327,Z5218,Z1327,Z1327⟩,⟨(R u43 Z2247 43),(R (R Z6028 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2962,Z6935,Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4346,(R (R (R Z7768 u28 28) u64 64) u128 128),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5375,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨Z2479,(R Z6278 u16 16),Z2479,Z2479⟩,⟨(R u109 Z3139 109),Z7078,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1026,Z4652,Z1026,Z1026⟩,⟨Z1853,Z5500,Z1853,Z1853⟩,⟨Z2646,(R (R (R Z6565 u28 28) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3454,(R (R (R Z7264 u64 64) u94 94) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,(R Z7308 u16 16),(R u65 Z29 65)⟩,⟨Z1095,Z4699,Z1095,Z1095⟩,⟨Z1890,Z5622,Z1890,Z1890⟩,⟨Z2675,Z6664,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7430,(R u65 Z237 65)⟩,⟨(R u23 Z1205 23),(R Z4865 u72 72),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2092,Z5816,Z2092,Z2092⟩,⟨Z2841,(R (R (R Z6847 u28 28) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z509 u76 76),Z4190,(R Z7649 u28 28),(R Z509 u76 76)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5276,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u45 Z2310 45),(R (R Z6097 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2990,Z6976,Z2990,Z2990⟩⟩,⟨⟨Z908,Z4452,(R (R Z7817 u64 64) u128 128),Z908⟩,⟨(R Z1672 u94 94),Z5408,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2521 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7137 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,(R Z7330 u16 16),(R u65 Z64 65)⟩,⟨Z1111,Z4732,Z1111,Z1111⟩,⟨(R u102 Z1983 102),Z5646,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2720 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3842,(R Z7457 u94 94),(R u23 Z320 23)⟩,⟨Z1221,(R Z4893 u72 72),Z1221,Z1221⟩,⟨Z2204,Z5857,Z2204,Z2204⟩,⟨Z2872,Z6886,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z657 109),Z4236,Z7673,(R u109 Z657 109)⟩,⟨(R u93 Z1506 93),Z5303,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2328 109),Z6160,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4566,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u102 Z1769 102),Z5440,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3324,(R Z7183 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R Z7362 u16 16) u94 94),(R u65 Z118 65)⟩,⟨(R Z1142 u94 94),(R Z4790 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2020,Z5770,Z2020,Z2020⟩,⟨Z2773,(R (R Z6770 u16 16) u94 94),Z2773,Z2773⟩⟩,⟨⟨Z366,Z3876,Z7506,Z366⟩,⟨(R u93 Z1299 93),Z5202,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2234 107),Z5956,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R Z6920 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4296,(R (R Z7732 u64 64) u128 128),(R (R Z749 u11 11) u16 16)⟩,⟨(R u14 Z1536 14),Z5323,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3100 u128 128),(R Z7054 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1008,Z4588,Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z5480,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z6480,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3394,(R (R Z7237 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3716,(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R u23 Z1160 23),(R Z4811 u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2057,Z5786,Z2057,Z2057⟩,⟨(R u23 Z2805 23),Z6810,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u72 72),(R (R Z7577 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1337,Z5237,Z1337,Z1337⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6042,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2968,Z6941,Z2968,Z2968⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4354,(R Z7776 u94 94),(R (R Z828 u72 72) u76 76)⟩,⟨(R u93 Z1602 93),Z5381,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2485 u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7092,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1030,Z4672,Z1030,Z1030⟩,⟨Z1859,Z5504,Z1859,Z1859⟩,⟨Z2651,(R Z6572 u94 94),Z2651,Z2651⟩,⟨Z3460,Z7285,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3550,(R Z7317 u16 16),(R u65 Z34 65)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5633,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2679,Z6680,Z2679,Z2679⟩⟩,⟨⟨(R u14 Z255 14),Z3799,(R Z7435 u94 94),(R u14 Z255 14)⟩,⟨(R u23 Z1209 23),(R Z4870 u72 72),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5842,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z6852 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z556 107),Z4194,(R Z7654 u94 94),(R u107 Z556 107)⟩,⟨Z1450,Z5282,Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R Z6108 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,Z6980,Z2994,Z2994⟩⟩,⟨⟨Z923,Z4460,(R (R Z7847 u64 64) u128 128),Z923⟩,⟨(R (R Z1677 u94 94) u128 128),Z5412,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2526 49),Z6356,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3232 u64 64),Z7146,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z7335 u16 16),(R u65 Z68 65)⟩,⟨Z1115,(R Z4774 u72 72),Z1115,Z1115⟩,⟨(R u102 Z1988 102),Z5650,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2734,Z6733,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u72 72),Z3854,Z7475,(R Z348 u72 72)⟩,⟨Z1242,(R Z4897 u72 72),Z1242,Z1242⟩,⟨(R u43 Z2213 43),Z5861,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,Z6893,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4244,Z7678,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5307,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6186,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3047 u91 91),Z7018,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z986 u91 91),Z4570,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1774 102),Z5466,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2558 113),(R Z6453 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R (R Z7366 u16 16) u94 94),(R u65 Z128 65)⟩,⟨(R Z1147 u94 94),(R Z4795 u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2035,Z5774,Z2035,Z2035⟩,⟨(R u102 Z2777 102),Z6779,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z375 u16 16),Z3882,(R (R Z7522 u28 28) u94 94),(R Z375 u16 16)⟩,⟨Z1313,Z5206,Z1313,Z1313⟩,⟨(R u107 Z2239 107),Z5976,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R Z6926 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z756,Z4307,(R (R Z7739 u28 28) u94 94),Z756⟩,⟨Z1572,Z5343,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3104 u128 128),(R (R Z7059 u16 16) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1018,Z4604,Z1018,Z1018⟩,⟨Z1837,Z5492,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,Z7246,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3735,Z7406,(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 Z1164 23),(R Z4831 u72 72),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨Z2818,(R Z6820 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4032 u72 72),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1347,Z5242,Z1347,Z1347⟩,⟨(R u107 Z2271 107),(R Z6061 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,(R Z6949 u28 28),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4366,(R Z7782 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,Z5386,Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z6302,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3163,(R Z7108 u28 28),Z3163,Z3163⟩⟩,⟨⟨Z1034,Z4681,Z1034,Z1034⟩,⟨Z1863,Z5508,Z1863,Z1863⟩,⟨Z2662,(R Z6586 u94 94),Z2662,Z2662⟩,⟨Z3465,(R (R Z7292 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39914 ok39914)
