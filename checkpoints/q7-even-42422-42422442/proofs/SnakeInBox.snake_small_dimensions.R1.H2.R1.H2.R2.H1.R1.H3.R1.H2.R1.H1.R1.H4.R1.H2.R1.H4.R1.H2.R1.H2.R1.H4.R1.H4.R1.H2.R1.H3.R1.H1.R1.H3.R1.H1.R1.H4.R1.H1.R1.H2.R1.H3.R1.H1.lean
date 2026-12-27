import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s34657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 13959299120) (lf 57349)) (node (lf 106113677910161) (lf 98965710602256) (lf 106113677910161) (lf 106113677910161)) (node (lf 114912455598217) (lf 8855446056262632734764) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145129) (lf 9002866868873060663308) (lf 16175145129) (lf 16175145129))) (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736873683535806474) (lf 94568200896536) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 679955) (lf 131955623329876) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 7010564470111323176980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892722831) (lf 138546787147804) (lf 13892722831) (lf 13892722831)) (node (lf 417811) (lf 1008905279020367900) (lf 417811) (lf 417811)) (node (lf 1007699) (lf 7010393326728413020168) (lf 1007699) (lf 1007699)) (node (lf 135256306680024) (lf 1044949473497514064) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 954862087250813060) (lf 16913031292) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592287) (lf 139648580960286) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 6124958620587021942796) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 936839987327270950) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3424599) (lf 104465550524466) (lf 1335443)) (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 131953475846196) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 846766899428884494) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261243017) (lf 954842291477438480) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 9298023787849274884120) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117540287063797563540) (lf 9372081019704308629600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124990160) (lf 747687708834709540) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 44533509398537) (lf 1144003926154002462) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170917) (lf 14227767324) (lf 12148170917) (lf 12148170917)) (node (lf 1728667) (lf 87970057420808) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 765702099828031524) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1261056275853246472) (lf 6198790635077291409424) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 9371756729744811786280) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 801728703997820940) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 103365501911082) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 1099008064067895404) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 711652306021744664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092566125297806) (lf 9371846814931498893376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 104463134605326) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476885643) (lf 954852741401444376) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 9372026936926361485336) (lf 11476983951) (lf 11476983951)) (node (lf 1777815) (lf 950373881590972452) (lf 1777815) (lf 1777815)) (node (lf 112434676543674628493180980) (lf 103365502828586) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155217544) (lf 1144021519279570988) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4228276263) (lf 7084306415907579953182) (lf 4228276263) (lf 4228276263)) (node (lf 794719) (lf 91268592222216) (lf 794719) (lf 794719)) (node (lf 140204578824383) (lf 846774597486788644) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 237595) (lf 9663905808) (lf 237595) (lf 237595)) (node (lf 97926681115941660810297348) (lf 139649252048936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 6272640659568023879692) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 8707746001783609655338) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 8707908152260916215888) (lf 13355786375)) (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858284177) (lf 9298167925027583557696) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 7010501419716539875348) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79174300680324) (lf 107214463729692) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695672361) (lf 954855485616750620) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973286937) (lf 1044957721847988286) (lf 5973286937) (lf 5973286937)) (node (lf 139104664330421) (lf 103366039699506) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 1080969474624847936) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414197357364789274) (lf 8264952079822667284510) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1013431976714764496) (lf 855787292420718600) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572064459407374) (lf 7084306408210998558736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893165191) (lf 7822320301741961707564) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 936825693676109836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 130854501072944) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3539273) (lf 1071986461069115440) (lf 1106053)) (node (lf 123705863905425) (lf 8855247882485865283600) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107668971721) (lf 7379562419573154644020) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869320014209028) (lf 734170311808974864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 9371720692151699734552) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 138553498501216) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 1062952876085444628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892837519) (lf 774708756708950046) (lf 13892837519) (lf 13892837519)) (node (lf 133052988022946) (lf 900825483422728220) (lf 133052988022946) (lf 133052988022946)) (node (lf 1007643) (lf 720654014831771656) (lf 1007643) (lf 1007643)) (node (lf 1040507) (lf 1071984265401319528) (lf 1040507) (lf 1040507))) (node (node (lf 253975) (lf 1008922877850550356) (lf 253975) (lf 253975)) (node (lf 1040447) (lf 8855446048566051340318) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 7674485122781442850828) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 9002812839971183280166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3391835) (lf 882809993186279486) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 138548129792016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 61028331806735) (lf 8265096207105371308084) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930661) (lf 846767998940528654) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7379454317793297612932) (lf 1144021517400522768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 113259898847256) (lf 130303739125901) (lf 130303739125901)) (node (lf 729159) (lf 950363984375562252) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 103365100175396) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059469) (lf 900827139132686376) (lf 114908697059469) (lf 114908697059469)) (node (lf 99517816152213) (lf 17046683676) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 10738532360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703804) (lf 9002776810074652622884) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780631) (lf 7600743184681767469072) (lf 10805780631) (lf 10805780631)) (node (lf 106115691421857) (lf 7822284270745919422504) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 10738565132) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 1062942977795948586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 7674728344649111994430) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 864774695634042904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412361) (lf 131954281152576) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 747685509006147604) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 1080953530968047640) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040419471) (lf 864777994168942620) (lf 16040419471) (lf 16040419471)) (node (lf 1827015) (lf 122608164356138) (lf 1827015) (lf 1827015)) (node (lf 16443662517) (lf 1098971778305130538) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403094675) (lf 927840490224205876) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759831953430) (lf 9297915704756752678942) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1843423) (lf 8707628889501600137224) (lf 1843423) (lf 1843423)) (node (lf 1148553160883421374) (lf 97867541135396) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579275) (lf 1080943082922541072) (lf 10671579275) (lf 10671579275)) (node (lf 1026937276696404162) (lf 9298167911833444024360) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 8560036924712169029644) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 129753781469226) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 130855843250256) (lf 11208417415)) (node (lf 11342766245) (lf 8855148807692109463576) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353737) (lf 9372081002112122585152) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 7674593213570546450452) (lf 17114718443) (lf 17114718443))) (node (node (lf 94567664820356) (lf 107215269134364) (lf 94567664820356) (lf 94567664820356)) (node (lf 35737416572945) (lf 1144006672784883740) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564368537) (lf 14966980688) (lf 14564368537) (lf 14564368537)) (node (lf 1040503) (lf 11946688562) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840616371454885892) (lf 1144019869408149568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472885) (lf 7379562407478526738462) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976446263456) (lf 12617580552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 8781587017975575740452) (lf 3326217) (lf 3326217))) (node (node (lf 88521357582479) (lf 8855193839290336739344) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729796874309) (lf 113261241024556) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 9395634188) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 1044939574134423600) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 16375513136) (lf 1597573)) (node (lf 1008894837821472912) (lf 105562780467216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 8855301945472603127860) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 720657313769357326) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370119) (lf 734173610343907344) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 9297969744653746339864) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762089264516544363790356) (lf 139654889193596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 8560145015501272629268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 26939175854093) (lf 900827138461597726) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 1008911876090232860) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 846754804398145544) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 15973220462) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 1135030264486920288) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 9372026940224896368670) (lf 17114341567) (lf 17114341567)) (node (lf 1597603) (lf 666609713886167052) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 7231979452087373643814) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 936856487249707076) (lf 1409392645)) (node (lf 95119098552453) (lf 9298113855443775946768) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929465358) (lf 9298167918430513791028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 855761998687109134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 878288798956634136) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 138548666662936) (lf 130304812884109) (lf 130304812884109)) (node (lf 974919) (lf 14966816928) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 1071946882005975076) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 13087637548) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220149) (lf 1080980466318344220) (lf 16443220149) (lf 16443220149)) (node (lf 6510321693) (lf 7010501413119470108680) (lf 6510321693) (lf 6510321693)) (node (lf 1139544861982818492) (lf 855774093315014692) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10268876937) (lf 9297843639466133225488) (lf 10268876937) (lf 10268876937)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 846766899294666764) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 97867943788586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 8560226103384309628990) (lf 1006706695)) (node (lf 1384489) (lf 954846689523630104) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 8265069192104676802624) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573222) (lf 855771900063236116) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9887580933094851559428) (lf 1143997876692082712) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040583311) (lf 1008893184392282140) (lf 16040583311) (lf 16040583311)) (node (lf 2023575) (lf 1826864) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 104464342564912) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1144013272338382900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148088985) (lf 7822194193255813709854) (lf 12148088985) (lf 12148088985)) (node (lf 1843297) (lf 936823494652854280) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1044938478649671716) (lf 3219847) (lf 3219847))) (node (node (lf 1279072873654468628) (lf 7084261372214724771856) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1026937276495052932) (lf 9372080988917983051816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 7231889365801174908940) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1062947375842476080) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 130857453863016) (lf 13745036271623)) (node (lf 15637749927) (lf 7084306412609045069848) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898670280) (lf 131954818023496) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 93468420816916) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593089371192508422) (lf 548892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11215908654132547092496) (lf 954857684640038940) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777865) (lf 16376291444) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 129754989854828) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190661) (lf 1008916280780783688) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551351550132) (lf 8265006123018195828766) (lf 138551351550132) (lf 138551351550132)) (node (lf 942183) (lf 9002866866674037407752) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 129753378816036) (lf 3293453) (lf 3293453))) (node (node (lf 8191075032088930599054) (lf 94567664025616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 138550008840236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257833) (lf 855787292689154060) (lf 15638257833) (lf 15638257833)) (node (lf 3506497) (lf 12751192112) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1098981675117740082) (lf 1597575)) (node (lf 303139) (lf 9298023783451228373008) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 8855337974269622157364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 936836692953399310) (lf 16846282987) (lf 16846282987))) (node (node (lf 110511187370117) (lf 864780748316999696) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 7600923333064909127704) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330671253) (lf 9372026969911710318676) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 114359142055956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398543) (lf 1008913529518686238) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 13422362652) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 846758102933078024) (lf 2056415) (lf 2056415)) (node (lf 1711436586065690716) (lf 7010510435711887654948) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1261021641035644936) (lf 1144046259834699888) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 81373255860236) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 8560226090190170095654) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 1044949475376562256) (lf 4630683653)) (node (lf 125905692565637) (lf 9371954874934276915216) (lf 125905692565637) (lf 125905692565637)) (node (lf 131405666967695) (lf 109964048269376) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 9529851918) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 864780748853870616) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877763674252) (lf 8855446045267516456984) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777875) (lf 129757338665068) (lf 1777875) (lf 1777875)) (node (lf 68727329300565) (lf 91270202916902) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 720655664502898824) (lf 1008913530458210348) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103915996881045) (lf 1135039055815114780) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 90169080578056) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 1062939679261065252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877001) (lf 774698303697944592) (lf 14563877001) (lf 14563877001)) (node (lf 1630403) (lf 113260972589096) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8560027917512914272268) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 1044938479052324906) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 127556100358206) (lf 4765048839)) (node (lf 26940786663433) (lf 1143997876691763224) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843385361) (lf 8855392024062220468288) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 6272631656766815633428) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997286160605188) (lf 92369915805724) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130854635782286) (lf 810740295393411100) (lf 130854635782286) (lf 130854635782286)) (node (lf 5973385289) (lf 1540179) (lf 5973385289) (lf 5973385289)) (node (lf 16443547829) (lf 129753110380592) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496389) (lf 12886237248) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581209) (lf 9371720695450234617886) (lf 1581209) (lf 1581209)) (node (lf 1585320401457348688) (lf 846774595607740424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 7231979450987862016036) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 8855148803294062952464) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 8855247897879028072492) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 93467883945996) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 107764756545584) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 9297915701458217795608) (lf 128104447385737) (lf 128104447385737)) (node (lf 8855446076609906933904) (lf 123159127523406) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 936830091722620948) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87420906365063) (lf 123156241842204) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333628944) (lf 900818886352863260) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 761931) (lf 6124949611188743929864) (lf 761931) (lf 761931)) (node (lf 2023657) (lf 1062953976402378814) (lf 2023657) (lf 2023657))) (node (node (lf 810731505810817156) (lf 14228414548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9003074032256896827400) (lf 1925349) (lf 1925349)) (node (lf 3293455) (lf 7010528451209908797478) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140077751713934) (lf 8855211853688846254096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 8265096202707324796972) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1062952875548573708) (lf 15638241481) (lf 15638241481)) (node (lf 3195205) (lf 13153894448) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1062977062656868400) (lf 90117)) (node (lf 123705863954577) (lf 7600869285471334072336) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107668906181) (lf 9298167914032467279916) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 104463000387596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 7822194189957278826520) (lf 11611234443) (lf 11611234443)) (node (lf 1745107) (lf 138552693194836) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 97866467393556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671480971) (lf 138551552344092) (lf 10671480971) (lf 10671480971)) (node (lf 942131) (lf 1080962874132037660) (lf 942131) (lf 942131)) (node (lf 679963) (lf 7231754255613330292744) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 1062963872007028816) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 17046986878) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 9298086841542593069086) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 639588116121894924) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1044926379994775590) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490135) (lf 114361155321906) (lf 1597587)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 138550545711156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6198790635083801870468) (lf 954870333050617872) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 9371810764144247308312) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406036) (lf 9372081028500401651824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124957392) (lf 765702107344224292) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10035389090457605750792) (lf 1144021518340046878) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170901) (lf 15033171996) (lf 12148170901) (lf 12148170901)) (node (lf 2056395) (lf 103364831543304) (lf 2056395) (lf 2056395)) (node (lf 139104664395965) (lf 6567806592340562624548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88520954929301) (lf 6641512492847125954576) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 7379562412976084877352) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 103364831576076) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 855777391849898026) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 15839232108) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 756688302966538264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092566125265038) (lf 113262583201856) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399415980) (lf 8781532962685419290638) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13624500363) (lf 954870333587488792) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 9372080980121890029592) (lf 16040419495) (lf 16040419495)) (node (lf 1728711) (lf 1004417077119418404) (lf 1728711) (lf 1728711)) (node (lf 13724936101521842143284) (lf 882798996190953514) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 3422724115) (lf 3422724115)) (node (lf 1396149972701069334) (lf 7379454321087469649950) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 778319) (lf 765686706665242632) (lf 778319) (lf 778319)) (node (lf 1148555360443678942) (lf 7010564478907416199204) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2080595979) (lf 927820693310242832) (lf 2080595979) (lf 2080595979)) (node (lf 11953940565910645915652) (lf 8855364989270316662824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 747674507178983436) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 107763548586026) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 8781695128555888640080) (lf 10134610055)) (node (lf 57727112224777) (lf 86871619387416) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353743) (lf 9371954901322555981888) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 8707601874500905631764) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 105557411520540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 1008898681950502940) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 14161526846) (lf 15101272277) (lf 15101272277)) (node (lf 134705544077493) (lf 855781796473192498) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 1080971125838446656) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414197357364723738) (lf 8855247890182446678046) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 8302034753247350751392) (lf 882808890184990728) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615255) (lf 92368640737296) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486430125394151096454) (lf 8265042159511796252716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 1044912086343614476) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506491) (lf 134153036005424) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1099008059235991600) (lf 1138821)) (node (lf 123708011454617) (lf 9297969740255699828752) (lf 123708011454617) (lf 123708011454617)) (node (lf 119311039013001) (lf 105565196386356) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 9003074034455920082956) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432583) (lf 878285499884830736) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 7084360455804573614104) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 139653010145376) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1098981673104474132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600770206283894702214) (lf 878296495940796446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089970077883973778) (lf 12885426204) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 104576584825608356753915930) (lf 6051171642093026263048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114833147) (lf 15570567272) (lf 17114833147) (lf 17114833147))) (node (node (lf 188423) (lf 1080980471888609364) (lf 188423) (lf 188423)) (node (lf 8523341855) (lf 9298167906335885885470) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 8781289767206029213708) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 855787294433984550) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 936853188714823742) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 139647641436176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197556295) (lf 9298113875234985246772) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 7231871352502177021966) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7379454317793767399558) (lf 89620398440472) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 116558433779736) (lf 103915460010125) (lf 103915460010125)) (node (lf 974937) (lf 1004407179904008204) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 855774099891798052) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992841) (lf 13087604776) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322573477) (lf 1008919572671741980) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 93469494558756) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10268893321) (lf 7822104113566684741648) (lf 10268893321) (lf 10268893321)) (node (lf 12953575585) (lf 8265006128515753967656) (lf 12953575585) (lf 12953575585)) (node (lf 15906709733) (lf 6125057699778824273932) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 1098971775351783466) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 8560172060188781084734) (lf 11074183301)) (node (lf 11342766215) (lf 900803493189877784) (lf 11342766215) (lf 11342766215)) (node (lf 62127843434569) (lf 138551351017536) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 765699907515662356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15944059559941) (lf 1080971123154092056) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819161231) (lf 900806791724777500) (lf 12819161231) (lf 12819161231)) (node (lf 1826967) (lf 14161510448) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 11409817642) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 954862087988478004) (lf 12013707411) (lf 12013707411)) (node (lf 12953493673) (lf 6641602572536254922782) (lf 12953493673) (lf 12953493673)) (node (lf 1827023) (lf 103363220209672) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 855787294299766820) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86871821664394) (lf 1134986279256293392) (lf 86871821664394) (lf 86871821664394)) (node (lf 954873085387358340) (lf 9371954888128416448552) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 134151828045866) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 134154378182736) (lf 13356032135)) (node (lf 92919941079177) (lf 9297870665461944008728) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085524113) (lf 113263120072776) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452495) (lf 765693303735009300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 109964249595932) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 810742494416699420) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272265) (lf 15570985064) (lf 15101272265) (lf 15101272265)) (node (lf 974951) (lf 104466222415934) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 1144021520621748288) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472877) (lf 105563719991326) (lf 139101174472877) (lf 139101174472877)) (node (lf 843877) (lf 7231979435594699227144) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 114360215797796) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282391) (lf 9297915697060171284496) (lf 105014166282391) (lf 105014166282391)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 7010564465713276665868) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408193) (lf 1062953972912341040) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 855787295239290930) (lf 1138823)) (node (lf 1008911880453079192) (lf 7822284257551779889168) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 9298023803242437673012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 738678309348737038) (lf 16846266603) (lf 16846266603))) (node (node (lf 84122371432581) (lf 878288798419763216) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 9371756720948718764056) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632852) (lf 9298167932724164952142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 9002866873271107174420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 13087522846) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 1080969471201902620) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056413) (lf 7010402333927667777544) (lf 2056413) (lf 2056413)) (node (lf 17114816747) (lf 16375873652) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 1144037461594194016) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 9372080983420424912926) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 846758103201513484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 8560145025396877279270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 1044942878306795588) (lf 2483134469)) (node (lf 125905692598437) (lf 9371900831738748370960) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929432590) (lf 9371954894725486215220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 936826793187737614) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885787659) (lf 878294296514854936) (lf 2885787659) (lf 2885787659)) (node (lf 846771849111306380) (lf 139648178307096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 581655) (lf 104464342736958) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 1098968479770247204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 954857689941966892) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148056213) (lf 1144030862041055260) (lf 12148056213) (lf 12148056213)) (node (lf 8389369941) (lf 7231862342004387381256) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 882795691481890852) (lf 2089087) (lf 2089087))) (node (node (lf 10805780617) (lf 9371630615761105649680) (lf 10805780617) (lf 10805780617)) (node (lf 581699) (lf 109962437656616) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 7010501415318493364236) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 855787294702420010) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9002947961154144174142) (lf 2617319431)) (node (lf 26940786663461) (lf 1008889885857382424) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434513) (lf 8855365002464456196160) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 1062937482922655764) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9887652990688889487364) (lf 1144021517937393688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 104465014505614) (lf 1080950779503951900) (lf 104465014505614) (lf 104465014505614)) (node (lf 9076798002143725928598) (lf 950373882530496562) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 107762877497392) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 1144021519816441908) (lf 1220629) (lf 1220629)) (node (lf 1482921) (lf 8264916051025648255006) (lf 1482921) (lf 1482921)) (node (lf 12986944728738600517712) (lf 1044909887320358920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 1062952877159186468) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654468620) (lf 86871082516496) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8560054939110678544396) (lf 16040911015) (lf 16040911015)) (node (lf 3522869) (lf 1098976173398310960) (lf 3522869) (lf 3522869)))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 130857722298476) (lf 22541129293831)) (node (lf 128104447402121) (lf 7822176175558769311768) (lf 128104447402121) (lf 128104447402121)) (node (lf 1008921229322158224) (lf 139651399532616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9372026984762366017742) (lf 801722100888240148) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87420906365067) (lf 1597468) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161333661736) (lf 1080958476085461020) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14564270233) (lf 5239505895649074839560) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 134153036365940) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235077) (lf 1135017070347386952) (lf 117108257235077) (lf 117108257235077)) (node (lf 138551351550124) (lf 8855301933377975222302) (lf 138551351550124) (lf 138551351550124)) (node (lf 942115) (lf 104462731952136) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 134151425392676) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104918) (lf 7600833256674315042832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 139649520484396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 882808890453426188) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 936856480001851440) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 12617924658) (lf 1204363)) (node (lf 319523) (lf 9371810759746200797200) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 113261777895476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 1071944681774759950) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001391241) (lf 13087408144) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 7822284261949826400280) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 9372081013107238862932) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587536) (lf 129752305074196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175837705) (lf 1080971123556745246) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387137825643986964) (lf 954873077803057180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826971) (lf 7010429355525432049672) (lf 1826971) (lf 1826971)) (node (lf 139105067245805) (lf 7674593222366639472676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330573011789929414664) (lf 1144052856904466556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 7822230227550390878248) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 738678309214519308) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 127554489745446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 13960183888) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 9298239956233342550032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 131405532684431) (lf 7822320312737077985344) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 936852086116188174) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 878307490654584856) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 9298167903037351002136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827033) (lf 1826976) (lf 1827033) (lf 1827033)) (node (lf 68727329169461) (lf 11141382182) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 1080958479508570156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460773) (lf 1144046255204073500) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980386013) (lf 747672308155727880) (lf 16980386013) (lf 16980386013)) (node (lf 14093884494345342271550) (lf 1071946878650023972) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7969714099905612644488) (lf 810727101253779472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1663171) (lf 123156577386536) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 1062952877561839658) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 134153170223166) (lf 9597689991)) (node (lf 57727649128487) (lf 6198817661073102192664) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192721) (lf 9298113881832055013440) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 738671705970737172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95117487743115) (lf 107213658325020) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635749518) (lf 864783491727163420) (lf 130854635749518) (lf 130854635749518)) (node (lf 5973385241) (lf 1728700) (lf 5973385241) (lf 5973385241)) (node (lf 16443416757) (lf 130852622024752) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 1384601) (lf 7084360459103108497438) (lf 1384601) (lf 1384601)) (node (lf 1585320401457315920) (lf 7010564463514253410312) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 7674701308757696561188) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777399830) (lf 9297870661063897497616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 9371756731943835041836) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 103363488645132) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506487) (lf 114361826410544) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749897) (lf 9371702677753190219800) (lf 15637749897) (lf 15637749897)) (node (lf 1080987069898621072) (lf 131955220676686) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856946225) (lf 1062930883168043028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731956871) (lf 123158389325852) (lf 9731956871) (lf 9731956871)) (node (lf 91882494649641645356941328) (lf 12080021532) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1007709) (lf 6272523563778688778248) (lf 1007709) (lf 1007709)) (node (lf 2007273) (lf 1098982773421408318) (lf 2007273) (lf 2007273))) (node (node (lf 954846693886673028) (lf 14228676692) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532543) (lf 116558836432926) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8707628905994274553894) (lf 3375377) (lf 3375377))) (node (node (lf 88521357598865) (lf 9297933711458680799248) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595147913) (lf 8855392013067104190508) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 1071960074803331084) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 1044949469739221040) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 1071984262045827120) (lf 90119)) (node (lf 123708011454623) (lf 7822230214356251344912) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502109321) (lf 9371954890327439704108) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 107761535320076) (lf 15638012073) (lf 15638012073))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 8264916047727113371672) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 139652204838996) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 855787293226024980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706443) (lf 139651063988252) (lf 13892706443) (lf 13892706443)) (node (lf 133602810945683) (lf 1135006070465789980) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007691) (lf 8559919828922833928200) (lf 1007691) (lf 1007691)) (node (lf 8523849851) (lf 13959954512) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080579607) (lf 17047249022) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 8265096195010743402526) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 846754804666581004) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 1062940778772693030) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 129754318340146) (lf 7158066364012550996100)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 139650057355316) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 7674584203072756809742) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 7822320290746845429784) (lf 103915460059277) (lf 103915460059277)) (node (lf 9002984002601856041108) (lf 1004407179635572744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506990739664) (lf 90170691289124) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 79724190736521) (lf 864783498371137576) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154611) (lf 16107044892) (lf 16443154611) (lf 16443154611)) (node (lf 1663131) (lf 855771899257929736) (lf 1663131) (lf 1663131)) (node (lf 139104127525053) (lf 846770199440212004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893333) (lf 7084234350616960499728) (lf 10268893333) (lf 10268893333)) (node (lf 21475369008) (lf 105564391079976) (lf 21475369008) (lf 21475369008)) (node (lf 7852564549) (lf 855771899526365196) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 882798990016774186) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 15973449838) (lf 10000375941)) (node (lf 1368103) (lf 774702701744455704) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 116561118134336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598572) (lf 8781695092272004923406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7453250302387237781643) (lf 1008895936929988632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819193999) (lf 756691601501437980) (lf 12819193999) (lf 12819193999)) (node (lf 2023635) (lf 14161313828) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 1044928582776586282) (lf 16980549875) (lf 16980549875))) (node (node (lf 82814444134824463330082835) (lf 878307492533633076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1396180759832051750) (lf 8264898036627138740254) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1040479) (lf 846770197561163784) (lf 1040479) (lf 1040479)) (node (lf 1148555360443547838) (lf 8707664933691781955620) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 253979) (lf 954842291477118992) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 8265096200508301541416) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 846767998806310924) (lf 7449927719) (lf 7449927719)) (node (lf 3326251) (lf 8707908131370195288106) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 127557308317776) (lf 11208351879)) (node (lf 57727649128457) (lf 7822131139562495524888) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573265) (lf 9298239982621621616704) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 90169885884436) (lf 16175194319) (lf 16175194319))) (node (node (lf 94567664820362) (lf 105564055535644) (lf 94567664820362) (lf 94567664820362)) (node (lf 62126769446957) (lf 1080956277062172700) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368585) (lf 14966833214) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 936846589766008882) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83417800140907063963435012) (lf 1135012670153392192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414197356559417370) (lf 9297969747952281223198) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1013431976714764448) (lf 936852085713534984) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 8781532974780047196196) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615247) (lf 7822176171160722800656) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 8855337969871575646252) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 1062926485121531916) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522875) (lf 1540144) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 15838576688) (lf 1204357)) (node (lf 123708011454609) (lf 9371756716550672252944) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035209) (lf 7822284277342989189172) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 129751768203276) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454791) (lf 89619861569552) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131661) (lf 98966247473176) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076821) (lf 138554572243056) (lf 51133264076821) (lf 51133264076821)) (node (lf 111225344864161882050265136) (lf 12617678868) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 1089970077883973778) (lf 927847081589604380) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827037) (lf 6124958618387998687240) (lf 1827037) (lf 1827037)) (node (lf 16980599027) (lf 1071986464424575084) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 1135023667417153620) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 9371954882630858309662) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 78074720927756) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 1044938478783889446) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 1044939579771912254) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 8265096187314162008080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100949364644900102929465414) (lf 9371900851529957670964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144620) (lf 846770197963816974) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7379454317793767399556) (lf 107212584484888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884133) (lf 123155503644696) (lf 130304812884133) (lf 130304812884133)) (node (lf 729111) (lf 122606553661476) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 882795697656070180) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 1008913530189774888) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058213) (lf 1135020364117164060) (lf 12685058213) (lf 12685058213)) (node (lf 6510321749) (lf 738665108900970504) (lf 6510321749) (lf 6510321749)) (node (lf 1139548160517701820) (lf 801730896981262372) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88520954912905) (lf 8264825971336519286800) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559201) (lf 8855301938875533361192) (lf 12953559201) (lf 12953559201)) (node (lf 16443580645) (lf 6272631652368769122316) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 11408900138) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 9002893917958615629886) (lf 13221666949)) (node (lf 15503532199) (lf 10200776728) (lf 15503532199) (lf 15503532199)) (node (lf 44535523123217) (lf 139650862661696) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574823) (lf 87970862727188) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 24740957921293) (lf 1135014318682636312) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583335) (lf 10603446300) (lf 16040583335) (lf 16040583335)) (node (lf 2023623) (lf 14966816816) (lf 2023623) (lf 2023623)) (node (lf 139104664576181) (lf 97867272699952) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 12013723795) (lf 12013723795)) (node (lf 12953493657) (lf 7379472335485979164702) (lf 12953493657) (lf 12953493657)) (node (lf 2089183) (lf 855758700152225800) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 882808892064038948) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 1143993478645252112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026930679425286276) (lf 9298239969427482083368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 765688905688498188) (lf 15638257863) (lf 15638257863)) (node (lf 3309873) (lf 103366038798384) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 8781713156148537688168) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 9371657641756916432920) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178546321) (lf 116561655005256) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 846770198366470164) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789811215) (lf 286748) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695639569) (lf 900814488306286620) (lf 62125695639569) (lf 62125695639569)) (node (lf 1843417) (lf 15571083368) (lf 1843417) (lf 1843417)) (node (lf 2023667) (lf 114361827065936) (lf 2023667) (lf 2023667))) (node (node (lf 117108257235091) (lf 13423370312) (lf 117108257235091) (lf 117108257235091)) (node (lf 139100905971885) (lf 7600923336363444011038) (lf 139100905971885) (lf 139100905971885)) (node (lf 876645) (lf 7674701293364533772296) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282383) (lf 9371702673355143708688) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259970569) (lf 123156845821996) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 8707664920497642422284) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440961) (lf 1071961172301299760) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 936852088532107314) (lf 1204359)) (node (lf 1008911880453079184) (lf 8265006115321614434320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 9371810779537410097204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 87970460073998) (lf 15906726091) (lf 15906726091))) (node (node (lf 92918464454789) (lf 810737552788455440) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964941) (lf 7379562404179991855128) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726246480931749908) (lf 8855446078252865290324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 104463537258516) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26939175854089) (lf 954870333990141982) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 1135012667535654940) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 8781289765007005958152) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 747687701318516772) (lf 2072701) (lf 2072701))) (node (node (lf 711652314142883974) (lf 1144037463741677664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325151) (lf 94569274638376) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 7010429357724455305228) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 8707718977986822127654) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 1062957276816310340) (lf 4630618117)) (node (lf 99517413499013) (lf 8855446040869469945872) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912858300615) (lf 9372026952319524274228) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 1044913185855242254) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 810737553325326360) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674276) (lf 8265096191712208519192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974871) (lf 116012436684880) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 11007164452) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 954870334929666092) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443154597) (lf 1135030259721961500) (lf 16443154597) (lf 16443154597)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529118) (lf 936838887815643172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307817394313) (lf 711647907975233552) (lf 119307817394313) (lf 119307817394313)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 7231862344203410636812) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 882808892466692138) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 114361960628286) (lf 4764803079)) (node (lf 22542605918217) (lf 1080947480969052184) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 9298086860234290741312) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 1071944682177413140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887652997286160605194) (lf 89620801110044) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130854635782310) (lf 1134993975837704220) (lf 130854635782310) (lf 130854635782310)) (node (lf 1777753) (lf 14161428530) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 114359947362352) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496403) (lf 900827140743299136) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482905) (lf 8855211861385427648542) (lf 1482905) (lf 1482905)) (node (lf 12986944728738600517712) (lf 1071931485487235080) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 1098981674178215972) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873654419468) (lf 7822131135164449013776) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302198343) (lf 7822230229749414133804) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 11945787440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666164743) (lf 3441021) (lf 134156257230956) (lf 22541666164743)) (node (lf 11342749833) (lf 8264898033328603856920) (lf 11342749833) (lf 11342749833)) (node (lf 1080978823360086160) (lf 8265096218100487585864) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1974385) (lf 103364025516052) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 116559171977244) (lf 9731956875) (lf 9731956875)) (node (lf 11216124826914660876304) (lf 1144008871808172060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777817) (lf 720652915320127496) (lf 1777817) (lf 1777817)) (node (lf 17114783975) (lf 1540256) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136316053) (lf 1144024269602144328) (lf 117110136316053) (lf 117110136316053)) (node (lf 138551150149804) (lf 9298023791147809767454) (lf 138551150149804) (lf 138551150149804)) (node (lf 106994141370981130044981282) (lf 114358336749576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 765703199339659302) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104910) (lf 7822194185559232315408) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 7822347323339725979692) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 936852085981970444) (lf 16175145189) (lf 16175145189)) (node (lf 3547567) (lf 1044942872669356080) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 8560145031993947045938) (lf 1335435)) (node (lf 352291) (lf 109960827043856) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 116560312827956) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 10738581518) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 954842291477176336) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 9298240000213807661152) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 130851816718356) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361882121) (lf 1134996726899245086) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460461703188) (lf 1135017065582231580) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728715) (lf 8707529810309797806088) (lf 1728715) (lf 1728715)) (node (lf 139105067245757) (lf 8560036937906308562980) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1261056275853262868) (lf 684626310076760080) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 8264952085320225423400) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 765699906978791436) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 129753513033766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 1071984267280367720) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 9372026932528314974224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8781650092566125297862) (lf 8855337980866691924032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 1044938477173276686) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 900827138058944536) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 9371954879332323426328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777863) (lf 116011094540324) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798452) (lf 93469226172458) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 936836693155233932) (lf 1080971124496269356) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702322458773) (lf 1144052852273938460) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 7010510420318724866056) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 1098968476816900132) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 864770297587531792) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 131952670539816) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8781388846397831544844) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 1098981674580869162) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 129755526299716) (lf 10134560903)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573321) (lf 9371900858127027437632) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 6567779561946705330196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95117487743109) (lf 107213926793244) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 900812289282998300) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288969) (lf 1827004) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 134151156957232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565197238424) (lf 98966650126366) (lf 105565197238424) (lf 105565197238424)) (node (lf 123709890896033) (lf 8707664918298619166728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 8560145024297365651492) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 9371657637358869921808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 105564659515436) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040712) (lf 855760899175481356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522871) (lf 127555966140464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 6641602569237720039448) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 696403) (lf 138552290541646) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 9932505108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671497359) (lf 131952334995484) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 927840484519739420) (lf 1466419) (lf 1466419)) (node (lf 761883) (lf 630578717843881992) (lf 761883) (lf 761883)) (node (lf 2007257) (lf 12751994942) (lf 2007257) (lf 2007257))) (node (node (lf 954862087250813074) (lf 15033983072) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592287) (lf 131951999451166) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 720654015100207116) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 103365233475622) (lf 3457297) (lf 3457297))) (node (node (lf 106113677910169) (lf 9371720687753653223440) (lf 106113677910169) (lf 106113677910169)) (node (lf 119311039013061) (lf 9298113870836938735660) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 1098981672567603212) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260741) (lf 1062963868517138480) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 15570108464) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 8264952072126085890064) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595131529) (lf 9372026947921477763116) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 8707800028486463782924) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79791760605869320014209030) (lf 3539327) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1053936882281627786) (lf 8855211858086892765208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1990867) (lf 131956428636256) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 1044938477575929876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671480967) (lf 756694358199435294) (lf 10671480967) (lf 10671480967)) (node (lf 98968060313746) (lf 1144013269854748700) (lf 98968060313746) (lf 98968060313746)) (node (lf 614427) (lf 76974940848136) (lf 614427) (lf 614427)) (node (lf 1024123) (lf 1062977066146562152) (lf 1024123) (lf 1024123))) (node (node (lf 204823) (lf 1008922875703066708) (lf 204823) (lf 204823)) (node (lf 516127) (lf 9298113863140357341214) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 7010402336126691033100) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 11140464678) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3359067) (lf 134152364916786) (lf 1089541)) (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 61028331806795) (lf 8855364995867386429492) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930667) (lf 8781388847497343172622) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379454313395251101828) (lf 1080971122617221136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884139) (lf 8265042148516679974936) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002017000365523092) (lf 122608164110348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 801730904363253796) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992845) (lf 878307491728326696) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996995749) (lf 16912449564) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056347) (lf 936836692550746120) (lf 2056347) (lf 2056347)) (node (lf 1139548161054703836) (lf 8707628904894762926116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88520954929289) (lf 83572547584016) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575613) (lf 7600923341861002149928) (lf 12953575613) (lf 12953575613)) (node (lf 7852564517) (lf 1062937482385784844) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 1044928579018031146) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 16376103028) (lf 11074117765)) (node (lf 6912548903) (lf 810731499300290584) (lf 6912548903) (lf 6912548903)) (node (lf 1712209) (lf 123158187999296) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 738678309751390228) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 16040583339) (lf 810734797835190300) (lf 16040583339) (lf 16040583339)) (node (lf 1728663) (lf 1004407181648838694) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 1062942981286101034) (lf 16443662549) (lf 16443662549))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759832051734) (lf 8855193846986918133790) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 778271) (lf 7010528434717234380808) (lf 778271) (lf 778271)) (node (lf 1148555359906676926) (lf 9002812838871671652388) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671579283) (lf 1008885487810871312) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 8855446054063609479208) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 7010510422517748121612) (lf 6912794663) (lf 6912794663)) (node (lf 3178801) (lf 9003074050948594499626) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8781713142954398154832) (lf 13355835527)) (node (lf 10920688686960707141640) (lf 8264852997332330070040) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132505178595473) (lf 9372026958916594040896) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 6567788569145960087572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 94567463469188) (lf 105557613084700) (lf 94567463469188) (lf 94567463469188)) (node (lf 62125695672337) (lf 1134999473395925020) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777877) (lf 1098994321514725456) (lf 1777877) (lf 1777877)) (node (lf 2023543) (lf 1062947379332612146) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 1135014321366990912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115557138605) (lf 9371756724247253647390) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 1044938476770623496) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 8560226089090658467876) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282395) (lf 8264898028930557345808) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960214593576) (lf 1071933684510490636) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3350935) (lf 882809985133166640) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 15972810800) (lf 1335429)) (node (lf 864779649745617040) (lf 7379562399781945344016) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107668906121) (lf 8265006135112823734324) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 134149814779916) (lf 7449960491) (lf 7449960491))) (node (node (lf 110510650499207) (lf 107212047613968) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 8264952076524132401176) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 139654083887216) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 7674701299961603538964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9346855575561) (lf 878307491057238046) (lf 9346855575561) (lf 9346855575561)) (node (lf 133052920774802) (lf 954868679756480540) (lf 133052920774802) (lf 133052920774802)) (node (lf 1810643) (lf 639585917098639368) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 15839002732) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671562903) (lf 1144030866671910996) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 9298239963929923944478) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 720657313635139596) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 12617826342) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 12752224318) (lf 4630585349)) (node (lf 99517413531813) (lf 8855391997673941401616) (lf 99517413531813) (lf 99517413531813)) (node (lf 100948774286038799349235726) (lf 8855446060660679245876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 103363622862862) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 734173610880778264) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 131951596797976) (lf 130303739076749) (lf 130303739076749)) (node (lf 680007) (lf 14966587440) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 1062939682751217700) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817679) (lf 810742501865848876) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685058197) (lf 1008922871206674460) (lf 12685058197) (lf 12685058197)) (node (lf 8389402717) (lf 846766899026231304) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 103365099257892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780629) (lf 8855121781696298680336) (lf 10805780629) (lf 10805780629)) (node (lf 106115624304800) (lf 9298023796645367906344) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 738667307924226060) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 8707664936990316838954) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 107764890763326) (lf 13221798021)) (node (lf 1035920284480454790) (lf 927825091356753944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 7822347334334842257472) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 103364831641620) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 80999653353768227677749252) (lf 1143997876691820568) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040386703) (lf 954849988058529820) (lf 16040386703) (lf 16040386703)) (node (lf 1630359) (lf 1728560) (lf 1630359) (lf 1630359)) (node (lf 134706483601589) (lf 12617777200) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013756563) (lf 1008913530995081268) (lf 12013756563) (lf 12013756563)) (node (lf 1581237) (lf 94568603549726) (lf 1581237) (lf 1581237)) (node (lf 1826975) (lf 882780298319101960) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 936852087592583204) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 6641539514444890226704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 9372026945722454507560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 846770197829599244) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 855781789896425520) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3375485) (lf 129757942218856) (lf 1122313)) (node (lf 11342766217) (lf 6641584554839210524696) (lf 11342766217) (lf 11342766217)) (node (lf 132506252353681) (lf 123158724870216) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 8707628896098669903892) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961376916589078724614) (lf 1335324) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62126769446929) (lf 11543085084) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272217) (lf 15973736558) (lf 15101272217) (lf 15101272217)) (node (lf 2089207) (lf 127555966599272) (lf 2089207) (lf 2089207))) (node (node (lf 117110136283283) (lf 954873085252239432) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565801316524) (lf 7822284265248361283614) (lf 105565801316524) (lf 105565801316524)) (node (lf 876647) (lf 8560145008904202862600) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 9003074047650059616292) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 6641602564839673528336) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874249) (lf 131952938975276) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 97865930522636) (lf 15638257865) (lf 15638257865)) (node (lf 3473729) (lf 1098982770468175920) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1044938479589195826) (lf 1335431)) (node (lf 1008911880453030032) (lf 8855301925681393827856) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262138234951729288) (lf 109963242962996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 801728704132038670) (lf 15906726059) (lf 15906726059))) (node (node (lf 110510650499205) (lf 878300893047848976) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 105563317338136) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771141) (lf 9371954912317672259668) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 8560226080294565445652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898505) (lf 1008895937332641822) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 1144019866924613660) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 78074452492296) (lf 1827019) (lf 1827019)) (node (lf 1711436586065756252) (lf 846768000416923684) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1253401) (lf 1135039060579942512) (lf 1253401) (lf 1253401)) (node (lf 139650863194270) (lf 7084360464600666636328) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 104464745218086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 13154877508) (lf 2483200005)) (node (lf 125906229502117) (lf 9298167898639304491024) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912858267791) (lf 9372080995515052818484) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 1062927584633159694) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 878300893584719896) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 9371900836136794882072) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038938879508502) (lf 122609506451536) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415253) (lf 765703206855852070) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114909770817673) (lf 1008900885470511148) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443154581) (lf 1144037459110920220) (lf 16443154581) (lf 16443154581)) (node (lf 8389369885) (lf 8781388844198808289288) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 1044925280483147812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942553) (lf 756683904920027152) (lf 14563942553) (lf 14563942553)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 7674584201973245181964) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 936852087995236394) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 9003056047545201262654) (lf 2617368583)) (node (lf 57727112241189) (lf 1134990677302804504) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 10738630676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887652997285959254020) (lf 107212987154460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130853293572238) (lf 1144001175226662940) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510288981) (lf 127557510332520) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 127554087092272) (lf 16443547861) (lf 16443547861))) (node (node (lf 46730922074131) (lf 12885426211) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581225) (lf 9297933719155262193694) (lf 1581225) (lf 1581225)) (node (lf 1585320401457348696) (lf 9127198728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3285391) (lf 12617809956) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 8264852992934283558928) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8264952087519248678956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 9002776796880513089548) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 104466221613104) (lf 3408183) (lf 3408183)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 134156391448686) (lf 22541666230281)) (node (lf 15637749925) (lf 8855193843688383250456) (lf 15637749925) (lf 15637749925)) (node (lf 1080987069898670224) (lf 116562057658446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946281) (lf 855765297221992468) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113809185431691) (lf 116561319460892) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333661712) (lf 864790088797028380) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 761939) (lf 6051162634893771505672) (lf 761939) (lf 761939)) (node (lf 2023669) (lf 936853186835775550) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 13826023502) (lf 117110136283269) (lf 117110136283269)) (node (lf 1135012671898681516) (lf 9371810767442782191646) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 846770199574429734) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843072142) (lf 8264916043329066860560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 9371873825534146887724) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1044938477039058956) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 1062957271447273520) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 9002866889763781591090) (lf 1597579)) (node (lf 417827) (lf 7822320286348798918672) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 123157382692916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 6125057700878335901710) (lf 16846250155) (lf 16846250155))) (node (node (lf 110512261177481) (lf 954852740864573456) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059301) (lf 8855301930079440338968) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406084) (lf 9372026976508780085344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 134150351650836) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44533509398541) (lf 1135014319085289502) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685058227) (lf 13825064988) (lf 12685058227) (lf 12685058227)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403)) (node (lf 139105067180221) (lf 91270471270436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1261056275853262856) (lf 5829855753602429288464) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 21475369022) (lf 8855247895680004816936) (lf 21475369022) (lf 21475369022)) (node (lf 7852630117) (lf 87970325856268) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 801734195516145706) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 15570796648) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 9372080975723843518480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8191291231262545068174) (lf 9298059838636526469184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 12617629710) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 12819194023) (lf 9298239960631389061144) (lf 12819194023) (lf 12819194023)) (node (lf 2023641) (lf 122608164306980) (lf 2023641) (lf 2023641)) (node (lf 13724904574675183108148) (lf 801734202898137130) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936836693155233928) (lf 1144008874291871788) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9002857884217955877012) (lf 6641584558137745408030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553499295956) (lf 8560036922513145774088) (lf 138553499295956) (lf 138553499295956)) (node (lf 140204578889967) (lf 11006246948) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 2080612379) (lf 900799095143366672) (lf 2080612379) (lf 2080612379)) (node (lf 11953940559313576148996) (lf 138549740404776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 90169349013516) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 12617859114) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 130855037943876) (lf 11208302727)) (node (lf 26940786647049) (lf 6641539518842936737816) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595529) (lf 8855446067257749012544) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 846766899831537684) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 98966985670684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055115281) (lf 11274616860) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510288921) (lf 1044951124778221630) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461493) (lf 1310768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46730922074117) (lf 1008913531800387648) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228276267) (lf 7822230222052832739358) (lf 4228276267) (lf 4228276267)) (node (lf 123709622460577) (lf 97865662087176) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 9002866882067200196644) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777367054) (lf 6641584550441164013584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 109962706092076) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040680) (lf 882782497342357516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359035) (lf 129754989428784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 7379472332187444281368) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 123159530176596) (lf 680003) (lf 680003)) (node (lf 62129856913457) (lf 846774596413046804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124972175) (lf 131954482479132) (lf 113810124972175) (lf 113810124972175)) (node (lf 434227) (lf 954862082686615580) (lf 434227) (lf 434227)) (node (lf 680011) (lf 846753704886501384) (lf 680011) (lf 680011)) (node (lf 1908953) (lf 13154648132) (lf 1908953) (lf 1908953))) (node (node (lf 954862087049461892) (lf 16107724912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 138549069316126) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 6051171644292049518604) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 855775192826642470) (lf 3391763) (lf 3391763))) (node (node (lf 123705863954585) (lf 7084360451406527102992) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035269) (lf 9371900847131911159852) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 12617613324) (lf 16175145161) (lf 16175145161)) (node (lf 3293509) (lf 1071971067906097200) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p34657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c27e8556a3bf449c0ed515f8706457c8b55125a24a21ea8eec54d072607cc2938744a3b7061c1c391d8a307460c3cd51d989be15040e291b703b5475e38987110b25475602281790036039a8e9c4870e221aca3c2c4830f09474643e879b211d473e24184a2a39b0dec1d051cb831245528e4c52f0a821fa4416886f074215643438718a38f120c24f51c5906e20d2888c6110d2644428e1c14b060d470626d815d23661e4c4398789237f061c0ce51b38a6a46ca8dec1d1237744b43c451b9837e061488e81daa36f42740ce51b5830a45528d9c15d236307040e851af86f20e828d6c54d072a198c3a440ad83260f7426940ab8156002405651ab8a9a0e543a251a98a761caa8d3c18506fa449c8aa51398bea44e28d2c79b10fa468e3f483a0a1e717242d590f2a34312b42ab519f85fe406a8cec6c70dae466e334866d0b25466636a835ca32f1ad48c751958d921b642c951938cc61d0a8c5c6ef0a9a1b14368870b231546460ae913d88fa44f28c7c7070e2d463617f9012a3171d0c8c4c6550cb6164a8c3c541210620b443e879b21014616308866d2269450e2a29142a30721f441651438aae20b443e879b10f6450a438c54510e146063f5839ea28b14dc8a251638a92458a8bfc1c901e607c28bec2ff212d452626d847d22911f763fa87dca2f7420c8bcc39f22ef20d441b87f0902f11f426d818502c206743c3878910fa21cc3cd881703b613f424951698a5a45a28bac82d22e721f443d517190fa21ec8b3516f821e073a8b6c70522d7151437483830e6d45a60b0914ea2cf1514374838d0e6d45161c29144a2cb137c2ab516389ce14e42b251618e6e457e43d887d0fd20e7a438c52f2242453443884ab10e620bc2ab515d838a1c1c2a3818905fe0e1c1b087e110e61e740ed515b8dd20e0c8a651418a9245028acc3d90831455e4398870a2ab151c1be81c503b5206643a88190925454e4179082a2a3206c41b88770e2d20664348818a29f11f426b84932156420a8a6c5450e0a448439b914b90e221cc43f5149892606748a3c81710e61e228a2c5450e0a448443888730f3a21fc8a1c1db096a1cda8a0c4ed225544fe1b9834f06e944f6249881910d21e540e8513b8b921d0a853d0a710e144e6377854d0bd2164c38986550e8544de24186d70c32164a89ac6c50da2164a899c7f1210a44c641b87a2a25f42a40e8512d90e61e4a895c53b0ac944a61c0908f224f0e7c3cd912590fa1fa2891c54d0dde1d12890c7050e2d447e0df908f223b074488dc79b223321f43c846478a92191a3d8c1c903e508ae01d822a8baf020c3d8886b0ec117562eb85d509a543c611185d721e1445e02280e6a22b0a142c9478d906e1e32889c0bb01bd44462d58640a21f089405d82a5050d443630b80bb05520a1a424c2f101d321243d440e581ca002c074510b8c1e441a884c06309a542ce25e84bf2165441e05a8280a20b14e425143c387620f0a192c227064a0c323ffc82b0ffd440e86d87a6a2030ec424783c0a1ff1ea442482f2a0f7089c83d50fd8162044406750fb8cea18f287cc4e509a543de37f84d2a1eb100c30350f38d26181a878c06b049d186e026861aa1df1f2c421c86710851db6436876c8e9b1d3400350ed82220bc2875c7b110d643a63e382f090c3170433f85de8ea31d4443086bea1cf434417c50e58762169424783c2a1c708840258339048521963c088670edd1e3e27284a28ebf067c3adc75f0f1d1cc63ad88648e531ca42898730a1c3019c26943d1876e0f4286fc06b09a543762e48606a1831ff4431c85310c5213e424884a8eaf1ff43ab88630d7d0aae1108047055608ea3a7c60d043a1d3a424c86d0f911d3e059874e8f7b0884860474f8c5a21243a787bd05011d763ae884ea1b721ac3d847b58442013c2de82408eab1d543da50d98772019c21d85d107c5435e31e90d58c26185429450d385e643463d8886b0f8d1efe43687bea19f43243b550cd876e013c2de83cca1970edc02785bd079d1e1627384a48eb71d6c3c250c990d61ef2863c6170c811dc64158770a18b1dbc3fdc8670ff5430e110804f0b7a08fa3d5c8670f5518862d180370459030e31080c3050d0c36356830c907b1d5441e8574a1830c1c184800d0af6090a323c53909c6158a321c6430af2191a85fc21d00ae092285ec87d0f3542ee2da8726a17342f485d90b8a17b42e4638845318d542ee22c844d18f542e65118a2708962872743cf5106323a1a85bc0530b86092285ac5930cba1902859c5490abe1d0c291843c9a6b096c1298d34a163152427685649957152c851440388060fd42694ca9995232ac26950af8c3219ca856d09103f2106e0e48024882b106c25e84148c370edc24e85b907a1186630d86190a5142ae41785e790e6205a2f2c5e70ad61792854c793214f21cc41750a58a921174851c3d9088542861ec854908ba10fa84fc19f213b1e6c43e8786a1371cdc84cc7a3106e221284bc1c106c142560608286a12717043078652a12306440e381f8a11f151c0df9084a11b18cc31d8592a1170dec844c2ff068d421e17f831ca10b0e0484050838a82135c2968556a10306240ed507f8a82116c26f855a8aa7137c2a9507d817202f4294507b82960c2a6dac2190455340e6da8033005a340a6dacdb5005234ca83cc04501c1) (ReplayFast.packedGroup 6 0x58c1aa8bd88f471b4c29e92b88f172f745ca89390f16139c27684f10f461f823c5cbdd12722e540cc87d923c6301c5448c0505d6473496487e90fda21f4434879b0f16423c5ac820313fa01dc96e893703412f8e29d85490ac24b245438be324f627e41cd80770fda4b744348bfb0f1647ec0a981a097c7080c2358b5525ae2f923ecc5410fb2301c54482eb24a6459253fc153239d24e65ee8199127207045ca8a7f180e3014175929f16b2151c1be913294ff478c5ee493989ea24e24fbc70f0e1a164a49cc53117ba06645ca87d9180e0bac1d287eb0fe221cc41b8793106a46c4841893782a629fa0cccbdd172a066425d84bf09ea139c27684f10fc21e8c3859192900f21a440347e197c62fe496f8a848f471f649704199a57e2f745ca87e125b21e8c92a8c05150a0dfc96c8939126e061c96889f705d201dc1cd92dd0fda2fe443491fb0f16054c0cc52d18bfe11b435286a30c6a18bc32f92598b2644d43768700a4ab14c43ec8a8909be0dec49f89410bfe061c92c92670e021bb492a89fd05d201dc1cd9271033d495623692d30d4a196492a52c58c6a4b42909c253063529fe8fd8bfe8fc32f745ca87a30fc22fcc5ee8b9506fe4b1496a8bdd172a484c4f882e914fe0e6c3f688690f162a045ef818709c2067a96dc87302a61e4c8d852c586fe2f8c542807d25ba2fe48fd815303424a9e3c588690fda0e7a3f0c5310fb22f9c54492e100fa47ec0a992da8fb30dfc96247a397e62e545ee92e7038215141bf92a70f46152429d856108de27c4174839b0fd221f43cd9085169d1e8e0e08b5306fe1c242a283970dd242140c4879d0f3e1e8c4398869106e1f843ec888506c60d2439e827f048a192416a52a797ba2e54973837f253e24dc49c92a713ee0ba41cd87e910fa1f7c1aa92a917ad4b9e1bd8bf3258b1c2496284ab22c14b9694a839aa5c720e48d887998fea1e62970ca8917ce2ffc96fc07d25bb14d40ae92db834246ec8d852d98a76488296bc4e100fa06140cf909d22a94b5629d929ca42714ec90952d388da1a8c35085f725a318bc2c952cf837e4202966c70b258d4b2e197836e90f721f42a2887b0e6d4b262a4912aa547153433192a2a58f15348c952c58a624b0e2a087090aae47e441652c18a824ad48b252bf8e164af62a686ef23254aee3088640a5731cac95bc35506dd4ad6416887d10f64abe384854507124aba959c5310e1207041c59143a2864ac625684ab21354abe3748736a55b0dbc39452ab90fa1f7c954c709071245f2953c1fb031e153c07e81f1038e072404981bb222e04e2952c1fb031e153c07f846703e214943328440a4271524101921282eb13a40ba52a3872a1d1a950c54f0a2a0e540f950a38a9e0424851449188fa124294fc54f0a7613bc0ff8564893f127c1e28640a4b7496c3c5529d8a9215942b0929b88de083a94cc535252f05748a451d1870247448d1523b8a8e48ea94ad12d0fd544ce89983a2a52714d4928529187aa0fc2947c87d0f364202946c1532517139c8fd528985d60e8a943c16303a144f60b1913c8eb3001c4158758a50b14c40df91f58a8e47d20bac6e102e94a0e2d585928947120c29e84a2a5030274236813ea4ff474441650818a8e0e34840527d905e21cc3c981d2a4b721a492d481b906e206a406c87d101949ee17582e913f129fe03b807b14fd06860d084ad033149e638091d3227149b62a6926ca4ef0d243ea87e8a4eb142427d81d0a4e70674938d1eb0fd947ee24191faa4df12b42558348a4db198c3a3526b90b62162934c5292406108a933c6f10bd21c02932cfef1e620c547e752638bea18d434e526189a61c042ff83e2a4bf061c8f7525d878a127a92dc7ed07491e3e241853d0dc21e3a92cc6b50daa1b4c5ed8bff02b645228fdc6d323f5495e6a68f7f04aa3cc290bc4db242d05d6241853d02e9495631a8592a4a720d441b87f1074949460ae81d0a3bf151c8ef524f890605d2926d1570fd5492e29b815b240e46ec0ce52498e12491e1c5909b8a8a426a8b0c54522c105be0bb816f004949160e09206a48714f439752418d96164a90ac5410a5e1c1490a523f8f22074a91ec797106e21da84dd09b03b5487e2a6921ea47746940ed5239a24a0e8291bc15303a148d62a492128127024c0458024a4671c1c8a85231838a48be1a383610faf1f5c916c8730fc11f5643e87d4a45719a4914481f90fa207c25b52298de61bd42c952278702449e89391caa44b45dc1d152238a12459a251c4e9094548862a4846909d615823f9c7f50fe5220e441881190b6204290fc70b0e89487603c819ea4371b8429e872aa4330bbc1d2521782ba06728f3c547071a479a90ac73722ea155a909c46f0acd48461bd839e82eb05d4251520f8b9e181a906c4670885482e3829166a41317d49018592a40f056c0e8520580f2066a901c62f0e1e1c9a900c5b1047944660e8911910f5479e38291e7210147fe26e84570aa947f61c4838f1df947ee29e84a2a3f321f443d916aa2cb14c48b251f781fa085a8d0c7e90fe221f441b879b106a46840ed5105890644128fad165030a20e40ed87a58fea1e928f9c34723e321a43ec51ef8a62137c8b2819d23db20c48f5c8690f1547a637886ed0b25479e84c9166a3cb1c148af51e38e12457a8f0c7e90fe221f441b879b106a)) (q (ReplayFast.packedGroup 6 0x46ae38591aaa67718142fd83cca673016c0525337814a4cd600a8178a66722040c3877ea6631d143a183790c92077c218932f90221e82996c04501bd4cae2828734a65342f48b99223a4464202993c60b0b2e1784316880310814c9600d817890e71e7c4078872a62f0e3498b916694ff1ad453f532387b210fa990d26713ee1caa98fc3d5085d4c7602183caa63702dc07353198a764c5298bc8852262077a98ac4ed0ac14c4e0808440a623040409f530f830a06fc0ec530d8cca1102985c71f0a514c2629887a3037e20b485e81d8a60f45d43d1530583220092981c7050e6d4c062928444a5ff49d438b52fd81fa04e297dc39524a94be626f855aa5ef20842ef52f58b720f32979c4ed0ad14bc66da80e905f54bbe283842ea5db16746da50ab8aaa42ac24952eb83220542772c2ff1dc94ba62d783cca5cf451c0cd52e18176039a96ec7cd05e14b5e30e8286a5a34b440cf52d5809e16f412152d1a3d620c42ad527b8e161d0a906c531257148268e391cf02ee0f32903c04d079947fe3c881d0a343468406951fb906247ac8f7c187242d47863028414a37316bc1e451a1800e1dba436c86d0d4546462ff83d9082142d627390b4a29f010c89ec5b5079944de01f80430941441e03084d2a16f054c25250b58a721582856c6e90e6934d62f4920890fb1b1c89b48738a8647ea24fc483093d21b630890b490d713c496848698a6a44f2433c54123dd216e2a091e090ab151c8dc48538a6a4642428c5412341212e2a790ac908f14b48a748178a8e205a41dc537240d1d3e14a874e906f0b7493d482b8a964832414c54123fd08ae2d4822a815b153c05648278436441a412c2591a691fd612e90b68c43086431041dd8a8e07722adc5410ab5092610d82488503087414043bf87620efa1e0c3b1078108b610c822c885f150c217449388fa124a24ac47d092915662a085588e6f151439b41e18a8e07820ecc54703b1077e2a381de8e73151439c47358a8a1cd239ec5450e7910ce2a18432885b150c21644318a8610c2114c21904511f963fa87e48fa71fd43e94753906e1d4a3cbc8370f2d001e43380068f03219c3c0476590ce1d923fcc86d0ff11ea643687a8900721b4425477d90b61df23bfc8690efd1eee43487ba8fa321a43e847e790e6200a0a2c8730289142e43e850a8fbf21f43ef441f8fce107a1ebc7e707ad208e3f3885490431f9c42348018fce20023bcc82b0ef11d9e41587668f07214c3c1457590d615d23a6c86b0e99202e43588508eeb21ac3ba4575907615d2285c8270a15200e414850a896f209425b477f904212da3a9c823096d107e405841e87af200c1eb41458efe0512003c753000d491e38481c5248d4b4e0c481db8a8e076a95cc4df0aab15042aa52b7831e07ca39dc5450e7542162a39084a2ef14f48bb513b8a9a44ea3d8c54f0f61497e1069234a387089c8e1512b8a9a44aa872c03921c9442e10e910a861b089c18642438442090a120c22104810f261db83c8879f0edc1e746b3890e1aca84ac225212905462448150847b088411e423f844208fa11dc2210475093e111824e8acf15242b345658a9215922b1c5490ac515862a48560894f120c25344a189061282252c4830949108e1dd842287970edc1e5525d817241e21e6c3b7079910fe2a5843e8ad315242b443e387720f8a143c225050d11062a58440887b152c21e44438a96110a222c54b08891d2e2a6874a8e8715343a147478a9a1d1a187c227061d0c2e113830a860f089c1834309844e0c220fbc54f03ed07c62a781f083e7153c0f941f58a9e07d23a2c54d0e891d262a68748a4ab1c2c89151d38de6474a886c2252219030e11280c2a123153c848523f831a06ea0fcc54f03f148061ed84d2a3f70764283842ea3b3061c2a9c4df0a82067c8f68552a32713c48c2c5ff0e0145fe01e80a2a2ef120c36e925ca2771bd489d51658a960f642695133a45a1e72603c54f22fd206635d88188f371e6c43e923e9803152427884690ad12f960ae8be38a82497a3c9c537231d155e29b85410aae20bc439879316ab14dc8d847d98d761f62543c1bf23cd206623e8537103124f60df81d0927316c430348598e0a14dc38b48198e2e058c40c47e18a82459207cc0f301f200923ecc53722791e8e2a085568f1746f40d04199972a1e8c3ec819909ce13b427887e0833306643c5870b22461bbc2a687430c920de43ec87a317ba2e5449c82eb07361fbc42d8859127a14ec2b0844723321a3638087270bb21894346493d972a2f743c587a30e16448c1bc81990fb224e4175839b0fd621cc3c98a8523662fe4369853d23f61cac49dc32f06b924e65f18c00906b151c0c281da8fb31e8c3c5870b03322f745ca912306f21f6426a84e709e214c42a0883505d60e6c8bb8556906b2a1c5fd92df17c91f66385912306f214c42a087d907361fac3f88873106e1e4c41a91b102a647ec8b2908315051f66385912306f20bac543839516aa06148ec815302ba47ec5fd47a389ea1e2c2a6819917ba2e5437792b70f461f641758ecf256e332c1aa81b30352352c26990f11efa097412a8fdd1e5e24de11092008fb31c2c2a686ef0e864adc600893d127614ec95c91850e591e8e5ee8b95256e1e8c1758fe48f472f740cc878b0e161e8c5fd85310e16448c1ca8b55223e) (q (ReplayFast.packedGroup 6 0x504e1c98744a823056c72b540f871e07daa06c6630d39502e275846b0ad150260ae8e56a52f14d40c39296a80f06fc41a54058e0e1c62a01d0bd22e64abc9ae8b66a803161c32053ff884614a29fec2ff070e404a924c6e924914cbe99781e0a68f19241c88748a29314cc8a4515187aa4d1a249d15109254d063d5876ea467136c29986bb24664d029fdc60308da10529fad3f527fa4fec7d053fd85160a5c6e753fb8522376a9facf2f27ea3c929fcc28b05323eea9fbc2931fbd4fd61468db0a7e7012c9f8c5bb04854fbe1c38ee2a7db0bfc77153eb8c720ad28dbc185236e20d29f3c2c70d39117e22f86a2a7a301e42a9534780f24d1a8a9c70922a5102620483f909a54ece2e685cb09a52a9e26b84db09b22a9a5a9c5ad16a54e6e10e828b045546b6823901b062a3d5a779d1ad1de54e56374887b90f61552955c5b7055e090a8f9c38d185947b68f687a2a35b46b477051bd88c6159a8d6c3151d51454e8a987368fbb1f74443519189d615928c1c3ed1dfd45be3749153a3e6220284ec1870faf0bfc1c486e925521f5c1a34d7d8f7e1f22601c1c10a6e074a5f6cd7d1a12046c70a4bd988b6156249ec5311279216e1c0818910b60e7a1f3c3e717d51e6e3cd92ce90cf056c4334b578dbe1ca25a6c75d0c592a160e081d292831bbc8d6490ba1920a02484c15b03390f9e1f38a80902b118c98a43e797ba0f9c1028aef102a2fbc4848205169e4fa4485493fa37a066a485c53b040a13b49f3909d03b21ad493383ab075a4954394872b127e250431a89f692132f741a7815d0a6a4f545ab8a8516950f9e1f38a8090f721ec416486ba3064eea1f3cc0327362bbc8b783e717b1207603b81a0830344b48a9417d830200340be47d3892620743e9831c87cf2fb45ee83e70402061c0ae8535242e1e248f585e7106212442aa83bd088e27c4414845117be2fa4278919087cf057429a847d0422061c90b87870f1247ac2f388310922155485e85450dd24b3c40f890912160f9c4358b4c97b345bc577881517b22f72911c0770f152f660c3834f242e2f649558786a2df2f749ca8c0296a313c42ff8410950b061c35d914893df14d49e89082902b2bbc5ee8a85102a2a0c4f7820516a206149d193b317fd2ff643b8797107527be541820516a22ff429b838710aa056c1a78bd4902b2f7454289ef15dd07660c281bf09b6057429a92e70926205440e90bd0f3245bc0ec49ef840a27bc9118a5d27d62a2437481bf031249229f5d3a313dd488e9ca815d24454fa60ae8535071a21529f3d3a316b14e569d18bf2a13b08349d189fc93df27bc5404bf9a13a4b3a4f7c15d040a08345fc83ad069e0d5c5ca89ef13f70bb47f249ef89b627ec9a089ee97f3205440e90bd0f322d549ae8b56950b2bbc5ee9395150a2fe29d6d3ad0f212fe65fc853127361e8c416917327464abc5ff53d3808e037a90fc0bf00492d4e2d58728950b2f749ca8aef16a6487c542815d223a3014911c5350382446688c92aea43f420c4169173223a2f949578a88a23b0e4c92a4b538a6a487c5428b5302ba06fc88e935ca43f487c5f28a5ca43f420c41693d322e642f4911921f0dde2a229f2c10908894f6e3e28280a72b4f6c5ee8c0316a208045fc89f508b64e541ab8b949807300c54053e3887211e29f0c7051031300e9cd8aef17ba2f9460181c10fb20d3c5eb53df82ba4f629edcaef27b62a0c5fc93dd870e4a129edcaef27aa4d6c542512f82ba14d489753d996aa4f5e85487e0a7ab057429a838710a94f4e0ae85350fc24f46417912d127944be89787e0a79f118c9e6c6650d454cbe9978432a79714442b053c9a65220b29e3c05f22fd4f1602183d0a7870eec29453c18dd20e2490a53bf8cc61d229dec07b02454eee2968554a773198421e53b7a1321cea9dac18527671ba492353b18d76463a9d7c3910ce21d229d6d0bd26b94eae2e491d6a6b7420c969c387038a20b485e92d2a43f488c544921f06f24d6a947c18502c206748a4878709fa4a3a9d4c7db23e244c44409222a28707141c58709228517f602382428be717cc2fe8592a74f420c41891eb02c246fa9d2c6110b254e8e1d59254a7430e443a2539fa18a0efa9acc0ed26b210c29cec0ed03b14d3e0e2934ea7374e6c54184df17f14e6e26d84d715094e6603b91d8a72f20043d7539593ea2a0c5fe8bf900ee14bc8ec466b9ff2123c73e46678cd6199c2c95393a39e471c393817322794e460df81daa71f0f8c269538d8db6473a9c5c1631d194e260c49246a70f072408181f0a70b062490593838dd24e063bf888087e7123c1f9537f8b720f223f2c3610fca21e29bed1c50f454dee31a83cca6f30f6421e5377905e4bfe896915725fd4dd68e28558a6e71bb4359537183f24dbe081810700494db6332882aa6d7460c2aa53698e164d9e3778742a6cb1ba498150ad8c9e42b29b1c5fb0b254d862de83d0a6bf2044419535d870e4d6e0e292d2a6b3141c0ec535787b211da9aad173101a1c143278735096210ca334c66d0cd244d29a9c5ab25754d462668444a69f0e2c41a534d80920f329a5c545030e1ba43a988850e694d26332843c910710b44418734a68f0614076819b10e747ac4395345816e038a9a1c4d103e54b9e9738492a68314cc0b086bb09254cfe36991c6a67b139436b83c5238d) (ReplayFast.packedGroup 6 0x27be0b189eea34b46940ee5453888611041f09452aac7082c8b146f58dea1bcc8eb91890e8d43e624190f8aac31f642848818aabf12141dc84f50dde134aaaec39124a9418e36a8728a0c3137c26d898889271aec2494f8389c614e48e34f1da0c23fec33d90629a7f149c39648259a763e0c4128f1d04be34faaadc0770aa555661ab8240aaaf111c5a8955592ee11244b65553876e0ee404e84f308254ee623383bb07724ee27c1cd3b1aa63cdc12a8f8296a30edc1dc8b50aaa3139c2504e73a41a42a49224e6782c2056c47b486b90d6076a72ec1630a6a447a210ce731cba094c73340f781ee108421f554fa98e18f43098742aa9b14e4250554b819a2d3a9b1c5f126c5214e26d88528d1f0b9c315868e999b15242a78210999313ec28491f4997f333465f8cc8aa930124aa3c5b507a1551632f86590b25434631185928feb015c868421b84361fd2aa1c05f0145550611282870b12009265fc28b197d54fe09382d6a947011ca51553d89ae51caa9cc04907a132e62d88caf808e08fa656ccad19720a646574ca7994e54e465f553b84c20a5c5ca551799760e64a8b5539852e3332a9bc7810f8120d60e28834aa6b16c413c8041047d5476139951caa67020ca98c7670f5954be2c08640aa5b1dd407854dd851a5372a95c5d3049d54a620680a6aa2f0d54a8b422d806602c49a0822caa4f173c127552580be016c16b55238a9a153ca90c37b07120e1c5bb551f8f4e4324885474f8b421d3aa8ec5cf2a37017c12755198c1a0a02316c60b0c59545e2a4854f042554566be82f6aa2701440415511821e014403f550fa1321cf2074c0e921d94e263749388aa1b137461d5341a682033aa85c771019d54262a6854f072d53de02994f6aa0f02d41405505822a0bc2a81c60f0501540633f85c10bc153fe08680e0a9fb015ca7b54fb80ae0922a7cc5c90a96153430886930ce553de2e28248a9ab183ca6a54f58c1e5392a79c675298d53c602b85c3049153be228845b178510be2ac855b09f210baa76c82d277510be254842ea777135c9dd54eba4fa156290ac6e909ae4852a74c7650f95539e41087b8a9cb02d4a6ad4d505e10d16277856486870d1425a8342a9c713c427a80a881a300d41df90c501a1538614594df805a36d2a22c5c12889537605994d6a88b1674a2294db806636d2a6cc4012199535e30782f529ab35f414054d380ae170c868c2f521a20922a68c56b0ade18b2a67c083100320043b454cd81660a02a0fc38f283d25e64bd89790049507e100941ea90300f40929480a99731c42248c7aa993112c6374c6b889e115463554c78c2218f299fc12d08f51976273853d267d0f7e32e83df087953162d585b30e01530e26e84490aa9530629891790f4552fe6ed8f2f053a3f7aa5ec0430b5e101c1e64f0d8c2e16dc15186409e133c3476d86851e1152ee150804701cd52e6151948ca96f14f41e854b5801e00740734f158b6a16e43944d3b9a76098412d82651a5534ee78a826304ae34eaa59d4b31fc93c5678a8d2ca9673d5c14b8dfea963003407054af9f723d441458fdca95b3d446fb82971fb9525ea5694971b9e0a4c6d85497852a525aa56cdf91ea60a447dd54ab8b6e1ca2a54c009002a05eaa53c25704b63cbaa52c01f0022039a0d6c1ad0145528e2db823e9e63095c12d8f30a9434d7448a50ab89ae42aaa4fc35f1f7d52760fe81f290d7135c435549b84164b22a4cc5bb0479525e14e8f24a92b011c11d50bb8c3a443a7b7c53d0dba42ec8e34f3d838221a2794cf291ede0a3c79e4e9f862a3a7aa49cf3f1b7e0a6c7b8549186be3b2a7a2c0c30c3a42542944f1584ba3c52796c38720413c8e7918f2d1fa20a2c7a24f2d851e0a4c7964faf803605fa791cfaf1f3e0a64791548fa38e05faa46c5b704790756022817e839b073427e81d4a917269c22d8aaea91314f431a86dd0e4d521e21884f90aa952160249480a907045470e5481816e0382a3fc0bb01c151f635284390d3951ee0728dfea8f3088c110827ca8ef012c25354758096013c2505473a7921e8aa38c449241951be611862b17a551b62f6865f0d4551ae3d088110f3e151c07683d50efe13fc21745058a0a10b2a2fd1c728be473aa34c3ad0ac9519e08493fea8cb46ec5aa5463871240baa30d1cf238e052ca2fc04d02f151766d28eab25563be2a2dc387205d4ede1c693b7259d516623686030831515e89892cea8ab198c3a48747097e1bd428984a1239e16e48eb545388420092a28c4430882133c29281f8a89f139420c544d808a012425040f9a86a03e220dc5ab04f903e607c8193a86a07dc0fa81930835512e914874881eb03d407d8024a557011c9555449a3ae48ae3a2922b0e8d4f4622b93d0a88f15ec18454458bc2510e41087aea883113c43d54178402505aa1fc70910f550f60ae8e50a20716746da910304914fee04f93faa8770eac77a5439875a406aa1bc6e9242950d60e3819103e5211e35d8846a8674e5c1df52eb838e4baaa18c18510cd50be2f08083285b1d9c422542b905e1f82a14c18710cd509e0e38528a84b10e423b5423807a03828a4c161229150862918746a60b064c982541f81fa07d2a0ec15d09b6506e0df91b6a8334aa4916887f255d505e1c7941581fa07da9a1d3430aca12fc26091dca687145428983932686)))) (q (q (ReplayFast.packedGroup 6 0x48eab3cc7f3242159de23792f2aceb0bbc9298bd8a29b12ac8a653db8bf217bc8eb52b1838a1c24958855a883f107c9ed5359901a42f49ac53bd85d24ef2b39c52f0ab155be2979656aacf080cab3526d872249b2a76c1252add49869339260a4d34f0c93453938a7a4e4aa35c44d28d5492e0c3924aa70b15149c2528f89b64a3a973c4db25cd4dd63779586a6a34d443a4535f8bde1c02853c52f214e57e2195c32b0d5a1b92998c18926e9077622881dd29d912a63a2837901da11449af84ad09524cc4283932e83bb11440ee567182c242aab37c2b92b5a0aca6d8c29b1b612ed64f28079176959b62d986e4acd759ac7f24e338e0a1c626c4cd89023638cab35c2991ead59a624484870615141639d84b10a09599e377870128e718041ae485b89be216a9ccc077033d426e22d93989993137c0c2838d0dd251cc66484fd21354dd6374909aa5df17fc20a51d981ea04ea259d3751109077e03e91d883bb203485e80ed03be077425992eeaccb137cafc56638b6e08bc32040f788c203dab2fc5f72cbd598602395e4acbf17ac2c953c3890a4f0ab2ec45b0ab5596e3d594daacb35964507845b1879596622b8455142d595e38396558c561c62b29c2e305d22e52968c45700f24b424d4c44f135159463fc8840a6b303b49ac84b30865521e78a89f6a6bf1d0c3a2864906f2521c0ee84fd0a0e15549af8430a90f1e8485e8811105a521ab27c6032185593609a86a482d706340b581baac9744b49285649801e00840bc56478efe20c2b22d1cf094e1394866564388aa30e2280ceb504a63aea25bc3d50a0212dab20d1612c4f589c1cf563f809605fab1ec2cb027158ee65d8528ac730a7476c563788aa156ab1ac8230f7158ce0a991b0ac63128497a91ceac5f4df43f8562d809608eab15c44910d558a66948eb504aa3aeab13c7eb225a49d2428c851073d49fe93f9082ac4b45e42ad52358a7648d2b11c6e12209588635a9104a9ef0964a7b561f960e0584599561d9e2a0f42921c6e124854db6080936cac37144c3a2561982a62d52b0bc82f225a24f2b0ac065049d584e2da85b3238d584611782bcac1f144c963560d870e47d29ebd3d71805582e30b9094892714cc249510980ce44228fac52f23e944ce8998362aaf70e8494a81d2a2e3062491d50a18a22428241bc8372af645c44f4560985c60e82b03c0cd03a5581683e8422ac070b941d25601a89a0382859d0b30cc2118c2888513087a13343a155ff8a66463aabec7072afa1c5aafec2ef234b03b48d255fba2f257e629787a2abef208c3d755f587320dc477a55f38ce211d2af8c6650d3957be23686a4abdb3b7c694825f1d6957ae17583a4abd30ba41d14e399bd2355c0878e38abcf325c0ba8c32abcb0a84889557f8b6a0f221ced57f07391b7e1cb90211d2a0c4c7b046cd8dbe1b342c955e38eaa1dbaaf0c4eb2bbf11742b05085a17a4212aeec27f06c5441627191048ef713ac1ec845d0825048e3bd812287af09241eb87b8abb7138ca2695b8979b1db43b149eb93d62f328dec7ed074542ce3308463237a42cc2b055d9a3121d0a249c1610925575e1458f568baf086c02985d6abab0b741d255d38dbe1b348cd47598eb21edaae8c6dd0c761cbaae7c07d033d573602395948fcb1f948c755cb8baa093aad4c5772b515726539807b1355571e0279360ab8b1a543a155c3815634a2ae0c3332b7f012c12055bd8096566aaddd3f3219a3e0aadcc4e3220a4bd4aa654018af65002adbc617050d56d61108225056556ce07d824b05ad56c611782b2a5d30ffc97455af82960c8c18555ad8b6e0902ad5c6170c7956a62c0863ca90734a4a418edeab4f01f46b455a5849609f2ad1c2af0c85568625d8528ab3f16cc2da84a6ab3b15ec2c3863cab3716dc121419d871a0672accc6250571565e3da8414ab2b16ec1205593872240baac8c70b0e594c4e2338665262543e62a583d921f1563e05f82daab1b16f42fe558b90de45cc90550a7a14e463a37ac6f5277d56263188592ab0f0e449df5357882e4d5c20a40f787b203daac2c441088a0f6423d449f89ca127aac1d137037527ae17582ef13d55606348957fa4d61fbaabed24d07414566275845d22b1268617582ef134155ee41b82e3172945c617582e5172906760c3819d236e1e1c284917097ef2d645fb80ed13f955e61438579048548fe1dc848509a53fde06d80dd00493f06274816d247d3a4680e8e91062e415a794cf291f820a641458fc69f83402c1498faa9f4b3e9414d828d1f813e967fb82951f494c462339310aaef523411e85bb0e4d55d66b9905904c63d82ab9cfd91fc6123c73a55718832104c2d783d0aadf016c01e80a691eb21fc9168360811323d447b8024810f021c0008088aadb247448f8024a3574b2425f91aaaad70404991c461264555a6172839caacf11942b184bd098210fc29281f0a9a7096ca6955658a6251ca8a4c6bb229124260c38908a62f062498b54e1851a5332a65cc6b2995532622794c8835b00fc0d650ab8a5a42aa9fbc25f29c1120614593f6828b12040a2441f876a107a1ebc3b307ad45160df9144aabf1534aaf54bb86d2418aa4ec18f293908ae05d94ba84330864115554d89c65532a4dc4ef29354d0e1029342a7e70cf49f9517789ca45da9d1d3a32281141632785050e71) (ReplayFast.packedGroup 6 0x3e4a26913702714d8e380936306b94d46a109350abbf14e427195deae2700f40529711802603820e7c53502ba073ab87c20525915c360ae853109be4b8c2aa570b8a7a14a2b84d23d10b15c1e36996f2ae0b42f49c847378f2244b48b9882f0e6e12ac3d1570384124502831d08d20c532de36d8cb6945f063c0ff8a2ea36f05848db46198c324d8a8ded1eb23795c060c28834adff16bc38056fd89e24592b7dc4f1083156fe2dd95be86530ca48e1561b8dde586c85856818b365a02b6bc5c50c1e5b5a413d0db219242fc2b78826adf30924a7385de9c8b391472183ed1a29340e0178d02adef16ac31e469b913a1a6ab7ac39502121d2c2918527088a133c0fc56f3a2c606bc882507bacd241ec3588528ade34fd41598bdcadd74dbc1629434add30da4370853d2c463e0c394872b02ee16d438783cd24421902b43d1790fc159563f088312c8347ac4845605870644941d155c581720382acbc18f03e10786a3581e0a7f30bfc5b147e58d761f92170c83717ba0b845d682e713c10b8616f82e1142d3fb66cf810f1a413dfe7f48fed0cee3faa06bd0c501ad3cc67988f7ea7b35814294537da6fa3a92790c2951e414df675e82911b3d477e111822505ad427e1b98ece9ea70e140df870522c212d48ef4f25830e24240ad87870f12207c896850309ee07422e5c5cb2766100c27383ce89033c949fc84811f413c967978f53051e3c9241ac07709b6427c41a5365839207c25abc63516ad4cbe1ea844d01da4cba950c46d0bfe565c4125287811602740d5938e946714d49434a3188a64d62277c1ff09dd28b6298911e942700ac2cc83ed091e0f04b2885e2940b06dc0d484d293ab168c14e94da8eff14ec3bf48678a6e59522bac57514260d3c43349c582b64f624d5c5372655219e433857506b2284a47ac709071223d2433ca050aea284c4d58187254227544e28867213a45745168a33274628c2950ca05135627140c385751426219c84e8a2d268628ca47ac2ff11ea4aba84bc707212d49de31c9062913f12ac9be4813a2e645b22bac575244e2752407c38507424ca43f4477f913e4c622a3c547101e204c3bf87a52d0d28be950834493cb056c451c6e911430e0cb2045758aea478c5194575a5f615d244fc70b0dde57148c587268aeb15d4518489da2721c449b3457586f615d451993650dd759e44434575adc65ba44e2853703821bbc276837b0e0e228c44e88a1113e48b48ab917d0f260d8c1b08719140a1ad430682fd0606167c38091d30d7e0d541a9913910be26ac4f28a2f0aea061c94482470dd649dab74d6eb2dd22812b77c52f09be5bb6b179210add75b9c4e256e9945a48443f891c52bf2137c1aa89aaadcf0dec38396e5a2fa48b4b71c7eb24211f9638382ff0fc919a6377866924f54f269ae8707217a4722892d125255d4ac69e492b0ac4b137cb1255c983e647dc0fc559f85e61f2c3aa94fca1a31bbc3a44bb5ab3e129c8e784e526992a9624284870a3a147c86846c38b4a1b0a50fcaa5176a01f403b8a1e954b572455255078c1a541ab70c3eb077d5b7e1ff83c889df13bc2b450c185121902361c48f220243043614757891e1d5c88056dd898201a2759c313062e3acaa9cc5af2a715b6e2e78069a1e2093c03484d2a0330c643104f558026002c0534f41854654d2745ce8b1cbe3d5418b8f409d17406473f83151d15406618c83132031387676f8e1d022236a2b6cc67b0c591aa635486af067d059e0a18166aa6300bca9880828f731ee43e296d78492001414056d5a90a520420956d38a4e07e2a28c3950ce20424a2856d188d65b3e2758560ad9b08241a2521d89c24872ae1c10d00f2570ab65c6e903125b260e2870905fe48bab63c1c703e1559e1058344a9231194ab347319dfa524477446c18286123c35381670e621b02b62c25504be3e1ab61ce5706263ba2b60cf571d1a0c4c80d56bf9ad20fb481b56bd89e213b423d4a218d120fbc51050738cfe1a1483956bb860e470c0a681baad7305240e556b78a5a14c459056b5870e235aa98d53104315ace29b8c88ad631ed412085b1082d5abe43b91c527755ab675d83411dd13e5e7f88f9704b6096412990591ae63d84b55c0412d5316c412055839da20d04766540f8912120c0bf530b8e4a4c2a832d065200e19f480050658d0219fc83241fd831e07f4a07417389d205ccac156a78d5a0c22920c53d2912490439355bf867a56fab52c0510052043c04156a38b36086c3d9c3bf0ff21ecab50c1b301455a7e1458ec0ab1f1144b3954bf82de44126d8d4bf1b61493eac78286996f13a4927461f8c3e0a1a65accb5196e14a266ad66919a9588629b912d22ae2d54b10918ead3b1e444378b550f2658860a99620ad3719849b45699aaa21b92b4bc3352b295a5613094daad2702c406954bfad2652fc14b8df8ad270a7414c8dda9b633d4c6d894bead233acc723848f1d595a3e2ea938ead1b1c2c8d443498dd20d22b45d5450d394cae0ad8854a0c70db483151598a7a1c2c39344b1829205e2257c483090e1b92219c60501424562215c4af08561f9a218c433086212c4995556781fe559c10185110a2a10fcb44c4cf03e15a1e28181e0ad0b0034004830b0b06093ab41c00d00160a7c143858706155a061f683beacff058c6c9567d870648e48b6567b837e)) (q (ReplayFast.packedGroup 6 0x2a060c780fd03e127c65ef89f11501204e719881310dd552e32786e90e7551be91c873893e346444f88aef0a7614e477a837717d64b260ae832f1cad4a6e1c2941c93e32f7c57789f1268613ac9648a8117e22fcc382916317d6136c40c834f17a527c65778a812536552c4f8529bae5206fc27592c90732458c94d86431e1e2fbc5f584db0fb20d3ca37572989d64b245f849f1a81627c2aa5c10d01ca552c6d45727a2e61cf2918c2032ced2f565ea923083c303b40f0572588de4c62b91d14125165c86107839907cd4816270920490e703b422683d5030a21cc90e571fa8ea4fc2b47c5b92789437e86f968eae3b082cb64c3912c355a8e0df8852ad03003cb2495b8aca342d48828f83009a4ba2ac6c1632155076e0df893d2236076a79ec4d71e79544e206847a9d870624761433b867652628ddd1bb0335422e3ea908aa66f00fc99b54e7a36651de8dd9216a78700bcb4053ab8032008c0ca923ea733061c8ded1bd24394d6637790d127561d129a9c2611e3146669b4870b0dde466437d9352a333450492a83ab09da1bbc8cc8700a6a714ec27687270e021a4c29d84ed0e4e4d4c3805321841259da954c4830cba1b4c94583c70e5212c486a849ea5373004910853907cd4a561c686e9030e5b22918caf115d546de26f918d830e4e628c4c65d0da614f478a9320a26344c49ae511783ee07d426885272825440600f802303964f0a85fd2a903821f8c3cb8a329da75234a4c872897ab056c5ea412381da4d640914bd582ba2f52764c37b2319218e26d88629d8b1ba40c483812d913b0e17f92309d7f458c94d90b49d7312ac9174eb78d8e4622578c16102b62bc2751d21b065e588a31fc5ab0d2618fa68fc05107da020ca1685e49733015c85f80ef0ef21eda3d9c5af2699125e24b8b99052a0a3cb2882890f663b3a509c1b92b951fe62e185e129ce42fa3d9ceb5065a3b4cac68d9e892f2e6414a828f2ca20a2477a84971d6a0cb46cf97231dad1e0e4058652892f3bd45cc8295051e5944144849707da3a941968783055608ec0208cf48f0709d469046c3826603922b8c4e9238d125e77a8b99052a0a3cb288289092e3a946cf804705564e5c18883391dba15c472645e3865a0aaa24bcb992ca2125c01782510b420a541478ea51a4209ac3618eb90b861e0c85f449797320a3cb2884970b863a941348eb8892f094477a85a117320a5414796510512125c7528d9f0d86011c69093971dba284c2f18e4d10820ce43fc449784a21ecc5cc90bf1a3e21143b3825117320a3cb288ea51d72125c135810d2a26348268fc2510b42178a3d9c5a10f651b0e1448ea51b3e3854020971c8bbb0fb401796a28ae300e42d091010d861d5c3ff862b0ae221142ee4b999d82445c76185a12ca23a8c3128289065a51dc5cc827504ee347c94a8ebd1d8a5c7c8db97252e412e66764832d047608f4004800d009601042bb857b0b62392c68f8ec51d7e2e6412e824f1d6d5c964208e4b008e1fe2880c0392201445eb288ea3009e0a242de8243065a3b023fcc7f9222d3afe18b830b1d7d445e01783ed0782122c0bf801b222d5c7e14496511d46189494a91b7008e3af476093971d92167cb8f87ff108a5c82b91c5b10bf95c86128826904ee3adc76285c307da1a142f0571f80560a24b288ea30c4a4a548db80471d824e5c764859f22020fb413b8ec4ae3b04949a2571b80ba06ac05156f98b86015cb7c56998b86014cb7c565185263b2aa3bc2890b7617f49b0d295236d43962e196f89db713343804d9d823a28723fec5870dc91e0ea7385e28ea3269c0668a4c8d7b1af46ce828b1b351af614b828d1d451666b8c8da9092e0a347654497ae3251dc1448ebd1b3e0a447678ea50b6e438c7268031092e1c9432186450cea184476d86bd1dba1e0c86690c3009e4d841f2860304a2566c2458ed706220c9c2cc85c11d9a1784353875110811e0e1448ecf05223a942db90e31c9a00c439286430c8a1af476e85871da6123cb288575019a43943fe87832d32090c60e800d062e0c2c766569986220c9c0b481431d9959461488ea51d9e0a242db90e30f091af62c38675067652649cb86e504a2013c020860109163b4c6908ed70b360fb41e096510bc9125e6cf82911d4a16dc76782890d7a1c8424b85870c891af614485b721c6393435e832d2b351af676e86bd009e3b4c2478575019a2c8224bd0e306764e5c3729699092e51d2b8cc28901c953ae1f280a4a8ef0a2494a80e5236d4e5e19d93f0a52b4a5414d82951d794a56763828d1db146de6cf8da7051e36722b2cb290aca322c1bd93968acb13b48a08c9122522e041bd80fd236e2acc0c781f10a2a15928dbc39f252a46da9cbc5312d0e0e7c55987e90fe20d543ea91c5184a1e8c25684ab21154e361cf87ed23d646fa9bcd36f109546de8d98c850a72138c0e0883b16aa30940a9938c90c70df40e291b6902314c40e080cd29d510c63d288870f422044076864f08611fde275845d27964de23a6d39704311af602794768ae714d40ae837d10a90ec698284d283c30624374838d03c105161d885a5077e1fdc3fe88630d7a15cc35381450e994e562969394a87f1ba4a1f52798dde49e2b8bc6ef113a1c02615c52d0a5e30aa248c15d09215c5610690b0a41314e427186db1f065bfc904542181fa) (q (ReplayFast.packedGroup 6 0xbc038477d8efa21c44658913130206242a481c50a764404924870b13091df643884ed0a92232c48981c50efe1df49d586ef23ce234a3bec8711196244c4bb81890e0e07141be877d12fe57f447993912cf61e74481c2e5225a48b48ab83630f431c1c29b8c0316aa1c6401880b301a6433ca8c477d8cea242c481896d01da4e7422687a10efa0d6c9de892a90e3232c4898871225223ea48dc6ef2c1d232e438877f117e232c4be49118d76456a465d6af03fe4504465915f1309240e44d932112fd232e3848707133521c64bb8871119624441db8903123e197448a9083105a45cc4c5891b131a248c5a8d255132f0de48bd498d86fe552a4c5d2bf255e248a481c97710e2232c48883b71316240c377955f0306455485e882d2106265cb0485590cba4b344c649978a6202224c5c37d12ee21c446589112562450c22795570a5a262a481c1c506fa15441db899b0cba240a488d22706f645e429794c30ab2563c48884472aa6224a465c8710efe25dc45881c5132e14bc46590851059232ea6188cb0ab1265e3bf8871116207141be83b7119a539c32e88c3031221aa438c77f10e25abc45f48cb917a111c2278b51119521c63bf8977076e265c297963311a60dfc45688710d6a4abca1b887f09aa135c89688c3216e46c2b19c52f0e0e13d4b9b882d105e45cc89691570e2e4abc35a9633131e4ec41aa8952ac670edc252963312095cde27a852f2986153c0c7923f0dce1c1c2ac958f088e5cdc1bf9160ae6f22a4aa98974ae6b14c42968088ac1325dca6189730ab2111c228844f2aae554c51d54e792ee113caab88ca932f5cdcb3c908293170edc4c5865d132d242e2348b508eff242c3bf8976a70711b45a85183a3063c2a830c18727064aba4c6c44f1315240e4ca9187131d1dfe8d394e72e6a5ce44818089120a0dfc9578885110e26343f991410406223c3bf85052c12238483088feae73539c8e09737a3c60edc4c7865d133526261db8988ae6b539c1db80110046007c00c88d7124655b41bf865d122a5cce8d996aba25a4602a73d4e70e0e5aac8f296ef13295aae0cb972f22be263aa73c7072382457c482490b832e0e64377890b234e235c4c8891f2e6620bc3f089192d565cbc0c194e712295cce1db912d22ae46cc5aa87932e6624524c8c8d70a9a065c1db801100461c2c32e9101122a05ec29d815d0426395a4c4c9910cba2622044c3b70022008c00f801901121974481573382a61ad43c25731838a461ab74c0792bff11e46ba498da38a1e5c8d9908311f5242e485818729ce2634b99890b030e539c97d8902a0c349dc46e498d92161bbcb5581832dd22634a738902931b1bbcb55890b076e0dec26d92110fd61fb48ab91eb2bfe46fc2478eff03d6413a485d7310dde4184b5588f703820dec90887e90fd61f7c89691572dd226343838537212e300c41d879306c61c6418180b3052a217e306859f0d7f1afc485885eadd349540f59140a0c35cc44c490612e6a263492a96e911ed5cd6b778988ae675bbc47d57318dde139c2a6923f076e19740cb83990022008cb99817906e25cc4250573389ce1bbc36d8353238e129449d97318a263bd40f58744ae5f0edc00880232a9a3e0c36d81788927136c249572982ba46fab91c4e72e515ba61bc94c0ad5f063caaf56ab8a9213b491f55bb84f25aaa9d3c4d7274d56260ae8e8ca9573b7c12d8eba9a7f145469f54478a7a471aa1fc00b001a072a9bbc0cd14554c0e31b9588a5af14ec2b052ad90461f12954c04b067208ea8dec4ed0e0146663f0815b26ed0cae2dd832aa31309d4b4b4ef38c1a53820a2c1111c7d01c6038814499eb14bcb5793b097ff45f40b192749023116c4084bfb856a1a4c4124bf5866641e41594bf1822233d25f0cbe1076e19725f7d5f909564c0a5f4c6010d392f86273918897a71ed47794b4f866a52ac11f4aed89ae50fa4fcd447048127d626b887a93e70e3c0e4c54f01fa507ca0b89350a42072426084d100d216042e9828705b124d607e941f05a60b6c0e492d69267089411180fd071e0b4a3eec3890eff1ba43ee92ae8e772fc45a784b70dd7080c8a044b797e22d3c8a0820517ba12dc96c931908ba1dfc4fc89f325f627f437483830c9e1bac39d477f97ba1dfc97d8bf28eff2fa42828bee896f450410281ff096e29140cc877f15060d4c53e817d02c60dbc74644b7a28208145ee81ff030e12dc3bf819913722bb4b2991bd23320e0c57a477f86a61974945804d0da644f495644b7a28208140ff8aef033212dc1a98bd502fa39f225bd141263208145ee818715de47044fa893512662f8417784e1243a2fec3c3875b0efe118c8b98bff17ea151437484b722d52d3e5f8972f169e4aa4a4d820d2dd22f4ca4d839907ce4b6410696e92e461b4c8e195bb075a46b2954c20d29365ba429d839907ce1524b91865d0da601341d692a9227a1ca25a7cb4f17ba44a457752718a765cc28d1d2712439141617783830a0a468ab98c4ed25395cbe8a08bf0ae5b0e5cb90c37b1df95ba610796e92e4151be384946e927b056c49e47dd8fba4222b95c7e12cf359e441c57298db61292844c18721114ea685481cca13f06249d4834897bf1b6c8824505a2e6203432784530a0927c64f8835917be27c45778c0128162f7484f835b106d427e1ad8199213d) (ReplayFast.packedGroup 6 0x25161f283e292573c4478286791e1d24a633896f492470e54338810926a1247e338818f072a0424b7a81f9099a4c0248cc4d710312456a1a83071dc5244617f8387038a0624995941b09f63ae2487c531233111362269150921741dc485905e8943553419b8f82867b471c19e84a08efb063c3be490b891e3a7247dc30b2d8123de106967691d70834a0548e98a66244246bc38d0dd2543c96748cda59e1e748968a329197496c8df48c7872a586a461c4f1082d22fe2ed9290917b0bbc8e848b38a624942458d14b0e31161629e83b70022008c2c284a0915309dcae0487183f6063c43848a786f655ea44bc37b2e61222e29b8b550f3221e48c745858b0a471a438c39528291df60fd94148e7b0edc00880232a9a3e0c2c2c6e102f112a61468da888573efc7f2828f20850296aa693f31f0501c63be890b08561cf42c288710952259c29788bb12ee114495c882d217a4d74487894112ee1df421588710b0a242c45d84a912ce1144038810d0022006444584f1014a5ba44aa488b8a5e4ae44179157225a225c474487192ee10ac2c284510e7a043448580710022006445380a5115222f445888a90e7a1bbc2a68871247e139c215890b12ee161422884a90696222a454c42b1216229c39e858500e20d5c0868011003202944bb8451111e01e403b892890e3060c215810d1216004400c88a7014a25dc2c2845109521cf4038835710e222a445e88b1916601ec4474871821a004400c80a512ee11442978871111d22a6aad93d11251229e39e842b0dde1534086890b00e20edc00883b9003213c491f88a906ae028c23b84129117233445b8cf51185161639e842b021a242c038877d12ee00442c680230032257c463888b07260c3c453858506ae028a2c2c4f1076e0ee42c28019082e1814496824f00ee35046b983411abd22a627883b700220ee42ff83572e36105a453c0710856043439e877d12be25dc48588c7002200640528971089a01e4447d3752bfd222e377854d268e231c48c8185038a4eac1c3888a89531cf4377854d0856242c038877d12ee49549b483790c9212a44af88c7223a24649d58187038a222e278932f12e112a639e842b0efa25dc9b486490e161bbcaae84a925f6243a3f3c1c10a624834066927c8e7b242c45f897700e2242c215873d0fce114426f92b50ab521c6466807912e51f9e3f3877d00e20d3c4af47e792ee01c4485842b0e7a21c448a88c7129e427447d47d78dd20e24844473d91a626542288905038214c43f3442b921601c44bb842b10e21cf446988a9132a24140e087d70fcf4834739882f12a644b40e883b702a60574b91898e8faf112422789752706266239ec7d7121601c44bb873d111e229c45688fb111623dc0c388b111d61f9a458c2010fcf1f9c46b96b510d5229e48587d7114e223e0088023111e0d3c0bc48a78382229c4bb807112161f5c39e892b1196230c49186ef0a9a4eac45884f103120e1cb1588bc91d70e4c48f48cb80e2242c3eb89770e7a229c49588cb02ba23ac491c3930402247e07e911691d71bbc2a693ab294213c485e896f105a51c2465c0710fae229c49581c112ee01c448587d70e7a1bbc2a6887107221d14293941f275613c40e8912d105e555490648a792161f5c453831100461634185801102f2223c46188ad05fe058c74148a78fae0c44011890b002205e44478e6700461634188830b114b0bfc741488f8dde15341db84e70942144ca0993aa9117112422788eb270623fa39ec88b114a223c438873d1ce6113c9ba88a68faf10ac3be896b12161df445d807112be25dc47488710fae255427887e1105e44b48ab889712ce49541bc9285072a264244bc3b716aa1e4c0a9815d0d6a12944ae47d7876e11243eb920d1ce61974273882f128a259c89686db123d10ae48580710efa25dc1db87090856257c45d84df0dd20e244748871288250dc4b189672aae19743ebd70d12b910ae3eb8947124610ac447909d0e7b0d3c44b442b87121ba40c387090856235ca0f834f037a48bc17f88e0885701c44bb870909be1ba41c48871288225b40c38543038250dcaab92b9105a20bc8b9873d0856207c23e88cb04020e3c659496da58223fa4a3c7d700e223ec84e892b869e253a491d3b50fad247eb0c84a48faf242c03888c711161f5c48f88b08faf505c0c188ad069e1f5c45b491fa56622b248ac451096712cc9574913a6d64e42485c77d06b2256a465c3b70022008c00f8019122a1974ab6489b87aa4e12438c87111f614dc29a898890e314bcb9a47e7838a070446b477f8a4e1c9a038c77d00e2256a20ec945283225aa038c35900e107661c7949c80e35cbc4bd88bf12ee01c43be895b2e5e0764008802302f6136c2768011003e244c479889b01c20814b8781c102ba363c4c0924b019a251c49883671c9d07662a180110046007c00c820d2816244c4bc896d268611f426d83d520c22612038c77d12ee01c40ec81c50022008c00f8019117e26040c2939d2e5e23cc3ce89790a6e592a0ecc0110046007c00c88bf03b2458c0bd88f3281225e2038c77d228201c40ecc95b041a226a038d319088e14ec1db865d0e2a07140eb854912ee150c0088023003e006445f8979030a11f426d939d220223cc3ce879f0e0614d40ec815d225a179c8f592450fce12448a8819b083a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c2938c611542214c5ba818f256e07e40fd8a190e16259c4b2873f0e221c4c28f85130a9a13d426985d121b210ec2c993db267a31543808c5b08a21ad4ac64853a22e1c2c1b887410e22214a809c6670e82445c7d087110e16144c809837115420d144298b74a027199c3a091170e221c2c28993432ace29ac85883ad10a70c249fe4667a2a2199c4294b83875a404a429c70b19111e2e2bb851f0a26517c8e38015028e0f149c746678f1642d42719117032e1d04388870b0a2641dc82f86d710a64d0c33391551705199e22e96810ccd455621291549707056c4888b82a2ab1e2c8b1819710a608349a185130e82138c82f86d720ee1c448cd8017044600741128fdf82160b4a429c5130e82138c82f90771f421c2c4b2919c8f173e84385878b1fbe0834625478b8e16445c0e0815b1f4245544b2896718b6286429a88530d6a1e2c4c7807927b630fa8aac1c102b61c2c9a1915512222e1a8aac4db146659043ca5151a852445a898c00d014d20a6298882890a30df442851178e16308a7d0cfa10e160e641b89116868b07fc1a24fa1a2a23e84385839906e244a489851519f422d72898c37b244e40bc1ca8ac6a22f0e5487fc37b205d433e1ca90d0a16f084c77a5089872a083a842c09303752ff60e08bfd0f2541de0118011076e05e4aa85061ac925b0282fd1cf238e263c1db85af2de659249ac41f3831e07fc0f94fdf8a2642c253fc2cf1f1d1c5e29b87030a2644b48ab81d114fe1c5a7e9d6d1041d3e861cc8f998e220c247c4c70b06e2467a7c0c71106113dce02596a89ecf1f7c8be441b8b6e106a3f1d1310fc53d1e7c58fd704a6096c12c8f4b205a56ec6b04af18cf62bc27a2c70906fe227e1cf9161113e1fc279ac17d27153c462d796de99af08fc00595b6890b089424384851e2132f665e826119ad3c9e24195c69e23185c9414f0984b653c2783c25b2bc653c277cc7cb1086177a773c56f05013b7628f84c50e85034e86780d29daf010413a96a09d7319d4ad14eb38ece4b72753c2772d513a7e24184892c7d3a7602195469d2f167412b85c30bc139e609982b69ce70f940554e698d2e5092733c5c9090e12142d593a49cab014408a80829c9f12e4ad04dd58b8a53f4b1a86529b773f7c6ed82951f4136b66d6829705360a347934dad9b5a36ec1458dd49b5b0a3c14c8dac9c934334adf91c698e3115c22d8c7098df287422d8c6e9c2f144421e4d9d87d63672708c3e52279381e014811d01051af635e937c9b430f249bf96fe9a071344b6e4a2182422882659c3872d952fae27092d08ffb00ec3fe429f805254420fec29f03f92bc629b8e32889b1384226449189b612424cdc5a12dc1266614b9694878716a41e14991851e541a4c7c6ef237918fe308863e931701bc681498982525212193c3272d05261629896b2930301048c442a7854e582a4bfc2af294525f69dc807092f701c4930497989d24e4a4bbc533276125d626e963692e7027ca2c49718a72576a19cc339009605e21e1c03b0785244e298891292db4a2c0a981db8312076a49ac03d268924ae549815d160d1ff62d49433043119ae0258333047518860249549289e44f212ac2990536366a083c313062e3dca074c66b202100de074803704a207f41d38107126a03920fec32d12c5041e01b83a712de0a1c30b8935020e07f407483591d76009c1288eb504aa094c76c85a31bd239f46ab829d008602ac3108ff907ca50ca3abc7570ffa3cd412d8f668ffb095c1298ffa8eaf3e647c082611e3510862d28756820f0894a1a896f2a820064083819283fb00dc18881fd25160dd2192c5790ff907f601b831112da03a4128896303fa0c9475982a4864b108419283191e910c967e98f8904a63d1a152ce9f1cc907f601b83a712de0a1c30e82db0212185c2c38579126a0c44074825112c61b941ac91410df60c9423b81fd054a11dc4958c8728522c92152d48b155907f6072897103fa0a945418163148925c674b8e7904b639a20fec0e502c22bc40fe857492df0894005801f017e064a4b6c96d050e0e3c2c39435061525b600d830692c708f411d857900160a1a074c35701d125760e980cd17d50a963a882a4928f2934a0c8ab28fcf168ca6f41fd854a03341a08b2481d300dc074834f22820dd2074c03703fa02fc143861705920d645ca80fd02120c94074847712550d0678483410cf619fc78343419db219dc76b40e993d22f1ca7780e8864b042407e86a10d3a17fc23942a59bc236dc14c8e0683fb0e3c01b854f03ea145429085271e8a0b6a074cae5178e1f9c53b40379d7600dc1b3829f071e50d44a340379d76257401b82c906ce0a9c14f82a505120e3c0fe9435060e03a46d083411b4903a6a1a83070732258c192831304a63b9c0748e1692c707dc26081f50a2a50d4183946906ae445c4af82532b05257e5ce8ad914de4b045d040e981d227524aec037054e0a7c15282891c920b2472683991b1e394c7238e110b46094c07494da92ab0e9ca1a403786ce0a9c14f82a505123aec1c79435006e0c944a3839904a625746c789551ca92576189838f286a0c1c77443259c9a3a9418983191d9a0c9476e40379dbe3c441cc894704a600dc6c789559ca6275433d90fe928f3aac1a083071d4d00de129803704521ea43e482f30cf60c1c77c83411dcd) (ReplayFast.packedGroup 6 0x6f4a0f4fc7871230927d5c53d25aa5c7ca234e7b8a7a129a6ebc16302b62ada6cbcfab1bae0a6c7e34d919b220a3414a8e7a9b2336441478d969ee35c7c8e34f2185160a3c7b84daf85160a5c6ec429185223cfa57ccaf91b5e0a747904daf9b5e0a4c6e6515b801a039a731ce59051e398a796cb5905fe3cb28aad3ad14653eb61c590e295132d64602943115110a467d682911bd1454614e8de8a2674ca43c84faf80163eba6dfcdbf1e7e0a34795512f807e05e288bc5e92269438e0e2913326b943669c48ac6a1731b1436886012d15429e2dd85fca0ef010411d4fdf86120c1c2c3801b050d143628685190e4d39be1498e7a9cb339bc73582991cb13e2609081151b113e06a498299052e383277ec87d09624ffa766c3352931244e0c284df122539fe00d94b08f2f21dc3cb81cc977b278c22d8bbc9afb52746acc5150689296e37781230e8917462e88b45158a356452d87071afa2d0470a8355167d38561bd96e49afb35641ac8a5a9ab350a4b778b3f069e2d02690d22d212d2ff63778123274117466908bfd06b20e1c6ac83870e0e17446be834f14dd35f60df91f49ab329d44d5834f173934865fe8ae30e7e0d645214d098e0e06fc1c3908f0f3a48b41b19157225a474417787a097fb2ff46848ae315b65bbc1aa8a429a1334248948baa9a13489c39f835514e12ff68ae8b9d172e14bc9ae8707070e450c85e8ba123921bbc09192c7173d2bfe8c589c495f336b479c8fa905223792541d2e52c0d29e629892e32105287e17f8b9c938b13c43779184930f14dc97f494b9f06481c882491988c64bca464c3ad1dbd18b633b862c918b168401a83be918319dc99348af915e04640908d08915f348408b8e14911f16741318db490e715dca9745d784ba175a429c6c50d65175e01485d68fb3139c269471780e25124339466d8b6e0ab4871443b851e04544c88d7d05e90d7ea408d6883d31b8c8e7412390e6293c1c887110a4e2304184812310a607d2091ca4f07221c5c37793af00e21c4c21d812315fe3e2443988af21a219b40be88c10a4e507c388830906be1304a6283570322133c0e0870b03d20b249b783af06ea08e415b8049007a11dc20990b9111e1f6450f435f86ae4344377852723ba07e41d682c906be13c49ed94c50e023a342dd815b02c6120415a8a8286bf070405587d9143e35846a2835f1ab1230652783910e2e1bbc9d78aff21a219b40be88af10e6048c21d87110e06144c18488c10a6e07040e88791217a0bfc9ae8e7f1f02299457c8a669183056c0b185d114c922be4398717149e0e4457f812308764d0c45786ef21a23b349d7866d02fa3a340ad915d14c922d67c183c508e922be527887315fe048c245817d02c61c44766830905fe39fa439c717149e1bbc9d7839121a22bfc3368123115e05f4439815d183922be57f8a8c8e271c44389919b28951c5e57f8717116a293c09181c1115e252c460912f129923069a193d5121922be52786ef275e2bfc38b88b5044a007411180170722048c21d81c10a26139c53c894d26865c547ef471795fe293c7c48123087607042938703118a271446485d1123222bc46084e7283e1c5c44448c58876293c57f8efd0876293c57f96490246231428984e7239e1ad45fe48c5844215fc11387110e16144c3728e8b075a42c44629233130d3bf6462934322ba22ba766c5131d991f8e3f18efca0bf138ca2f5013a05e527c80d4fa18446089416a47d9954e1f627ccc791095a5c127c4d375149d3e06a149233170a3b3627694689223056c4884b8380124cd2587c15b24451c5e22d871695ff0d6452747178a6e156438b882e95fb55bc3d04af989ae1f62527cf99149d29e638b942a949f3e8460548f982c6056c54d487d80164c923c5c4e70b5a1b5c38041238f160d643888309087629e443e878b024622ac52982ff0dde23e452a901b15f24ebc527866d089e33d45284af9874e434253cc78b02460d6452348f9a6ea1e2a43ec78b024610ec28993432ace29048ae8a468f173e047d08f8915ed048e3c5870b06e2048c3888309233d1e2e09183910f16089c11288530e611e2e0cb86ef275e0e44868866d02fa1e2c26f812308761c448538873062e0c24a1c8ee890e73a3441ac3ad1cad1e2e3c593430dde4ebc1c890d10246065c21d870311f219b42498b2e8f171bbc9d7839121a2048c0cb843b10e61e2c33688348f17048c3c5843a90e710ec091870309251e2e8ae88d48cdb139c33680710dde1c4429385130a9a466c43e878b239d20d68ae8ace824710ec0918b01106a2b1c26f8fa115ee149ca0f89bb2bf220c48f58357236e2b6241ac12316021cfc21d41239f422bdc0cb8513268642c42769715158e15844dd8185088e0d5c1d5887315b24344581807705da0e1c3248d4d024620d40558afd2bbe2bfa439d343158e4884859925f15f22bf443989ba90a70bfca1c47e3875a40ba3a0c161161d1cfe0e2960c887710ec3858b268ccf584c2d6869c8877199c7d0870b0e7e2dd41c8843b21a116b62d785ad238d1cfe88b87030ba1199e21d90ce8ba30e1c3f1917c8877445c38586670ba210ec3a087110a4e0c2417f835714f21cfc5358663283e2afc4d882ed1d9a0eb47e6473f870e2e0c9f745d186b210ea0d1c3b72abe068caa8443ba026199c3a091171f42)) (q (ReplayFast.packedGroup 6 0xa9c2a98225159a2ca45f08b21251e0d3c57d51f38a822c645948be108920f5437496b71642155423e964691bb392c153855323ba1ca435a88dd088e11b4233813515de01c46d890950d3a445c387872d0a5614f48f9967129762bea8f9cb1b03be180457051178e52089488b50958e521b1439485bb238d237639491dd044a0e6435086a521b218741648b531f5a04eca9a8db107ce23747e3d0610b253eb630e8225294a445a725c2a70aa647745cd87291c9602ec91182869c971ca45778db1066a3b4c13b89810d3a0b2409c4b9b875e4774317910d050e02fc09e846d06ae2e6a153d1dd075a0a9c725910d2b6e1a6405f813c9c970a9c57583a723ba0da41d682251512119c34b80711c960d5c28685f50dfe17a437c89f70e4e397e287806905b604a412a91989c971bec153c3a7075a477415387210d3a2d661ab8b58854f0e9c8ee80c3075a0d5c5ac869d0c5e1c9438f95b7249e004c1279267054e393a5acc61d059242ec143800b23112bae8ee83691c9525561b4895515d5154e8ee85530c5e2d641d6910f2b6e004c00580bf027204f42368fac96b347742a9862f0c6a08941cc910d2b6e002c00f80bf1cbe04f41d58b5920c20f9c1ab8da69cbf47742a995b70016004c2368e5f1f5b0d5c0544e5f8aa64774adb80c1283e02fc886955d09be089409c893d87560e645f08357069e0f9c489893c9b4f08fca594bd5994e0f9a5cdc287221a0eac009800b017e02a409c4b5f844a2f8249ec17d291a24f45ae4b598b26372416d85cf0d45244e0c2817d291a24f448992170f0e42f49678c24922747cc489493d82b6397c73a82971b25244e0c2940728361e7c0ad8fd723d647c46168b9b033e09641a445538aa62d640df853109be47744898369075a2a242238555105e44b40e8893d0d7a2f52544c6a1059242ec09e491396b21ca4a5d8913088e47d2489c53109be1554489882f06f244b492a893d1f8d1b2e6d883e68aa72d640eb855123ba089429e85530e521cb483095910dc21b7430f8dc9001602ec35093f1088e36c44898b4b071a2a222a9d1dd16b2061429883ad0d961c3c30f910f017e04f409c844700de154a365c3ad06d214f406181d70a62137c2a882250e4e52243658da72aba372492286a10182072c223800d0aaa039c4178255225a24f45a54b5996be14f42a88b590e4e1b2ca4491dd212a0da4061853109be0894aae8dc90d42111c2aa882f225a49140de81d102a6056c7d686bd1695491629e83ad090658ea917c00b018221f4727963096b3477484a83ad06d214f4293870b0e1e187c38e941f221e21f4b22825516b1425629e8d3f0e521cb4ac8941f0dc21b7430f800b0176090c6d88b59969650645ac4b5fa12a1ca41b4817d075a3eb4a04942916bd3eb61d691dd006e0afc7d65095a12a488e30e90ab8df61a7284ad1dd21564254a0f8b7aa1571ad40ae90ab088e1a848ee82c90a6205740c392e700de04ec906c0bb050d47d637d86a4978b2f145a28ae3283a29d28eec36b0c721ca411286fb0d8a1b448df51c7844a37228dfcdc90d39436635085c90d49418629e870d0d961caa7bbcf7705163df27f1c3b921b201c2497c22720c224ba7dec28902c659fc72f953b1ce9372633280712a89073e0df818528ee073a436c46710d934167f18dfd051a3ef267cccf904b609646824cf999f209946e4515b826e56ec3524fbb82760b243504df9851a37fa6e7c52307be27da6ddcdbb1b9e3eec1468df89f773eec6e7c29b051e373a731c01b22b5396e7318e5a9d8f05f4b248ec6a33f120cb854f199a62096478c4e65862a0c5c7325199972a3b7c75d850104b624dc78545018a023b7a5a5cbd717b62bac9598b4a9e570aac11d804102713c867958f211e7d3eae390871f1f55462609e813908da02a4009805f050e196416d50d988ce10fa7d6c357039105fe007802102fd3eae35992c49d8f27dc92046bd92aa1af41b4835915192556763895506d24362763d55d1d8d3b6600a800902fd3b1e1b48b070d7a0d645494d8f9d5e02ec12a4c29a6de064a5dac7dd14a51af635e827f032e25541d6836b06d230a40be8bb502ba39346c78e471c970d5c4b14d8f852e0a646c7910d1ca530a606184830a7a197494592d510fa5ae4adb861f195a14a25dacb5f2aba3eac61646bd875a45044aa836b06d22ed435e936125aa19b432e8e4b02ba55746144e4b9c9639341468d8e98532d7c61492b318592ed60cb81c112aa0eb41b5836906ae0e9c15592551d5e1c943908ec723aa392c5da815d16be3eb46164ec78e421c9492a8369032e07044aa83ad06d646247d691d5176a0e24a1e8b5e9d5f125c7638eaf1db1462e01e80e69d8f125c7635189875a0da413f849723124d8476c82ab1d5f0a2c757518984fe065c1d6836b06d21c94390948d0d7a47545da8c2d2a920574b48828b1c993eb6384934f07161e74768922d06c60a34147828b28b93eae3848fac974333245d04da786d20dac7d584bb09061c749f8943f0a5109568c482551d5e0a5c6d351899d4a58e46cf496f825203924aac36906b225540be83ad06d625bc1d6836b071e0d5c8c4496f806e0e3c160854f12de07d40fb8357050e14842c08d02a31307242cc4dad875a1af257ccdad15f146160be940892ab0eb41b4853d0da6139c4aa945ea2f3) (q (ReplayFast.packedGroup 6 0xec46e83df07ce0d5c5398ab50d4624bc5a98824956b04d47524a73818200ec46e83df07ce0d5c53984810c6a52bc4978d2d156a11b49a68b5f1e652ad646e803b07be0f9c1ab8a73125e34b406084810c6a52bc3518ab5294a52d4aa290612a9210545d9492f82623a9246ec0c107be0f9c1ab8a73295e120431a803b11ba0e6433a810d125e34bc1328b591e2e2d0c09a8ea8968743c435182cd0c4249540e48f4b082a2d0a5acc26521ce086a497d4af073219d40868131026604941d786a31c420b3478b94a709a923761f2934d1e9a0fa41f68f4f026634ba01dc0c107be0f9c1ab8a73090218d4a5788dd051600ec1f2934d1f6a0fa41f68fb70266351201dc3df07ce0d5c53988dd05160304a5784810cea00ec23686a3125e3ddc87882cd075e04c43108414925f09842ce810d1d2e20fc86d94f11c5a04946a2802d154d00ee1ef80c107ce0d5c53994af11ba0984145859d090218d433a810d269a3ed401d892f0d462d647bb8aa71d2e351441f812521b653c47164b59859a49540e48fb316872edc1c68b42925f04d476048dd87be03041f3835714e652bc2408635125e23746a58b5908da4d347ec8b5f87da2eca5acc0c107be0f9c1ab8a7311ba352c01694af125e167424086350cea04343518ab5154e3ddc5a9c5d3049e2bae004801301cd2ad61f283ef07da4d347f94aa780a6170ca1748dd818252bc49784810c6a19d40988133024a0ebc35182cd1eee3af42ce8e2f11ba1fe41f283e9269a3f62497c25704c624bc7bb4a73972a29cc553900704ae098c7c3892f925e355a553c26104be094c6bb892f1f3529ce7b68f3f04ca096c69c8f1f125f04c409983af059a1a8a26ad0e729e10f9e1ef80c109aa4fd4497839907ce0d5c5ca8eb51e16098476f45bf805e347a26ac35709a9147e1dd8fe28a03144428a80c489ab3b4c5ab823f0096010400490c307be03041cc8675021a135412785bf0a023f94539828d1f72351428f8fb494e733fc6f98df70a3f0fb42cd82650bc243bc17c450187320cd473d83e72c7a0eba26ac3df1da62d5c11f804b0082430c1cc84d5172a0cd473d83e729563c2a26ac0c1021a29746f48fd91a963df47ee84a787da175a1efc0c107be1354a9a8501094e147c1d5813b1b7629cc34982d4951329747f24a7384da24f252ecdf91f7d129e1ef84d50a020e641f3853d04ee3b4c33590c3066a129a280d5350a3e050226ac0c109aa4fd41ab8b950a02030426a93f5073224bc1f3493d8b9e5852497c34f125e2f82489c0f10ef21f3246ecfb705163f6a26ac0c10d9613523edcea91d820a2c76746cb9f7e575c7f244d587320d5c5ca84d520c20f9c280c5012a3a57b226ac4d507be18bc3498357296a2e542f68b530182164c2e7953f0a0117b61dc83bb087a01c228fc27719710f7e34c84d481830f7c1d680c123ba0e645af83e70a3e593434e90951b61147e1ef83ad0182135637d872887bf0304a5d80c107be1ca41d786fb27cd0f7e8ee835712c603041d38a8907be147c34e82870df61bfc37c85e92406143472f42a786d20a9a060c0c106960da488691dd17360e645af83e70c6a56dc0058da6818347741ab80c1075a0e9c28f95b6818347742ea862f0c6a08948f480c10bda13542f4859313ee3f7c35940c1a3ba08945f0839917360f9c100820d06ae52e4aae80c108da04d434c94ad0fb61b2c55384e118e91f6e0be87db151d13560608357044a2e6c10685d50c5e18d48f48bbb29721c0435184d505862374098882491bb2e6c1d591dd044a2f841cc83e7040208340be83572972557406094ad11ba2d845808913151d23765f0839907ce0d5c36587db956a3ef452946cb927a2c8a2f6c6fb0d8a488a2eac3b9077601c423393488aab02ec886861f0e590a9e35e8bd68183477406083ad07be0da415383a715d60d5c28f95b7050e2a24286869d0b02480c37f86f91cbd147e00580bb017e4622153d1dd01820eb415383df858e2d62153c0c10e4242aa060c2a70e5242ac060853d054e0f7c28f84670e52197c30e8071044a44d228fc72923ba0e6435086a505923eb409d813d22b61b2a1efd4bb054f030429e91dd0c6a2e6cadb800b054e0d5c11f42a7a21a0e643ed40c18a3e1cb4886851f0e5a2e6c8ee86350e560f7c15382250732030cadb800b003e03042aa846d0d3204dc2ea85ed047e237443e922f07ce329c2948a8d295a3ef46658cbd14e5237637087dba9660f9a2f6c24d04fa0cd4acd4555a3ba030c39695b701822e6c009801b003e002c3958225073247642aa946d0bab18bc89a45558e5a18d411f80a90aa64b14243906117aa14a22a9c65f0bd61a8a28fd1dd044a1c34387861f0026002c00d801f0176154c962851f0d32597c2f680a923b1147e2a98b9b23ba089430f870d0c6a471c00f92c50a4e507c009801b032a02ec005870f0a32147c1ef82a70d46111c1d58531249e09342ea823f09aa155441690bd26ba52cc52e4553a3ba187c00f870f044a1ca488b869d0cbe44d21efc2a714990d1e05d918a854f150411284df0aa60a9c7258201030e237431a862f2aba47d435a88f3159a2ca41c686e917c247a4590919308fa47cc58f84671b9e1cac28883df258a214c17e934907a61d4c3ed834696bf0a9c5af4edb897a3b6a911cdc90d4547d6aae8e4b0402) (ReplayFast.packedGroup 6 0x55845b14d458a764da438586d5131e1c9c1a990f283e70d1428a81f29a870bbc91d48a78382229a0b3d5192a6e059a35fcfd3232118a629b81c10e0e0dec6a192111c2a1fa43f587df225a455c84b836318061e4c38c83030c1a02cc31486be9a8714dcb2b924d2c051d7e415807d0ebd34bea3f82b49a43348443f4d2d871e35f268fc0092e2133ee76a8f030d0a3c0267cc45d0ad1332e37794c52a9d32f6ac28476994f47ac8c64c858a22148c3954c8384223bd2640c637281931fe9578b3298ef192446b44ff89c20f5432786e909fd31d6ac5912098db4e2464b4c458a6e219c91e9606983b0e1cac94bf9a5a659725ecd329105a597425684ab248d2f56a1a936f03ed12ce1bd870909652eee2988bd896af0334171957a89670704298916b09661cdc44381d30fe62d5a5dbd12d22ae2bf25cdc12324d92dee22d84b296bf4b04b958c5c96b30704b034b5385de48945ec4b2182464d9a55ac7e90fe21f548e2926f0f452aae10a8ef494fb44b48ab81d30e32031cacc49378706137c1cf855f94fa457a282c39314b510c62af8937164210c463f85052582321253ec4fb2c5d257607280cd1bfd24de1ac8aaa8a0b25745bd8937190614148ae8c1c8a0b25742828b7a926f25745bd89372aba31122afc55f188925762af8c45103f0e4c3c4c34f14b5157e2188c7f14fa2c82218c43119062574622855f23ca32122afc55f12ba3114b908789072a2dea2afc43119061e245bd8ab512ba31148f28c85103e3204101857505de111c90c87ef24d6157c3488649219d157e40f8c8112ba31143c48b7b040615d490c87eb22ae17642188c8312ba311459091e5190a14dc55a855f0dde465c3804ab5903e32044ae8c450f122dec55a82030aea0bbc800895d188a1e245bd8431190647946428ab5040615d440f8c8108a6514463b4ab592ba311440f8c810ad23c142758c6d08b22ad42ba495d8f122dec9a18c85040a47f240fc78916f6207c9188574903f1e245bd84311906207c1028c4523ca32143c4894116f5207e5908c0118da043440f8aab2b8601e41288d292e264c746d48eff019a0f0c75a80412672387240fc78916f60d1428a81f3103e31144ae8395190925762188b52903f1e240ec8b7a8f1324dc6228789155610c4641971d103d1d7e3af8808903f32145438b208f132c842188c83037e141460e89ab10760de43c88a5b217a4d3c6424505926e0d3c622443196be2aac2828b7b126e31142188c8125b200ec636857526320d3c2318b21183a31dc0ad844c886314145bd8937188a14ec21897150ae910c62828b7b126e31145af8aab030a2d64642843118da0d3c5908c1d02b62fe4902443196be2aac2828b7b030a2d64642853b09d6578496b8b2118ee111c0df8431273914165af8aab16b2321429d84ed0dd65c3c2ba8c4507061e24640850505de31dc9cc95e118d91e265ac8c850dd22d7c55581870dd615d459093190a8a4b642318c6d18ee138490e83d51e4a1e1c3c48c1d103e44b493b850309ee25725afd49b188a24dc94f8b7a96b34e8c622893725f62dea53eca7d183a2d0e1bd94c1242212b4255908b0fd129f62a88b43190a4b0453e4b57823e0e825a1c93716f64bec6418b43183a5b9c5904b4398fe0d54b778aaa956b2ad46428b4316a747946414b43926e1bac5bd4ab5926e2dec1018ab52356320a55ac93716f6080c8f288c7190929f61aa8aaa94e70bbc929495587024f2249bd129164124be91c916a8e9b0cf43a648f9857a0accb0995aa867b433419e48dd841a458a441c7051162459a27fc88309fe4d2a436c38b2a9520ae270807d117d1d36a3a8e492b2a59121e1c74d0785119e010800f035e05e2153c467054e18049e642a7a54a0a9c100835c8f7b011cb54474191f21d0452445259ad23d5c131903e87cf04fc01e813c8557119c35042a78cca03fc233844110561494b4441c99cc607520dcc1b9250d0306a9582d280770d6401d836b01824fac31c8729057203741ab96968077030401d8369075a48d415581c9054e0f9c38eceb51dd25a9c8e184bb9e260c6472b42a786d225541538a7d258255745ed43e785fa0eb41d3873083930d5c01d82ab01820724390871d0e462be425d83e6839300ec1558369018207240be853d240647540be853d2c922be438f84bb097318d432e91e9009a464c89e41c9855607240608dad0075072646e803b0d7a0aac1b480c1294a1ef4a5a8e63074e24bc31a862f0e4a1c7c8f488530e0221b425c81c891bb00ec35e82ab075a0da406088dd0f7a17a437c94a5296a3eac497cf291cca3c8a46ecaf90e4a1c7c34c84bb028204f437c805b232617a4054800f001a0c1c7d544bb80e2147c2a580ff2201072625d907d24d207240e547bd9cc60c1a1f3c6fb0d8a1b4434e94b52a890aae01d83ad06d203041cc8675021a4b543de82ab06ae0cec49b823b291a3cac95480410d3a0b3c8cc86bd125e0f9c6cb8a7311ba3e7c18b8e6a94e733e46e6492f9b2224bc539828f19fa370c6ef85dd1bc529ce70583171bd924be14682951fa20c5c80543e787ce3e9401a88dd1f523e9c6a18f750b420fb455348dd85363f147bd8b591a910f9e6e98cfb1b8217746e842ab80760da41ab82aa80770f9c01d804711ba2d5c1a5823e91bb566c9f8872887bf25fc1a592aa8077)))) (q (q (ReplayFast.packedGroup 6 0x252402b856515e201545438a2e80ab065c29a810d06fe1e841758a8705ca2e7c2a2805708fa0e641cb88471b8640bc04d83731ae608bc7b0802d04521eb43b3807f010e45b4374818b00aa13649c0494980ae15944a48ca11946420c578883917261fcc1be89ef074230dc175835117a1252602b856515e2252464f88971721252608680570a6a25245c69083105a20bc3ef912d22ae35da578c1fb0f330d54afa45658aca4794558856523660dfcb55456580ae15948e08ac28acb1e6402b8c1900ae14d44a48b81040615923cccb510f320e761ce8903a56a420a3ccc0570f321c144ec8879870645ea39cc7050a6a1ce23ccc10d0a6a1c141bd916d03821e84481887e8e7346cc1bf87910f321e848b9887915e21ce25ffcc9f17ca2b025a8c05718322ffc1ce8ac328522d4260cd1c115812ffe08685350e0e0decb9987a1157a0b9484191c9105e1f7c89691571b4d2e7e29a86bb229a4f825cccab3229230925c7c16311452e261c1973314d52d4661b8ca109ae420c41891eb2e520d545614a85a2e644b493a916a949f35f46194a2f97122e445c789eb870648524ecd15f193d275e0c781fb180e07c40e380930271261e35d89869293423c3ce91572cae3422486d14709211d1e1ca8747286a01c46144747872a24a408484d103ed1b9693d863324511a363a4874709a25b4a0eec03d1eaa038202bc05703ba0e641aa868c8b1f163c245857f0dca0894110800f003a0e644a4858f091615fc372817f044a0884007801d07321a9448682b701c207ec73c81ba929318e439080e727ea0662486c22504420664a5a8af8912b14945ca489380e213d4377854d0bfe1bec89c9279090e222c1834891856a1ef415c488b802a06349c747d3856a573415c41dd80ae077427686ef07322504b07929c8f7f05f41b88e8c8d1b293c95e41dd80ae077437793bf06f250748bd8aac83bb077402b439da3822aea0eec6ef277e0de44a0917b2382299a02bc68d03ba015c517835516fa397461040578d1a07741aa80570f7e28bc2a68399149e14ec88082ef14b60de437787430ce21ddc3e981bf05de296c1bc839d0d6a222c8d289488fa7374448647bf86aa0e641b882ef1fc9015e34681dd06aa0e645278a2f0a9a015c3df853b22021f4a445c1bf13ad1f4eb818399149e1ddc72e88948f7f1a340ee835500ae0e641b88fe52bea0b941048d091115015e1aa8399149e28bc02b9703112622443bbc6ef09ea1f4c29d931922821d0c2a686692336263c393848706b606a420490f280af1bbc1cc8355149e1d0c52d8371058e0b441668fe51f1e38fc7df82e505d6015c05a8b9901de15bc3bb87bf05011f4ea6287d293af28cc7cc88689117397450547d38a761b4439343a58ce201c48cd41dd8d1a1f4c44589d7074a37a44f5925526d20de433889d903ba0d6c6f641dd9cba077461349d993b2397450449eb874a35224edd1d726cd0e961aa89db09ae14d497d87a310721fcc1ad83a505d227acab08b9e93b728243a292fb1475275e44587d30d1a275c1aa8a8509ae14d43d188390fe6276c92a8379073d276e26b85350f4620b485e91cb13b655844e74a858a6a59d24ebc88b0fa637a429a92fb2cea135c29a87a310721fcc4179157225a20b43ef8b4306f6282cab48da691171a344eb8355185e222c72e8b88911730bc0b192fb193a1aec44549d78fa637a454289d705de2d4492a837907361fa43f590bd0fbe44b48478bff16c12d464eb82ef23a236424ebc9d71cba281a542c39514b521ae0e0837b1b990c760b186bb06391f4e3468b510fa637a44388df924aa0de49b485350ce20b441ad8ded037e423c0c48e5d0f3a21ac613912d088e11245428c19018e027409d4ded8a6a2d8c9fc8b470382058c6f691b09bf321c46a4c4d724fe35226f6cdcd0f221e543ea87d124260d0a6f4c3550d191f4e5a8868d10e22e241aa8e5d185d1f3e17f90870fa61f3c256c4ad0956422a6e9c51503e12d46346853516a2374c26b87a310721fcc1aa91af14b5374e8e8887106aa296c1bc8b611ba307046e64afd83822bf438383648f431c1c0e083a10fd21fac3ef912d22ae0d8cb2b87a09b9f058c35d83a5130e1faa5a8c68d16a249fc5a882eb06aa0d6c72e8b9c96a30bac6e78b5110e20dec1aa8dc29b9f21c41ad8b449b8745ec6c8cb8b2dce2d824cfc5d11791211e2e88b488e8b058c423468d9b221d148e08aaf2382370c1cc820f09da44ac76f82e505de267c68489b0873b4c6422393690c9249541bc853b0e1613b4377839d0d19370e8e0839514b626844d6c37b1fe126861a989a0917b057426d8dc28e8b36448e087450a6a22f426b87a3105a20e485e87f3135a423c8e682ef14d1350e0c483811a8526b6847899e917b26b453388bd15711d166c887449b9b4b945194a31946247fa3a2c6ef0732085c1ca87450e9250d4293871103ea0c3c1648399042e1cc26e1c2ef119536466c88d97118f080c4634dc189e21c026cbc5351b2e135cb764dad89ae14d4b764da783820dec3d0870706c5365e8e08aac9057112c4154d919b2249541bc8d97263211ac6a2912914c62d7426d92a71211365e6cb91c114c5365e92a8379037e50748c38aac9b2347045318ab1155e47441728d089aef0704383837b1aed35f61c091869aef2bf41b14d49971e) (q (ReplayFast.packedGroup 6 0x147e12282d4853f066402b84b3053e2e02259c35503410d0e51595e917810a7e72e8c24848f1bc437693028343066402a80570732091c0d0829f24e2240c556429f86863d4c55841a180ae01540cc824707324a6c0d0927104260a7a123cab30ae6091a1a1d1e514d506860cc81a0863747945c5429f87325cb2123d1c114d906868f28b888333015402b81a1048e06641aa835b0636240c612829f17810c6e1ad835503324a7c18d90bf183d0c6e6198bcb053f0ba4435419983320a7c1aa929f0636420c416882f22e644b4259431ba17e281a153cdc907764f94038419986aa063c0fd8c0706b613d42a7839901fa147c0f892810a2a148429382a706360dbc0cc8ed31a7e1cac31a95b70d8a1bdc9fa90df296a372416b431b831e13d431c87270da21b1437d858f2d150c0614e8da2853f0d5494f83990602135c14f8a0d0382058c51987910f2a1f543e8837b10d60bfc1a1831b04a60d6c4f6429f831e07ec1ad8c0701fa147c0f88515037a149c14f836f033255dc69f8ecf1d5256dcb4f429f8c721c9c35a86d10d8a1bec43489512d15091e0d082470342015c1cc879906e20a7c2f2862709ae57e4416917322da135cafc882f225a1d1429a870716b22f6c1bd87be8bcb0a7c2f28627920632422f2c4d72bf220b48b9874522da189c3be83790bc90a7e1cc8371053e1eec65090bf18611eee29a87bb0e0a07041bf8b57173e2f5c3df887f22d91efe0e0922d2bba29f214fcc89031e13d424587bb06fe2e7c4a7894d053e281a3ddc5351866058c35d87ce8f330d540d04627947e1d1450645e5a2f630ca20fc5e5285a021a0d0c05500ae365c91881a123821c5429a8ab3134e07041bf90bf151a49dc1a984b72ca62a0a0d0c0551b2e48c402b81a10fda48c456187071366107c89687eb0f221f7c1bd917d15260d4c1cd82e914f5068602b80550342057424583990f761efa0d0d2970d6a0684648879906a6189a3f6d1e515611eee1a991e523de0e0c8f58bbf14521fb4af44799830e2e620d0c15d09da14d423485ff0e021334b7d841100de0ef448681a08e73130426887008c974b948d8462797824b7c639456589b65582256d419140d01fe37493b680ab0154256807f00ae159494f83550c4e2e3c9c48b628c4f2e4472e8c348acb01fc02b91e3183112b603f80570aca12b41aa85350c4e135c9614627971e30ba2b2c07f00ae12b48e08903157112b664f8c19210620bc896853506aa30d40b191b0883f46cc559407f80fe015402b841f095a4a7c1778399072e26b2284c1c1146512b603f8057129214d4b3a8c8a883f01fc177805500ae365c20f84ad2c0a21ac54944ad891605f4177815d1cf9107e1778535117a2acc36a853b021a1c54284838306da0e8439587e90e0647e2180ca39095a26544c984f50916063c14fc1fb01fa07c460381c7012606ec0ea89d680ff015402b807f053e5c0c94f8355060242fc9c489ce8603283472e89dc853f01fc02b8301083e420c416882f22e644b414f84b3838228cc9578a0c853f015c20f84b3210620bc896829f038228cc5278b66853f49fc14f44b3932e1df220fc41f140e42fc51c441f883e12b4894829e895b30cc72e8b8c883f063c3be81fb01fa0de40f881bd073e1fa43f59173225a28cc9578c3286030d5403f429f971e2d7203fc05500ae365c8e0931922820e6403f820f026a04dc0978399072e0dec7f88d731c063904175805101620a7c3b08775225203ba03fc6eb23c626ca039c38327190156039805500ae478c651405580e6015c383805500fe457c1808a3c873b1364a354301860207041bd8dcd06aa30d2180c2e906b62f3a133c1bd03e101fe02b807323ca3062039c07300aa015c29a847d04ce0c0417781c1083e0704177837b1b9a01fa180ca3f06fe4abca0c88870fe64a24180426780ae14d423e826705de07041ce841f8a8a0dfc384946f2af60e845ab864b0c9e03243f487df0a16107c1b1439d917a2b0a133d1c1136101ce03989ef04ce01cc02a837f173e14d43d082eb06030d541ad89de84cf01cc02a837f173e14d439c87a11342268a039c4ad073a015c03988e905de0dec1d087eb096647441aa8b6680e701cc123c1ff0f3101ce1cc807306e21594245817d05de39d2039c35305de14d445e88d1119e29ec0e08707114e0dec9448c4501960324abe87e90fd61fb435b86b90fbe44b48ab87bb06c6425c8d887190602189ca8c87c10f5620f40039019048e01cc13344ad80aa015c8e089b30e0e0d545068977103212b443749879ab207c2433d0a12bc114261c184b707422d5c3f4850923f11e5e066879710cd23a602b82ef23a222f453644b382c6261a1cec39d00ae015447489d9194632742598a3a93b3015c29a89d9120659d451f49d9946e32844a4c2ef2c0923a64748dad0e0e2762474c8e9210620bc8ab912d105a1f7c29a96751aed23a61aa894913de27ac4748a0693df0bbcb3e4949947230cc1778dce92570e64423c2171de915960b1892a873b015402b8847073a1592423c0550732085c02b95f523ca2ffc1cc82171dea14d49648abd2cea26ca2b2cac31942328c51f91fb20fd062e892928880ff0d5461b405580ae159402a8af104120e641cb837b1dd60d541b840558aca252402a807e81375064618407f95e24e244818b8a80ab) (ReplayFast.packedGroup 6 0x54c39b886a8c53100c9458153225218a236bc1bf223e13ec998462991462e32201c65d076e4a2c369853d09ce120c2a686ef26d21c2c8ac878b0e02184489d91c310a6164cb24835b034a100c879439b873618a421886d70e7b4a2c0a98a2c8daf4a2c0a981750fda2f8c53646298e161794218439b873618a489481752516054c5c687bb14cd18a61cd8c6d17090e6e385839b0bcb4a2c197921a873732545c2908f217a1fa41aa925506f20e6c175835317890c6e6198abd161e2f2a010c0c900420c6c2f240cb8dde2c8406589c4863744a431487f306350b4e3778b212cce032e1228eb680430324010805505a60d5489480cb0e66214418d40cba2520e6410a80cb17021b6c27384832a2e1bbc4e293ab048a0d4c93380ab00d21e8439e40cb81962e12222cdb1112900868948020848b139c36b85f50e01008606484450a3e179441b8021063614c41ad886b1142227c5a4839f11121fc412291c50f4613743f58b78913f14c4382889e91430e0c4354889956a0e7a435cb4316cd20de0109129063620dc428d1e510d520de536942916cd11161aa851f0192179441b912900422144222486b926e29aa428c02106f65a1c8f28a6c906f032428f85e5004244a418d4021873200843f9c66316411fae04e92a0804325f4377854d09ce120c36d83530e02271493383550bea084c39e8017001e00840548195262225ea3d0c2212c52241a39ed1d7258d179606482d30bca44a431446e7872e43fa325d1e5170118a65a18b5c899b0c1c8e944b7950e30ca222ca6b126e2e4a18dc31b17190b4e1aa80c90bca0b4c0df853110a10b4eb958a6281972e1c1aa96ef14c9032602a839905a603243d093190a764a7c21886d32516197402680cb24424ba44a590cd227a15fc78a886b06de24ec43e93370b1e038413e82c3056d032e945865d009a054c1cc929f0c521b4c98c84ed0fd60d7497487010dce1fcc32580cb0da613b4945865d009a4c642a7853b253e1cf497487010dda1bc4266964902f21c5417184b7211a1c9c29184b322ee22d411993370212111413e82cd2121192e64782ef0c9630923f9c8a114551fae9458153253e18a439e87f3106e1fac065486ba516197402686d30e7a4c6427692e90e021bc475183531276521a3f5d28b26321c5427682e30fd612dc00e822506da2fd241bd28b0cba01341cc929f0c521b4c39e931909da4ba43808ea306a624ec3878f15130647a23f9d28b02a61cf498c84ed14561fcc3f5928b02a6032a3f9c7bb11111fae945865d009a1b4c97487010de21bb41a99063106d1efe1c1892e8f43032428f87a10c52478c64847a18192147cb1096e28c530e5452d86db2ca2263a1cec7f32bd503268f180c881970e0c3df83a0819301541cc80c908620e7406587a102ea18a23d0c39908620e7406587a12bcd192e1bd839b0c961fa427d8f668f434a2c0a9837b2c4e38522c7c65d076e4a2c369853d240612e45f440cb81960e641ce87a081970e641ce8c8a81930324065858f06aa18a65a18c248b1f032431440cb9916032616980cb01910686abe86b50e01032e0d083550a620e644a0891f072a163c1bd8b4316a6309c22880ca8b1f0e641bd8b431412280c22780ca83430e6410b85310dde25041ca892903420dec5a984771dee114463d41a18dde24a41ca89410732085c1bd84771dee5cac4d489ae82cf474c1d240c99282068416980550b1e0d541cc891f072a032464e8c9306f6114c065c37108ee40aa064c1970e0e03241aa8e15185d03261bd8707038214dc17788a716ae38541d080c901961fa43f587df225a455c84b836316aa059c38c458f85a60e6410b81a10dde0e54494858f193a324c1bd845308ee3bda0d0c2d3146e06844a08a34878f0f1c2524869ac4221fa40cd419151d1fb694581530e6f0e0c29887090e6e46c23dfc7e9150a1faa169d1e305a51eee1c19627096b45841cf84b5095649ca30cc1fb15010b4e16986190406458a3ccc4832c26435a30cc2d3246201544638c990dd6068464d42d380aa18641698c8b0f324a2c0a987a103f614c4540877d037a0de4b5581d08f434a2c0a98be315651e663cc83550f411e661cc8b5f156d0b4e30c879905a607ecafa47a1992e2d0c61647998c320d54314cc8b2e562aca313c2591f1d186697d8618873b1c2c377854f0906139c29e86d3251619747b7872b0e020edc903832f0806063c1ce46199282189c1cc83710dde03f443883951252424418386190f323b2454746278dde24a44388985021a186431486268f3304344c2862995622abc55481c106f61c1c22791c90ab21f7c4178bb706c5189e4c28abb15720dec3d082eb06a629d230cd72b0bcb32242c7c1a1190d15ce21f80708a3f015421844b38e1e4a2c36984e70906517cb24814713ee47a49d98700873b592409186ef23861d0c27384830a9e1c04a2f91d306ba071c30c42d385a65cac5a18a9285a73284b738c32853f088c11282d28343015431441999ba6158a07ac07101e9015e0a9911e80ab01540cc81a1053e12cc02b851f1cba147c99085732632118c96c86e9211e062460b8a01073a306a2b9c51f211e1e94443916d1845147e85f8b5c80af12cc14f819900ae15cc384838507320e5c847818911ae438c3cf864904fe47c428f83488ae70dec8bd90bf16c1))) (q (ReplayFast.packedGroup 6 0x237485e91eb13fa4c3c9028bf72bc22f9a3e8c09b27121f4404d84b310ea30cc4888c3706d625361c38934922324444a4d3d5086124460eb94032d3921d604d891109651f4604d84b30fa20084543887502a6056c0ae8c1325163032474c15b10e91f46259809b0042244460a44b38fa212cc47440c18506030416c4935a87640ba25bc4b718611f46259809b00421f446078c5702c624d23e8c7d12516054c010893598c621d60df887526521e4493a47d1804231845438c628967026c25987150e761f44a4d836b151a247e45188cf919e4a2a43ac38d2661163e241858e8fa31f4443a407fa2824c640eb802124e2083c54f807f08ca193c54c487580422a8c0108c15037e5c1c8aa8c5c8967026c259891f06b22a1c43a4921950e2a4248fc09b0966245e1ac8ab2911f304c5438c14896700844528a87189505ce35d97091465026e0b9809b122e24844478b6117ae0dac2a7894f032e24bc29e865d0da63c54259872a911f05cc04d89171242247c44749218e2a1cec1b58921125e138cb878b6722c60dac49a492f832e24ba49ac389075640ba490c7150e76247e1b5819702b6228c74688cf8cba1b4c8e1804d1e2a55648d644ad895a278403e8a0e895b01e403b8ba286371b4c0be409b82e6245c48f8c1f02e6245c48f831b0136328218dc173122e247c467831b124212b4382849308620e3c1009435032e24d40bc8045007e4bf249ac20109ce507c28a8445076e5542490c15b12420d5c77a810d032e3a345c191c3035a406c6b48077143d24860cb83ad06ae0e9ca08943523860ce40bc8ee9007e57b450f431b863628e438384930862139c1008995071e507c28a8444863714dc0cb81c106ae0c6a48fc91f12422d72497c43102fa5622490c91f0fba2e0248fc197040a458c8c2843089ff112c27f491d828e517a48bc021117a302a486c021181522f6a0c88a5804231320b9c173117a20641ac8173114a22f6486949b253e22f2486c4ed116a5c3c4604907871e08141d7488f980a0704447417382e62294474c3591031233ea0c8b8c914b0084607941918c505ce0b98359118208141c7943522c60c1c4529419151922960be8a931bae229243ad419152105ce45a88bd02e61f46010941918150c7635d885882e7008460a8c6905fe05cc62e897710ea1f4418e417380423054383896b12d207fc0c7853902e62f541bc88ce917b008445e48d7a8322dda468d14b2159206640c8abc919f45f43ef969c918329b4a0c8a5e917b2ddca0c8b5a916b008454594191545229eadd8d6891473cd421848a184a63d5a44fc191038e572244acfd506263cfa447c8f517ad222689e82bc90db1f04140486b8a6a10c2434cd1b1d1e04746ca432d865a08ea39bc3870e6d194e1c6909e88431714329403980721082360c0390d81214e2f694528c5b165c31644c7898e340a153c3b9054d2146016888e906f1bb442947ed824a24d2248c53509211fae017899a8f7716744cc47a180924ba23a1c65b0caa198403885928e7b4da432a865b2d3601c489a45cb8aee172a196c32d169d1cde3838ec28d3717b434d471384a23e5a360c5a50d811bcea0087288daf0894b75464b8b822302314cbed1fda04545f8458fa0fa58022c6c1111a2d029696a80a48a471bcc963451f872a062a0a4c37b029112e643492ae888b03f414f9420865f0cbc1989104870b42644364381a5d60d0e0c781fb180e4212153c57d0b1a0a9a0d1d1d70e95062e389922a81931bbc12286db0d8e12e202bc241057501561c1818a80430154064802100ae068c21896f30da61ad41a18381228a0d6c2228385037e2efc1749170888b5bcc35a91450da60d549908ec514150e061a187332de61b4c3258b7e868711141ad835526421fcc1c0908f217a1fa41a144b98dde048caec444586aa1fcc5c0433d86aa1fca0d1c3991d7e10c202bc0210a3e032402b912903465c1c5bf41a38c965bcc3778539196e048c3a184032162068c19e891d23390cf629c8cb714b60de4b10918080af44a402b414985de4e6202bc0210a3e14e4241854901920e6419e914126321b4c945865d0d7e015c107905f009a100c1ae8465029244f41e6933b0aee42bc1cb837b073629a45b1909d17210e6e7bf907320b10cf619e851f00425cbc29c80c907321afcb40839b088a1bbc091878b0e8646744a544458c962e4a1cdd1e514d627945b2433d8a3e008406480578db644140bb8f830a7213b41cc9163216a1afc1078135026e4ba419e913d06a60cbc15e844480430324010839b0a3e163c29880572516054c314817508061b5c25c88a3124112e60ba865d0da60d6c3da83b709ce499c29e920325160e6425c81af24821434291852720f60e5c1bd87028daf100c945815311462d9a314c39904260e6495f972c8b1f4a2c0a9858f02ea100c31483810dae322a381cefb1d560c5477146298b1e05d4201928b09ce0e645b08b8d070606bc0d896bb072e4fb22c7c65d076e139c36992670a7a480c9458399042618a439b84032c9251841c084b906ba490476387030b7a0e5c77d8eab1dc60c542c78c7718651cde1cc821325164afc1c38397065e3baa314c65d076e1b4c29e92032516245c5338be109720cbc8ac8b61213a2e321cdc0c9004201541cd84310c521cf439b405780ae4a2a39bc4032516) (q (ReplayFast.packedGroup 6 0x46c01a8f572966097c10c95310f5a0014a8549ed859241124f5c12d014d273e01a89cf0ede1dac3fd90c913d640fc2cd83e9077d27ae3498f41208a3efc059950293333d5c10c87bb133127964d8847a93bf02cc01a811f139e03443b5903f219224e44ecd50320891dce6ff80351fca05fc2a88f5729661dcc3d6877121fa38fc4e7933f2075273e08f80d88ee708643dd825104a640fc7c785ab241d1d7682185a11fca0a6c01a817f0aa211cc4e28e3f21fa1dcc3ae96d90cca41124e2c04100b651f413c80a6936304dc77a49398b9209e449c49afa07600a408d817f0aa20a6c2d080d90ede1dac3b987fb0eea1d749e196d9207e411434b8471084a10e471f8051016203c24d4c0051c0d2696132811b29ba3efc01483ed0b36540455388451f1e1d9cb5289a3858238fa068c3e90b3603424d0c28910a1266e513845514392666129903f132f54747c74995a97a40da4c9c5b52699261e1f783eb207e1ecc81b49859c7e049c77a498385d62b7a4bec1311de925de3438b2492d7190430b86ca92bb04d477a4951936e290c03c8adc929f1be4034494d859238fa497c0b1021e033a468c8d1207d24868669036923f38fc4138f8e922f086c6b4460ba08a3e3c3058dd491d30f9423948d19e123e3a43bc131296521d6a8d8d688fcb046408a903b1ad2028423d417f82fe21d459188771dea08140ff8fe511a21f940f6902f128220d23f2ce3f0fca26f444183950cc61a32468cfe51dea081491084690a2640ec951835f139a478c4de47e5822a04443f248c986ae2b8a453c1b3042d21d60bf8b2310ea21de1018ef490eb3f9477a820510ee21d458582ef1107478c4e64877872a40bc1bd8ef5040a2c2a43acb1306f640bc1ca91e3167520d61bd8389162d206eb5f903e903313ac67c47e59ad25c4c6ff4735831e261a373d1e3166d1afea648c788a030a0c280417f82fe1cd437387e502fe1cd458886bf0fe60d548d38a528fcb05fc39a8ad10dcf1b9c27692bd0fc71fcc3e8c51306aa4a723cdc9a5152a01ec53846e78dce1f8c3e8477b830e468c1cf46bf8dce1f8c5b8435f823e0464090835e86fb096c1298259207e229c7ab417f86fa05fc3bd90b70d7e1b9c29d870b2d1a1cb42d9914126324da4362820f026a1e6c95d46bf8a761afc56487e32d1a35143698af702fa1d0474647e3872e516a3e8cb77072e518a3cdd5b507491dee0bf879b129a290456b834f0ea31f74563417f8fa205fc3bd875082ff0df466e870b0fc65a3429d910106aa1ddc36996a711be08840bf96c08fc71f441be925506f22b448938b108fa31f443cd837d29364e2459b47d186fa526c568479baaba0df61be87358e6a2c8c1058ef486fb0df4566475195922b5c1bf875086fb1cd45918b270f365b3429c852b161610c40e2837d06aa1f9457d479b964a2c2c4e08795838a350a3bdcb0b06fa1d461cb902e8e6b2b343a88c1d0e691d465668b0b234e29321afce3f06be37fa39acb2927122b32315cb25164e18ac57744b78d0a165c87244b39c9a391c14c8e5286ef008429b8c4a853b396c72c828b1cdd026e95783891a4101fe04d828900fe065c19c831d053a0c7419c807f251624ba14ed1d5051237fc14e95bd29650a7614490430e520a7425942979d9e368c14b8ea886033bc41808ea8863b12dc39a807f067224bc04d875111ba0c741008377075d1d46144947b019a280239ac4b7067201fc0cb809b0042303c39a84ab02fa562460644ab851202942554735851200844ae89fe896f0ce403f819701360a240ad8e8d096e21f414495bd009655e421544b7a3aa52ca255c4e30a7242d48b1846f026a05ca24ac35713e50dde010838f181d0ce604d82890672125435e836e867301fc0cb833902fa0ddc0ad88348673026c03f837702b6065c24184950a7a139c94586d328be0d5c0a38b83074e0eb43f183391976052cae596ac892b026c14483748867096478f43399cae232419c81791d6a011414b8da886ef026c144836e868b0a2435e8374863b12dc5b04173851221d203fc07f06b205ca03fc07f103105ce03f87d100425064607407f8fa2026c03f817329362a34a4d879482e705cc1ac892105120d1446e88f7086205f4321831d02c63a6a1a2c289068905ce0b9949b09da4504b8783ad123e297a0b9c35905120ddc32181731e1e0c7618e8aae86ef0a2447b834581ca1d441ba8dfe863b18ac5584173840a298a03fc7d101360c740df8173068a21ac03f9703114a1e6a1a2d70700fd05ce01081d7037e0a241bb88e902e624446258537110505ce01093211d7e2a2c550817315350c763e8809b004222d418e914103fe2daa18ec345051200841bb88d116b62dd45b785370e0a4f8435d831d02c612ac26c886f10ee2da48b9881b0e6a125432483bd122e2dcc3278b6d0ef610cc852809920ee4c6c3218db0922f4c8447448d1922e4c84a4880211896302c2188c4918861c14468831c922f0a241bb88e8922331243158c4a91d30a2407288a51bfd0d16b83828906ee0d148b18021051208244ae89d0868b14e41a248a58042033450848759b624fd4b0990c68fa3245c4524795923e15961d6914089674fcc7ab409b813612cc3e8856511d206fc5eb91e70e7515960108bdd030a06fc0eb8c0517b61cec0ad8565107610c43c887950a72) (ReplayFast.packedGroup 6 0x52cc6ff8d691fca3d5c12f802d0b561e04a6d82190452169c81b8311208e55fc89e92070d8e003447d421d821a35a44c981291c7e087451b903e843b01444c990371fca3d5c12f8699145611c414482a9084a08647df87a7016a54b20b2cd691fca059410e8dfe82cb3f946b4800702fe0394144844907ca05947ab8fe50aa225ac81f89c510a111267f28d69000e05fc224903b06be261c4df44499ad215444b58845207d001e0038dff208605fc7f2829b0f0640ec4bb86a10d4a18b4a5e90370b42280c2248665163d18b60038dff20863f9414d878320762bbc15e89770d4a16c4350862d021a35a409d8029059e03647c7876f04b21fec56f87eb0462180c1e690368f0718b43c189b11ad11ece34b89388f07111c316810d000e37fc8218fe505361e0c3d983e513e640dc1ff903f04ca1ffe3ae8a1d1c7d1ece0038dff208626bc49047839bfe00a48218fe505363d5c12f89d50f031eb43b8892f1c7e1d760978ef48c5b3f940b287811ad23f940038dff208605fc2a88783057a536481b862d0eba11ea3c1c0071bfe410c7f2829b15dd1e060038dff0c173f9410ec11b1381001e003897d000e00f47f2904302fe154407280e101760ad4305842102cb40ec1af89c0800f3f948218d690f6608ac0238fbf0ffe257481d8687000e40fc132843b1309001e8218fe502fe35a43d9822b1f7e10ac02387ff12ba40ec343810d043a16c43c1825104b25aa47c78311066a0c84ae0872920363a340a1802b144238fc0288991016a1f048648781000e1f1c0b289012dde0bda510c2cf14411e0e8218fe51ad21ecc1158fbf0856011c3ff895d20761a1c086843b1c7e28841678f8f00a61e0c17a83e50f961f1c3b290c90106000ca8c4a21a0863f9481d86870d422c923ffc0e1016e38fc08a89c08f6735a47f290431eae00b412f82990fce1eb43ff8767144225747f287b307ca298e72a8984944335a48218fe51eae0a6412f87e70f5e20843d687670ffe00b40bf855101ca0ad405d80e1009240dc3f5903b14424114531903f0d0a5afc74b8e550bd529961678e3e94c71a5c734847b1c7e0f9472a4a219ad20a6412f87e70f521f243d390db0cf62882000c59d0b863a5c41f884121b61ea412480011b691ff6a8180031b69103e1548fbf051200f466d8cdd297a40dc3fe90450d26266c1fd840f14c6094437c8a6694c7266c4cbc3e5297a298a3feca6507ca1ff4129899694cf5c6c2694a65807a29941288253014e017c7c74a65a7361e9c86d90c92dae442c7c78e3f04e653b2527cf571fca00f42a88133147e40fc1308a6522263efc3658a4f208a1a5495d847b0c863c541f28a6294cb15440998a3f207e098414482a91f7e293c822869508f60f942008a638ffa40da527ca3f207e16741308a4f07ca1004a80903710821ea49cd4a4f947e40fc33f826108e6453c2129037212657dc9cd4a3f8d32544a51ec6110d4528e66b490372d7e28e251dc695257528e6017859b1caa50b4a804a379eae16746b480511fca097c01690372d7e3954a9887610ed21b2c86d88211e12540451acf8f05864112515cf571fca16ac34c87a10c824aec81b8617208a16a47df86cb2a3e4fda4e2c59d04be00b43d687af0ece208472a95011c7e281c82248459eae16746b48fe504be00b423d8695208a264c81b96bf2a0220fc420884521b61ea43b382191caa1b2c5158e3e92d73d5c7f285ab0d322714144896a938b1e8481b85510d3211ec1f2825f0ff91086128803d19b6337409995e51f7e108481f825b1f1e017c3fcd71b014e102cae544218c1a04cc2068a3508f611cca76805f0cea1a5c2128e3f1f1e41144c892ad0841182e8218fe50aa2038c81d8687007a57947df842b0c1a182c1f287f9207e1a942cb8a2f177a09ac7c747f9a07609e45de86a113c611443328bb88c171544071903b13361a9413c8bb308ae278a071cfe5007a410c09994d9206e1684af28fbf0856182c1f2840d01c640fc71f86850ff23e3c02f8ed71de9182e099904308f611cc21289c51c7e57c433a8279146a1a5c02f860a946b00f40999528933731c44cd4783a19a261c81b802f299e1faa071d043207e165c7f28685008e02dc09480e305423efc3068a2f1f1e0b3c822869d2a02170423b883f084a1e0a517c5c30bc220843dc4a2da9ee58d42104a2ba9ee0b047c74a21a9ee3e3c4d1811505e91ece7f290432076261c3f58e55206e38fc3d98ef5207e1a940938a2085030bd43e587c710864324140856d0ade17824d4c0290ee21d9c4d480ce943b00a44978bcd1ca9282e3b380cf109b001404140d79f7e166c05980d681a33f946ff903b023e21341448a892a6a3c3481f86a301a20b240588e3e909b047c01a8a0301b215b42cd876b207e43247a094cd1f7d18b61f285a1118a0a6c4f987ff1406035c088884d207602cc71f862d1f7d27f605889fc94131eec13087ad0f5e1dc441090fd2a0238fc822812d140f1a54a124a03806a047c9cf80d893fb044c06840d7806a035c1df462d881a0b2481f862d208924c613288430eca54040418e55208a014c2f5ca7f1c7d16961f28d69023627cc82185b7044200d41de841501b21dbc3b587fb21920efc2b685a5208e53347df86171e1a0a8c32285eb0c0624c436694b893e700d414d88c5218a03624f7cdff1fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50ca76804105792116144829b053237fc65c8f5690870104aca483380422e9239ac0530e69208e0108a548fff2eb40108ae48ff3229c77a47f58b6243723ecc45918dd1f163e2903307de358a3e2c3e907d6359a3d9c4f506b91e0e2e1859d0bbe510ca6d478189061f623b9c1350a2615823b7c2c7031506d608b8e2e834f06d40d384d28d670e443c4462d844247a48ca83210d6517462e8862c82d308840b4476b869e08ea1d8c54f07611da698281f88ba3048408d8df4889311246b281191a21042e020954281b3174457340d581aa000c06c40638216018c87047358052020a361c1ff0e6918b667f811f1ae9182e08a811b1b09018e031810a8bd7434ca7b45e18b9e1bfc4a745a780be00f409987f888eb0f9423a45a587ca0f32224c121022a38ea207c3e50ff61d944628e07206e0ffc81d435faa3a35a2140c12b1de908761648fbe82ff0444a6941698b7637220a1c05b13d5035e20687b281a318345a687b8819f1a1c08c87f505ea213ca684031859a1c5a003c0cf000e3f9410e85b70082035c81d835f089200c411f809f138100c610e817f01ae033c003844907ca034481b95c7091637fc7f2840f207e40ec344835f008216dc14482a31f7e02cc14082512cde0c44ae083211d1a406c01881430b4e21940b4444981ae40ec20785a482ff035c207821d019e001c157897f0c16027c07240d7819e087402080070b6e17840bf83e5019e0874a6c9037000e11246ff840f207e0a2415180d682ff001c10e85b702fe033c02085e184ea08fa0bfc0cf02fe15444f28007019e08742248dff05463efc059828929b240dc01a840f207e05fc2a886750d2a4114a8187c30f8a1dc441185a721260434212847288930abc361440f843a3f9406780071e8254d4a5e8fbf05120abc81b8dff081e40ec06883e5139e277a207c007043a033ca9a82af1bfe52f481b803502fe154451f840d021a112210ecfe5019e001c7ab821d2076103c6ff94b30066178481b94bd229e40fc1f286890f760984a2287ad0f5e41143b8882121fa3a5c2f545e19eae00cc1af80cf01b21dbc3d58998881f3f9410e903b06be3d5c0678007290238fc207903f0b3a1a24130860b07ca1784072809f15bd178614482a91f7e02d417a87cb0f8e210c8648ee70bc1182e81d85a5a07e033c003914f206e0fa458c440f819e087481d8f571fca001c0bf897d081e039210ecf571fca033c003817f0aa2293c6ff94b3006608741f2840d207e1674504421d9eae05fc0678007149e37fc01994b31fca15448a7903713321dcc3d687a90cea1a643b887c9207e43f41308e3f025a3bd41798399114d0596016934110a1033e6b480071fca059410e8dff019e40ec3b485a5207e10541328689076e571c272841907b6182c3168aef0c2e2972305c76907ca046c14489a90f0116966b4821d1bfe033c0038fe50c1604ec3b585a514ba02fcadb45a5819e40ec7f280070ed6444482286811ad2059410e8dff0ed21694579964f206d1dae6b48165043a37fc067903b0ed23f9408d8029000e16dc11082890546169c2d28fbf0ed640dc05990c9076e571ca8190450d261724a63906121191da6866903707d62c62067cd691fca08746ff811b00520594003878307ca033c81f82650ed211b47868a890ffd1da66b48fe502ca08746ff802902361e0c067903f04ca0f9400385b7106626e451d8a5d208a185c3b48645206e571c96a83330f1d20ce08d8029000e05fc2a882890546169c50e8fbf0ed638fc05990c9140e2762067c3e5088e37fc00385b704423f94312817f0bb21a641ff8f0d206e3efc54480b3019e1dbc3b587710ff643243e694cd2a0618242b69045078217249dd883324d61a2c4e488ff08c219cc28f82f7112e2b4a3c1cd691fca08746ff811b0052001c0b285b7219a40dc224903f2d7e166c498876f0b4e28ec82287698cfe26922d3c2890546033c0598fbe889337fc003817f0aa21a6478684711f7e2a2405980cf0ed64324a81904521e610e4128826d123d08760b28fe51ad2001c11582af008e4aac4bf8fbf294a4c6c71f821d089240ec2d384150c42571c1ed862d0c22184c351921b2b4518b62db82211f8e19122d3d11104da41147c786810c1e10a4516444982ca001c157822992ba039210ec165000e0abc0728d6912ba08a481d41659fca35a47ab825f02ca043410e83e5089240ec3168dff296626a43d687bb29b6169c81f462d9ad2059410e844907ca3d5c7f28769207e1054024862d05124b84365462d84be00b431688508ed33f947ab825f000e16ac3b482890d9652d47318aeb294a02ec30b80250c8201249fd8ade8ed30f947ab825f005a18b4a6f85a78b4e1bec823462d8f5a1d9c531444987ca04347f28f5704be00b400384491bfe52cc4f7903707fe40fc2ce87bb12621eb43b78a0a88933f947ab825f005a04a471f8e550ec21d8c3b490db0f522084224903f0b3a21447849501146a1b2a224cfe51eae097c3d08a2b206e0a2410c421d82ca04346b48fe51eae097c10e903b089237fca59862d207e0fbc3dd89a90f5918b67f28f570c5a2c623c0c7cd05e918b612f817f08aa2b7c3008b248893087481d8d690453261c58c421d82ca35a47f28f57005a001c0bf8551043a37fca598229207e1e043dd422982fe15440038165043a) (ReplayFast.packedGroup 6 0x16ac30384f10446184473394f9010d174689a8c8480d701ac31040318ba6088c3388030881b16dc955840d0b25168e33882d10e2d16863388071044a1dba2cfd4cb190d165e109813c8ae71bbc6e044498c2208842db8716829b05341834421acc64aaa206c6cd0de5101e81c8d6507da40c21e0cc6b0d7d0eee02082408773139c363870086bf0644b6342f387720eec2b94293801a0c1a0d5c2a30b56180466b410b9b2637cc2478dfc81af17446a58ddb023a3f6a040c6c50de5017e31d86e48003020400082690002017c161800100be268c821800100be02047f290450cf6001c010810b05120a846ff811105ee1f2440180d7206e013cb4b90470b3e5b62085cfe5000e008416090c31c7e40dc06b8dff017632bc2bc828681af168433d829b02225b6442782f6810f47a40344039800e008416082bf205e0e1c1c4803916e502067ab904300be000404080071fca0a642d182c3208a19ec010810a81033d5c2038fe480bf001c82180011f7e017c33a80871fca1a1c342867b207640fc82280d704da1fd41678d6907ca0ffc71f8051206e02d44c881150b4200bc3e087c30ff61d943bc88c5078202040e780ee810f017c7df904300023d5c1498fe5056a1a1481f8271172a097c1af405f8002017c134805f04a2410c7df8007004200047ab82930b463f9409280872089049617987cb0f8e1eac86487fc810f09bc1288d69010e2992071c7cb0f564fda02fcfbf000e00848218001081a3f9421584210572017c1678e3f13220494864903f0f8e0bcc17b8265021a35a40718ef480bf00048218fbf081a3f9421584210572001c0109045024a40fc2cb805f02170bcc3e488032db1017e7f28cdd19b600041328d690216017c0d58a12821700044be810a824b00048218fbf024a10347f2842b08420d3c4484421a1862e5481b8421197232bc81f857704ca21d2210c74f1bfd103e023876a881b410c7df80011eae0a4c7f282b5172a101e12f8261080d0496000840d04a20494136826b085635a40438e3f059e410c81f85971fca09440038021208a170477c82f2881b3efc0038021208600040928fe508562f7415c840d059e38fc4c890c90f8e0bcc17b8115023235a4210903a881b001c01080011892337466d85e10d39101e1af903e824b001c0108fbf20863d5c14982b517b9038e0d993c681a311240718d4a80530a24143400180520d5c0004029800e00847c7904300020944014903f1fca1a140688dff05362f7415e82b904ea05fc71f8007004235a42f589ec81a300a481f90431fca1a1400380211f1e00041288407024a034415096610fda043426a8e3e81a3410c7f286850b2e170c7df842b01a104962038029207e410c7f28685000e00847c7800104a23d5c14c88a71c7e04943fc4407805240fc8218fe50d0a165c7c7800104a25a646b44029800e0084821800104a23f94203867b208a10346ff829b17ba0af415c8279059235a471f860b00520bc43e4876d2d2510368218fe5080e1a1c81d867b208a0004302860104a2103413c8d690456021c71f812927c5021e7f280070042410c7df842b0c1a021a203c407000110363d090371fca001c0109043000209447ab829904322f743d482b50f920b2471f82f11dea04343f28216880f410c7f28251080e09dc7ab4407800e008414c85a305e61f2c3d594df043226546b4437d8262508a140d0e729ed06d641390e881c706d47ed40cf87ca11ea01cc68d18cd00ae4e48021142d00068218f8f1fca033c015903f0d0a096c01c800100820df45ca80e31bfe0ae4140817f1c7e0b240a1904507ca192a140cfe504b637fc82186852076047ca6989e9050238fa071cfe5207e096c5ca90430d0a00e4000859701c60a8481d8fbf123e18341f28a2e86fb3e3c015903f00723f94821800108560a6c1158dfe80033f9412d90430d0a001c0108f5705322e5415e800105e60f943e594ed0eaa3c2471f40399fca35a412d8053096e410a015cf8f019e3f948218007007200ac6b4837d2b76101c343867b2076035c822440780420d3c5d6437d805635a48218fe5108a00e45ca8f57057a0df481d840d026607721bec845132e247a015c0cf000e3f9401c9043108a0084203802b20760df482287f507ca0ffc81b840f1bfe046c39a88011189103e015903b0042211401c837d208a2e541508fbf0c1a021c71f8439025211da043c11529c900ae0298039108a00843438121178e17ac17d90450f961fd43b2840f07ca020c043802b27521f82203d0431fca21140038039172a00847ab82b50fce1e9c3d490db0f9253dc82282c92a0a38fa1bec67b0bd500e6129825906fa3d5c6b483110b622604ae08321208e3a3480d86a712020f942038039206d033e7f290430cea033c81f86a50d3a170c2cb825b2df2177c71f883f21b6432448b88fb0592038c7df8ef31bfd033e7f29043000e00842ff884512022e543f58d6910ca1a5c81d89210572033c4a64921a0763f94821891fa9da033c71f47eb8bfe240442286750bd6411434b903b02420bec3e587ab0ff61f9c3f589211ead240666e8cdb04a609641be8f571ad20d5402086ff0df202a447fc05d220d23ee7f2825b2086001c0108f5705322e5415a82c91c7e229e8698f0890cb410c7f28845172a19d400380210d424114206959f1c7e)) (q (ReplayFast.packedGroup 6 0x1f2c3b2802e810300e41288fe51ad200047c78053010240fc13e85c31e1a001c01082490512297405b812927a502066b48f8f00a6000420d803904a23f9404380070042020482285c504920a2486382770d95020630885c908720b2433982d10b46112444c81292de100e601c903f1fca35a471f811500a2094404380070042000404090450cfe28e42e08c5f05f216d43e587c70f561dd4405868d1f7e183c05a8651256603ba040c0811ad238fc16185d3000218447f2811500a2094407185b7084210940188672810300e481f8fe51ad238fc08a805104a2001c01080011f1e106c26a85c30cfe09240429044807338fc1288fe5010e35a40409045024a09b407181ab20761a0401c41ab8002038c30b85ab03560aa432041ab9fca04540288007004237fca5990ed0f861f2c21287650c9611c2092cfe51c7e411400085ab1ad20454028800700423e3ca7e82810b8a1edc81d82490ece1de4144864b218e3efc05a876e810335a471f825101023e3c13682c301c73d5c7f28115000e00847df86cb29ca0bc42b680e28103172400086110b563f946b48e3f022a0144128812505e606d411281ab0b26020431f41b58b9200043088fe5000e00847df81b5040e0a24365863f04421032103c2490ade5392092cfe5000218446b4811500a209443668125222206ae003802100020a2415482a304920bc46ff8f570ad6596c3e5412584a2174421040f199ba336c2f04087845235a4003802100023f940438675040e049412f82651eae40fc4bf86930d3237fc822903b01ae03c471f82c11f7e29743079515299903c64bf867500420144058842901e21dd43e382f703562972092c207010e19d47f282291ad2001c010800105f638fc16790450b9e043408d81211bfe40ec4bf80e50d323d5c14482a9207e16740928fbe8b9f182c167893d0d4604bc4f142fb840e021c33a8fe51ad2001c0108001022a17ac82282fb05f21f2c3e387ab0eca1dd4379903f14721dac7ab802d10a239542e786668ed70a8c86146f380a200042d58699207610a437980f107ca0fac0589037269a37fa2f5c11500a219d4003802100021a54349903b207e0fbc37987670f9a0be2103c0870cea3f946b480070042000412882070bd641143b5810d023604846ff903b1312039434c903705120aa4157903f0b363efc0928f568ed708a410380870cea35a43d087e5207d17ae10382cf0451081e12880870cea3f941148d69000e00840008e3f022a09c481f8207208a28e417c87cb0f561d941348f57005a1eec72a8dff0b9f0f944c942079c7e3f9408a82710bd5021e7f282291ad2001c043903f04ca0d5c2e780eb059e182c822867f178e081c4f4811b024237fc81d847b13125af49ab42078402081c5a38a77030a137c98445cf86ae3f946b48087207e099411480070042000471f81150b9e411433f8a3905f216d43e587ab05f61a363e2800085f73f940008fbf05f653744bf8dfe8b9f3f9408a805104ca001c01085d305860b347df80b50b9e3f940038021000225fc2248dff0d1a10943b547e59fca0994003802105821f2617c87cb04d21eac7ab86cb10a11f1630b8f0d0c8226847ab47c381621dae48990ec88433f94003802100023efc05a80f10eea1f1c1788a5d08421b2a2f5cfe5207e09940038021058609a42e7c6cb1eae212442840878452337466d808704a21782043c2290b9e35a404385eb0ed658543d0c27104511dae7f2904520761a0400085ab0b9e38fc2148271178632ac30345eb8b9e17ac71f82712c2917ae0439045000216ac2e78fe5000e008408a82710c0e192c3b387cd05e20a24346897f0c82185c17dcfe5000e00847df86cb29e9021e0008271010d08a617d86751f1e35a400380211fca09643d0876b208a1a8ca7b85eb21b60a243e382f9023608a46ff476b9f1e35a417d8fe50f4240fc2e182590cea014c003802100021a5481d812109aa38fc3b582488f430964003802100021a4c34c90450d7e40ea3b7c0f10ba3109423842fb86ae3e3c6b4800700423f9412c85d105f641142e294f70d7e1edc81d87670f4240fc33f876f0bd51e867f2825900a6001c010876f04920434017476f851225bc346c00115123c34a5942fb9f1e0d5c2e88d691fca0964029800700420004346903f0b861dac3b7903b02421a241f782fb29d21bca3b7c25900a6001c0108249021a5092124d0eb04911dae16486cb07be2972346cfe504b2014c0038021000216ac34690f320760f9409086a71d661bce0008e07010637fc016897f1ead17466b48fe504b2001c01080011c7e0454379903f0b56174482294f70d7e1edc86d903b0ece1f1c32582f10c0e1cd614488728de73f946b4811504b2001c01080011e121edc86d87670f8e0bc4333897f0dcb44343654667851235a46ff94b32d4a430cb5f45d18002184471f8fe51ad216ac87985c90d9a199c209c2f309e218441ec843f2576531c2098c850ba21b4caa495b48d9b045412c80070042000432587670f9a0bc414491108d7f048414046a78002021614492ba805f11dc23d810907ca0ffc81b802f010a065c641468d8c2210e42e486678d6619ca140c6810501192e1f283ff1caa00bc81b41b5800e00847df8a5d0369182e16583ae880f1f1420344bf897e199a2efd08d01c9021ea9380190b9e) (q (ReplayFast.packedGroup 6 0x293407680f10dd6020403c840315f62b34431843081db01e4076808117f903b6040807902461524078853b25f64404076888d035503b603c8081024603c407687150e764bec0a485490a7644040d088e5035745043bb820e8343152429d812322024504107877711fa1e5446a41498a7618e4393873d003a003c110822501c20ada078c08106e103b6040828901da15941ba40ed851202041b740e3884a4da436a91110e4d0206071807911de23cc858842525e64504b0d85130bb203c42238b2706f24d9c592864902922c2c076940b08ca2c6458f83d526ce192437784ed03420bac040414980f2038cb6440ed93822c2c17795810741038e0718209149a080c566820d234e2c2a071c3ad01da038c03c88ef11e627045858acd03fe293421280f102922c92078d13906620c7c8e940e380f2038c1b3836913822c6457780f1164a190c315824881e349b4289922081c7038c076c1d709a9038e03c8425159a23bc4798b190bf2147a03cc55103562ca42b580f1039a01e41d49163086211f4979914116322b3459389c109b2119444d8b1e80f30ea4858852b22c610c48a081cd159a2c9c03c820715f501e603c80ed075242c4295914106ce038a076c3a922c610c4979844701e2073448c8b19159a2c7c26c80ed07aa1ba40c4838d03c2151c283931e81e301e42a8842101e201e447589c081e315ac078445d8aa210861a7807e81e31084078856d039a01e45268acd164a558c1058431070a4bcc40c8447163e03b4327935510ae21bc347912115de1aec1b38afa884303c403c8a4d29362c9a078c55101e20ce40e6807911d615b407883a9228220648b1886b0862057422e83e506ce10844f8445d9452323463e8b7f0c9e06fc518442188424fa44e9442182ba1c143cb93e916f90ea61d6807881e315b459283a9103203c458f43a980f215b459281cd11d6270456684ed075203c458f886707b21174b6a838b084103c60e680f1159915b603c83ad1801104e3838412839b15b40e68079040a42c428a81d9156515b603c820521621454a0f81cd00f20814276970f19222ca48b18431246630941b380e517e64ddc6d440e38e12038a0e6c1cd0ad715440d5c1ab0671104e0e0850a80ef01dc4a8807b1495073627680792e1e2c9c38281ab15f608148b184311a5a124c52641ab869e01e2071cb270c5622c495740798ad60084626856b0aa20ce407181ab0a765b3403c856b065e008454b856d086106ae2b580e300f24504107802114222dacb8381bf10d610c40d588cd181506ae010836d03562f7203cc0e30ad6154420983390dd64a7c010836d065e2f74452802114222a5c2188c3900f20732209c56b01c6104c29d95e125b21bac010836d065e2f74435802114223124621864f0e120e245ac86e92e4e1e42071c56b0aa2038c19c456fa37255fc35240e386aa038a2b6c02127d22daa071c56b00422a5c2b5802101c6312a2b5cb2923c62c2a2a2c1532516587a299c37f0e12058425a44f9a5e613561aa820e889316346834077832e01dc4a84439965a008462a442d98ca008459c442996ea008456a44258662263a210ce0320aa047c7f8441ba2ba2c1a0d0c3a10fd21fbc406926b085a1a4427c85d90341104e2a88338881b0dfca37429f837e061414f43858a6610c217dd2af18990be63848362839b061c26d815d237607320cdc4db02ba066a14fc4db252605748dd40c1853e030401242f792b2008447742f193a200844da42e796d200845654281941e00844df426d950e2dca124c2e7201908a67688da50236349210eca49162e1f7457b42078d7631d20dac7dd14ad06ae8998b58824b50d4614411d8a6a057488c40f1870a4d3a077c15d28ca485a071cc4d030e4abc440917323d65a7490b8430816b008417582ef136d02061a98ade80731514374933322d900c608c811f19e500be08e8d82800f00b413183ef2a662142000c0871ad23f94000810d022a04840408e3e800300bc7f280871ad2001c010800100623e3c1679045007240fc132867f175900e6000802f006224f47c74031810e001c010802f1ad23f9412c89e117562eb400080312076113c0808ba68063001c010875d13c100060178fe5010e35a40038021000238fc0288039016a40fc1328bad0cfe411430882c30ba6038c2db897f006237fc52e8673084a1f0a05ac02f01e200e66b48e3f00a200bc7f28087000e00840008f8f04b22eb401c903f1e1219fc2e187b7208a09243b382890cce25fc95d8f570b6a00b4b5f8082807335a47f28f8f04b2021c0038021005e38fc492892700a200042d581250c22172487981b5058e1b342098716805f3f940438d69007200bc0868121010340ec77a8215021211da017c03901020b04040802f20763f9405a903f0d1209446b4800700421f22040c001016a00bc81d8fe5207e1a240438007004235a41f78c3d082a16d41288f8f04fa1afc82286a717ba02041518fbe816b09c400085ab005e40ec01c82511fca021c6b4800700423e3c35f90450d4e2f7410e808180a6001c010800105e209243e587c70ad615bc3d590c927ee53847ab82af1bfd00be01c8fe5010e001c0108081059e4114017903f0cfe1d7450b402f80720204160808104da00e4167904504a23f940438d69000e00847df86cb2de253541788129000a) (ReplayFast.packedGroup 6 0x2bc16987e1106247ac03a855106ae46dc4af40af8ad60b4c26f80af00ea14c417c8a0c8ad750a4169c0750a0a251c169432f82c629e2169c075151902be2b59429015e1bbc494832f004222ec45c80af00ea167c16985c1153d0b4e27382d28b830cbc0108075015e167c2018aa10ad60bfc54c810d089e59cc416882f0fbe44b48ab8afc8b3f15ac19780af00422a6c26b80211536558497d8aa08b2304dc208456b865e155e03a890c865f01d428280ae85fb17fcaf740af85fa137c05780750fc220c48f592c10042242460a42fd815e01d445a40af815e081e2b5836b092902be05787e1106247ac26f807512124b0461b895301e64f7c21840af840201d41c780fd126602bc22382fd15862a4c469820685fb01d429894190dd20804499838f01fa02bc22388b701e60e2438489f50861081e67a80f30861056604d961080eb0d3c03a859125f6056494585310fc24b6c41741dfa19a22220accbe516bd01d62c880750fc220b48b9834f0042250417d40758b22081c1a785310aa2008403a8c65258231a437783951252227c62a844f17ca316c0ac8a1921360d4c5d7415986a603f44b38baf02b2077c61f407583821f844179157105a1f7c1038289069e026c298870727ae1c6406386250b3e1bbc03a82fd06ca09fc19082ba80eb008419784df0aae054c27387e1105e455c3c986b525d60d4c03a42078b82250410345c18b220d3c3f085a7905a167e8b9802105f5081e2cf82070b21168e38585e48b3f0d3c2cf80211895167e010834f17ba14c42c887e1105e455c48894048b230d3c2c6c021152d15b62fb8c8081e708041c7941701e6507a0d1c24d0586068a2b5c38f04020eba2b2c2570f05156e13785a68a8f09c42f0452b80f240fa1e0c3c10b3d141e08687d8868b026c1a2433981360ce2255c0790955140603c890689b3026cad844c7862e1b021dcc6ed077112fe04d924288ff132c263442581361aa219fc09b067d0dbe04d836e86e3026c1b842a78b220a9a1e3c70d106d0ed603c968c8753026c66e43a1a81e3bf21bac5e911250dce270875e86db0c4438e43698912222a179c079205d0b9612d96f885bb01e47f240f9821201c49b740af85e60f9c07c409b813601e40578b22813701e404d8369015e008462340af813602bc38592bd05c902be04d80af06a60db41aa802106e60dd416e8a45126e2bd21bac021148624dc574437380420e843f483b522e64a2c0a992af06e50b961aa82e5015e026c92a92fb06ea0de41d4839e85cb02bc010809b06da0da441a839f0fd20ed48b9928b02a64abc57a8b3b05ca0dca1dac7e90fe245cc8e2908318fd0ea601087e90fe242f48e29083159e46d452843a180420e841bf8af52baa2ba21bac09b06da0da4965928a86e7008452c84df119502be057809b06d22c2a057c355015d0c7e0ba8c588493135c29882f8815f026c05783690382081c53092b3154649541bc81db02a64a2c8c38a9a840f1f848548206815f0d540574207838214c40e8928d049102be04d836925f6081c96080ae8607137c17c4207838214c455187e1105e44b410381d1251a317208ec709063d02be04d8369152d026e057809b00f23222057c11d013602bc1a783a8823b0d5408e802101360dd208ec09b069e047455042f9a60e4aba08ed2c11629026e0578079084a026c1e3809b015e01e4212834f18c5026e1aa834f013610941da409b86e604740e0853706220e24957809b10fe0c0c896922d22ae300c17c88591c6602cc42f411d884a0d3c0e080790042047454e44458a5e3d12212c355084a02bc22280212dde2962222c0af084a0d3c62644258a5e3d141a783d5152d104ea498f8122a24032148c2911b5e36fa1b9c289069e0dca1eac4df27810f1e0108b36876f2dc40108ad0876b01e48f28b10875331a40108b3c86eb24dc52b431f888e21ea0f0c823153d02be0f080af004201e459141e186aa02bc010831f03c22b5442d8a5686cf0084b778a54863f0d5418f43318a5a2d4a18fc0af00420e644a086ef125207842168a570872113c26f96790ab5078601096ef149906ae26b950c815f0d541a780af00f2311a0acc4f109061b6c05681ab018103ce28a84c1088902be54b80af01e62c549ee842881e702bc39f8b6a815f2a5c1b986ef06a602bc07941558db6139c38040f389be0dcc4b38965175e2c545f181870a6207043f0815302ba20bc4188c5b225a47ac24186db09ce473c0e991b7033e031c50c807d063e30fc9758149015a00940798500815f0a2437783310db6139c49d831f25d62c2c03ac52f0a821f849eb882d105e20c40f0912d23d62d540ac8155094a0edc24184df12b22e944ab91b7030e067c03a807d187202b40a48025015e4682198cb0b065f1f84417912d049310c4103c1c1116507861da847f08250736126827c835705dc0a4c4e5078d03c60df8387230d038e24b8f0e8103198c1c88fa10cc649b41c893bf0316144c25f4037858200da03cc08100f22ff41a78081810201e407180f102921bacb8184030343008454b894916d5052604080f100f2038c0a481230042256c17b87768293450497d820e81e30dc4071c0f106da01e4385853b01c503c61aa808100422a5c625832f0862061c07740ed85120dca040c0ed01022ff403c40ed961603b4078853b2d9a)))) (q (q (ReplayFast.packedGroup 6 0x23241ab8205048a06b44db80d9030e2fac56e8393223a2ba43ee834f15b10e4e46c88db032e2bfc1f940d991b2236c0c38ae701b214bc9e88add07260f545744393872615b437a450186d609142f28be1019509161ab824489af1f7459b4245840a065c12281ad09ae0d3c233c36b08ce032c4518b9c89af081412281ad136e2b8c57284df20fe2fe44168ac522e644749578ae8840b0d3c1ab81ad048a081426b835914e9135e1b580cb07170d642334245835a0c0c1a7824506ae074c5ce8bc9038220ec38387910fbe287c1b0909d06f21e245e54303835a0d5c56f4245840a0d640e9835714e908161ac8357148506b61a7830306d614041ac84d708ce10c40be81ad22820eac10285450b0a091485f8187242e1e1c85e934f16b909161ac8585048a4e2452f424582c609141c58e848b0b16142e093d516cd17060e08535161e4f544ee4585958227ec4d945458a8a0e242f0858513765c045634585871205842e78e768a8b29642e08ad70a8a0e1c73b41ad86060dac1ac846709ae14040d680cb00fd119e24184e70a7a1b4c32e928b20c2161423344d786060dac12886390e521bec36886c50fa6471c34e408986d61c5421880890906139c29e86d30cba4a2c83084678e561ca4a2f9649009a423428c913d028e0b4a0d6c3030a020d64594836b0e2a094426b82110a9e18fc21880890906139c29e86d30cba4a2c830872928be1ed42338b83035a013484681912b96172c412463f8c7e136c32785c51375193e0b0859f103a1e1c3ea87d68c7f294c4ce8a550a5a2dea26bc50106b20c0c1b583af071e192c26b89bb16022b1c5ec8b0289af0ebc1bc825109ae10c4273853d0da61974a308bd289af122c0be84d70e1218fc0b08e4d0b9f4a542e7463f933a18fc52a464b966e296456b854523b5135e26b84db14a518fe529845b2729183e02b807e8a035574181c3030a021176359845c8b8b1714957460b8aa20c722fbc55100fd179600e800f01c256d2280c3030d6614042f245d194b229042e88a468bcb0d641a780790bca0eac2fb8b3d160a295c94a8ad48bef518c20dc41b15ad179603c9163075e10c41bc89c10bca5c042f5c75115ad179652c85e1948232cc52345d18dd21cda2e7c9b505da2b4a2e0c9cd05da2cea181c5c1069e2ff4181807e8b8b329c44045c186060d3c5fe83590b4f2c045da8b3686070d3c0e985c5074e0eb45fe83590b4e06d429783030a5e094417f85c119660e243ee8a410e26408445588ad2d0a04922e2cbfd03a60d642d385c5036b2cf40da8b048607291c1818b068b8b0d6429785c1071224d22e0ca5909be47b48db45a7939a26ec2cfc7dd133915ae10683ae899b0cccb2244338ad61334b6284328ad7133469c82531a8113366ab96c51e7d10760c4838d22de482a1f9cae914863324562434d889e116c4e141d38d6607460e981d125660e1c9428359158507460e9805717260744960834d14d5074e0e9835925660d3c39f915d1525074e02b834f03a60d6446041d380ae14c426f942903a50dd6a0c8b9086cb0a6c7ed432f857a0ae411b911485f70054898424988b62df2122d0bf14d9074e17c8b6681970d3c5fe80ca83a350645b240cb869e10c49ad84310196015c1978b6681970924218409380f622fa03ac4f50e7a1bbcb4d83750e01015e2b5802112b210740e8809300ae15ac03a818f121a22f4aaf80ca83a315ac20e85c10fe6015a049c56b004225642a78075031e15ac02b8093083a074c17d84e903a22c84377955f048a196c330874301920da426641d183a2169c41441d18042074460442fb804227fca0c87f31435074e20e80570ad61fcc2e241d1a83231020c0c44f1885052622d8a1080af024c0e0856b00ea063c298802105f61bbc1f992fb0b3e015c0a9818103a243e4896882f0ab22eec2288c5280af0fcc20e86ef038215ac03a818f0a62154401083710b3e173c21890f908ee302c6258c490e0e0bfc4088bbb08b62f74416882f202a1f7c89683092d4e0d940e9857b2b3a0d6c0a4827f018e015a2e7c56b083a00841978c0a8b3f15ac0108a1087e710740e0856b0a620084b2c8559105e44b497d92370a6200842b596590ab220bc8ab912d105a1f7c03a84f5038215441b881d10b3e0d6c1f98c1118ca0cbc8c785d108610fce0e08531004259642ac882f225a07441b891570aa20fcc2e785d18d6a1294605847b219a0c647a743f38a621564417912d03820744418880722ae00840d5843102c6304c6048b97231e176c03d83f28b9f1e4c625459f804227fc50b8a1905fe2bf217dc093038215ac2988021083a167c2e0928b02a60bec0e845c1838214c401081810862135c0b185c08b8b14c401081ab0b820cbc21845c185f230522cfc56b0aa20dc43fc80008b1b506450d42fb8f2245cc17d45058a9e48fc07c937903f21484056441d86aa01d21a1cd2f0579060629881d1030210c2049c07510e215ac03a8021012625a4a0c83551285024e03a818f03f6301c2b5802109ea0d6c1aa841d1816186428a81c7060e024c1a1850528320bfc5d88d5f1e92097c7ea441d804210722b5c35900e9155e33b8ffe8a0b56fc3da804b291d0b4e378920080eb01d426f965505a501d603a858c85a701d42ab40af9a523b7c08d8da880eb01d428282d30fc220c48f584df1212) (ReplayFast.packedGroup 6 0x3a2481a848f208119a67788ea905323b3a100c61d096500460088200865f0044197438180220e020d1c0110345049600881248183004406045df8022177a333c01124b118b6008862c876300441d8466180221da2328c01113b5147e008851e81930044064464f8022275a123c011048d017e008805e8c97004485c4641802247a231fc01126e1062e008818a8c730044981460b80224b122fbc01126b117ce00893048bdb004436b45eb80225c5a2f0c0111139175600894be8ba300449ed45cf8022574a2e5c0111fed171e0089454832700440c945c1802217ca2c9c0110cd1164600889f68b1300448ca4585802234d20b7c01102dd15f600892288ae300448eb456d8022212a261c011211912ce0088592804b0044012420d95f6015c5ae40d991ba083406c4497810248320bcc17902fa0134a23449596d6008456643f387ca181a1d3c03706e10c2e7078e05091e3662180cfcb1ce2123c7e1429d87e63b7a0e4c0810602074201bc1c9075a020401b81d1092e08ac04081d11dbe0a6c6d441f59a0e0a6c6ab41c9875a15b478740c3858204e201bc03700e302040e886bd227d00de04081d103ea030c03880370ada026c89f8e6306160c3435887270a7a072414e83191e5107d6061856d01023c840e840c380e200dc040910f0b0e398c18740378ada00dc04081d1075a3aba01bc037074e07d40388081075a15b40e88cad010244fc85d80bb221e020406180e51cc60d1c0738049096612540e544b381022bac07287230b020eb403c852906ae130c37d88c3049e0b6c0948101078232d20fac3ad0ada02040fa81d087173304661852880e315b40384037810215b489f83ad006e14f439385710c3d00de01b809b06b205f201bc56d010244fc1d681d1006e14f439381f59b1e187a01bc08103a244fc1d39255075a15c430f87270a2a10c41c5803703e90e2e2598163071515c60408d8f03a10e2e1c587028adb0204321940101360c2404081d10d7a0bfc1d68ee88aaf289c0668b248a5f14bc63d855708a2321a2abca270a5f14bc2278453144914be511845b18f113f603c91a889034bac07c441380220a449b143d78c72074217bceb51dd20c5478942bb94e65972148c29105ed0a9607082ba820f041c15242b5844a0884ada93f503a10a9e15a848103a10a4604081d1044a0884a5a829081bf0a9c01d80de854f02040e8858b044a08842bf86450901037e04081d1044a0884007801d01be4fd20e9c2a707ae074c58143d788262d8c1eb955d1869104e02b8b0287af4acc58142a79822008458142878022089490f41d9981e008458041bd81022a240e8401f91ea06f40ec401187ae020400f80110b1215f432094a5050e14ba038c08108260742008c5d50021008e93b81d080330fa46b7401191e600844ad80810022007c06f80190a5e01c404085890afa190200cc0190046020400f80112a8101c6040801f03a213f403885890cca0a9c2f6846304220a1c2cc452f81020744008857d05722be404d824289fb0d641eb447d810244fa1ebc95b004223ca15ccdbb057207421c7c2a925c10aee15d949703a10d861bd82ff073e1fa43f887df238a0d843d141c381ea04e20cec46d25dd057eb618eb480b301642e383d682af1c1426d847d0ca600e40ce91e7262e01642e3815702be070c3ac94fa83a30744297855715dd0746577802117ba0d3c577802117ba032c35981d12516015c27e8b4b06b2470c1c788cf074e4acc796452f8a5e2bbc0108bfd17b9155e03f852f95de00841a78bdc89fb2bbc0108bdd069e1acc2978aee89f7074c0ba80ca873b0e7441c436189fa13ec1b045459c7e07b4817452f8e761c54305442f8fd21fc440691c5085d1126224845c8a0f311c0108b228303113c0c0850180422c7a274c53d2ba1135e4b0802111f912a65a080211589124e832900f20e21a24834446788be3fec80186792009117e22f86830cfa402222fc5571ff9117678e86810d0e41b2224c67f0d12419a210c2611a61106e0728db087e712a476543e78b22105a1ead2d51ee10ebe26f84dd14950e4e27095ce872301fc580438f80ae0c44a1488c087170e241c38ad681eb040407a4205840a501a149c293133628921b5c9c100ae2892181c4e90f6a51d4aca857085a751d4a2682bc852731c42838c86848b38e4224811502363632103c4f105a508160c2879f23d6066a100c633211a47a49af41ad8bfe117a044d43b075d02060408089031301e446e820d075e0e4406cc359069e450421885f7149a2c9c9198afa811302240d6842101120364065836b069e0e2a044c34f035a020406c80890312081c568418996020bfc59b83890dd20622044c0d90102081c0d680d906b20224481864a831306248a941adaaba036208ec29313f1036635980d9069e03ce0e9807e81b30d3c04080d9103e08041ac81ad148e238446f8b0707121ba41c7812501e603f41f38b011856137c08e41ad86b2207c0da8707035a124c21887dd120a03ca0d6ca5922f223d206cc35917fa06d42e880d909ae2c0206cc5d10bd614bc8a1841a81030c0c22e8357035a091410280d9072602041b586390e521ad40c3819708ce4a64370843081030d5c0c38bc9133e03bc2188081126a026c1d383ad143e2452040c92d071202045e5439381b214040e940d9835a)) (q (ReplayFast.packedGroup 6 0x100420594472d6e2d4c58b8aed0861154e206807088a3026c1c5807100f211dc206c2ff20450e2e2a79669060e006c0e3946706bd09262a78149055a01e431783d70c660e2c07e8109020611dc211824903ca071c038809b060e3b921c5c62f0c76026c148851f00f20f5c040863302920ac4038838b06be0c1c17f840d031e193c0f890230a4211ec23b84f30c824592206c079081a01c21c5c62f0c760a4428f8079010201c41c5840d881a008454e909d18c5103604d80790b4d0e2e317863b0522147c3908081071606bc251438b80f20e2c01086e6871701c403c8b1106d7315c85f8c6284931c9438f872100e2026c98596690a520e2c669831519cd052603c80810a0e05249138553049210341b589d2881b1144280436b8aa601e41b542498aa610342238079010209248518573052509260a492270aa61bc412489d28293020403c85530de2311c0a48c488aa7154c35e46f1810215ce1eb83708aa702041b8840d088e0a44040805f0b2e11540c086c1020232ac58c440d888e0ac404086490aa615cc35e862f0b2e116c36089c10202103409d46c18042015c62692b30929103622a8b1916162ca4206809f13051af603c80810a0d15ce2a985730b2e18be04083708b2f0f5c01545738102060403c85068aaf01e45a292271755154e331867100f2154c2d985ab0ae60f022a9c6710cc60a4428f818b05a2111c158807901020f04297813b013a165a27dc15f00e1135e08d8d94868b008452c41d989e217fc23682fd0aa618d4317866680e30d1403c809b00e207621a2c4d700e2026c1a284fb182a4acc57b44fb80e20d140e284d7013613ec92a83790806461c60644fb80e20dc21a2c34500e2135c04d805715ed135e04d849f80422bea1a2c09b093e0d1404d8081093f2d6c0108ac688cf3e246c4810f1bc111762f981f08893119c224868508b90e1e320878086eb0b1c330431f86660c84975431d9bde366418b8e0e84db39f47ea83172021031614180c483c3584c32241d383a62b0435981e083a71ccc01540cb8dda1bc42c884c30e5d00ae065802b0aae0d6452a826d03a61f7459d426d869e00aa065c02b0aae032c136831d191e0e346648a8703b64a3455f431d86b200aa136c26d184200ac2ab8057063a13ec534431d8056155c02b92c1172109b6015855700ae0dd40158557286209b418e835915810c76a188a8706b22afa136c02b0aae09b494580ca84db00ac2ab815304da0e1c0ed426d8056155c02b83748057127c0158b13063e0c7424f8b13063e319435e805704d90c7e24f802b18222c4c35e831f00ae2dcc0df9081071a1e74896896d1466316218fc49f0d8200ae24f8b130d7a135c3b78b730e0a0c7c643801100550c7e0df8cc9071a461c18f8a9e8e0b127c589876f16e61af4382945711091c1635e849f18ca1c143b7916716e51dbe24f8b130d7a135c02b8c870056004425c8c64893f478c35e41d1893e0742144c2891d991dae144920c88370a2420d44e989d20742169c2d303a10f5614483d48bcb17940e8434386860742040c08103a1077e0ef81d082b305640e840c1818207421a3c289068d1da6144962c881f0a24207476585124cb2315c2890c55029614480a489b313640e84247848e074202fc05f03a11d7e44881d08ebb1f4c0e8475985124c6a3a8c28920ed1d0e14494b48e7f0a2457545558512155239dc289214d1cde1448e6285c30a241704723851256da335c2890cd51c765fd81d08c7318e40e8471b85124aa238bc289272d0cee144833a8deb0a2496a46f3851252622fec2890bf9187e144861e8dd70a24acd45cb8b96074236ec2892a691b5e1448cb88d9b0a249a246bf85125232354c2892185130e26181d08c6718cc0e842ad855a0742157c2af03a108c611881d0846b08d40e842438512090a158c2b103a10a8615081d085530aa40e842a385460742142c28503a10a0e14181d0845f08bc0e8423d851208f211fc289047d08ee144823a8c6318c40e846438512190a322c2890c89039e14480e6857b0af40e842b7856e074231dc63b03a108ce11981d08c6f18dc0e842398472074211bc23703a10ace15981d086df0a2489f419f85120dba06dc0db03a1037606e81d08057155c643802b033e10b462486bd0d521afc7628c208d7f1afc1aa81e08d7f1af435481d7021a065c10791408d53008432986bf03c2136c35483530b8a1ffa354c0210d7e07843298079184205f40b08e8c833f155c35e91e5033d127e386871b0d51004629c84e300f24a2c369865d20c21b3427e8729009a1c3c89e8011093d1b3603c8f150dba3e0a0b9c17311f20742329cb3100423162015cc870aae067c01580211676194c8f2842c8ca70084375938915a5067e2ab8c4882af061438284db2652194c3df81570f0e067a197c32f03a11b0603f8b128d7f4a7c56946bd98ce008459d45578102074464380d90aae020403c947a833f09640cf46a98c760042353c52921aa108a347c08103a212943474691a6ca0092196d4b30217020433590c31d9a39ec1b681d1065a002c02387292b6e10c4682957302160a34736848f1f690cb6040832c8d1f19cc218436d81360eb4347808103a21af41d682ff06d91a3e04081d1291a52544b1936081cb020401b803b01c91a364f38057136d19ceab9810b0536) (q (ReplayFast.packedGroup 6 0xa5a01bc03b01ca00dc0438f0d07bd039601d861709fa039400586350696021c1efd4b3010103961ab836c8077020401d80e486970204121834b047d00ee1ef80810b3200ec1b743df810200dc072ca89010f0204043834701ca0f7c365408781020394b8c86e70ad6021a373c3df010203941d5910d0fb5157e19f8e8b01110396072836f0291053637f814d09a50d362af834d08a62caa297c4470a5e32ac149455f869a271a24bc8ff01450e46b8c808085bf14bc65a42898c2e16dc322421181020d5c14441ab893e2bda079c61709f902260d580f301020224086807104220d5cb8c84ed057a1bd437987690d1d084603881ab011204340409719021652cc1ab94b8841b0204085c55f0d9503ce079810b0356020403886ca81e703cc0d5410b83560834079c21101e60d6c08540f383562e6c079420d80e2022408681ab041a0b7c15e420d835602040388617092e52ca079c1ab01e608345639389160d0b7e1c88080842306ac1ab80890356020410686e70e0a0b7c086807104223b3a382cb9d167e2e84537439181761c8c20d420d83ae1b9c10683908de31a6415e46e7a6ea06aa0ecc49f00fe2bda0d5c49f181502260448a01093e01c41488af70dce1bc4607805716b61fcc5f081d9182a06acab246f18dce5c9450046e7893e022457b86e70aa21fcc03f46e78fe6127c0448af7181e015c4478b5a8113280404488f7010201c43738877010d1b9e04080710806021a2afc42b25562a22044c07101110e8e36585fd15110e0e1c1855f07451b7e1bd877a8d5b0ed4325c2910b2518b6597928b166912de12d84b68127112c0494393830e0e4a2b5c0790ad5103e20780808c170204a84406584460192100c2250401140e57c82b689fb00a404042b3a7ea0aca113c2270d5a12ca03ac70b0e7a4d9c37787010d261ca404d860106da01d4a39441d8af618b21b9c44b06e50ece03c86d5004613f4b8c82b482af055c10fc0211381055e918846f264242d498c85030c1610c201cc4db007210741d9821f02ad182e0108a4d159a23b447881568a07008459344fd89da01e427e872924ce1c343054039a3ce140c01c42bd9b620af2197c639065d163629c80792a9a25c4adc90cd1b620b4a03bc10d095a008403b456f963a008461f44ad895a1e6a0d6c2c70d3d047e4578ed51c32045469341178b6e52ca089c4630cca047c2ab40318b1a26f2017c02f1aea044c0188d0e805f045c017411f88c6199408f93190d421a8c30b85ab0c89047e325810905820b14080866508c642cc03c8675010224640d6820f216a1a842b7910d06aa0204a908fd70102548408f95211e8d1abe81b903b1bfe36746b4411f9be240a47a5811f2055192e05f866508c61a842e4c7230545155e2218441097a4f2a19dc05715b5019605b8065004907d6325809b0e761c5c020833b0aae09a413b81f50dea401c2e48ff88c97026c39d871700820cec2ab826904ee355c0fac64b03ea35ea325c09b0dea192c706811b1f3a41bc253905c8c970a6c7048e05053617762ee8dca8b9317747c3428f9bb20a3c70645a39b523c3c14d8ede80633e2401845578e420dba100c5c90401100e13a87508737168c2014371942a015c4de431b89ea056c35a829101020dc436286d30da21bec37b855724aa54841cd831b01361c4a2e9ccdf19c2134a12ec25d04b635321cdc149052246fc015839b19ca338c2e980688aaf164c1cb431b80e215cc2ab80211e7a2ea20adc35b0d6a02040ad86e70dbd056e35a8071013601e4040871f02b60edc54e96a318ae1b4c63089ab06f2296c19c415b82b6192c38281d282b71c7c04086af0d6a01c404d815b0de20c6c72b471f8102192c58987058df61abc0a48f0b1e1e1a1476f46f180e2243c0ad87e12c2e10a2325c1490522020432583708dcf1b4c1b846df80e201e4010922715a229048b484308d7b19ec83446af810201e41ad82128d4f096c9a9464f8f661c022d4c3e50151169e7b283ed1a6d167e2b8874a88cf094441281b106b904862b981db00422d0208fc11f006616a410c92f10f5a00843b880d4822704640898cfc822f045c233402f9b12048401742b186260ac22cbd3411b6915ce562922715b5154e038809b19aa331418a8cf0891f123c218443599de19fc67643a78136053c183438b912a39f2156d5210dbd0526378814884cf041c0d782f6829305241d34107820e3d241c590268293099c0a482ad052201c40408721086a12eea90839720b63d8418a9020886b18ec0b3805e8817407418a905686270c4c7af83171e850c4e18c8313203d0ac67408e61062a3a4a133c149055a026c1488071010259a4b53830723860c2400d814f2b3a1ac439282672a420e5c12442678a9a017c33886a68493416c7b083191d2906de25d8eb4829318bc1248149055a0a4404087210e3e1c9431d86330a3e099c2a7809b052201c403c82b1042e102cb34830723860c2400d800d038e1abc29481b70762108c21a84519ed641ac18c8e98881701e410b807105fe409c7a481af07170c6474142b180ae20d404d81fb0715099e31d809b0522147c2cb863307ae1c9438f87210492015c0a482b1010220d413380fd0c9e0e2e10e96251499099e04d838b00ae01c403c84510212154c23d840b139a167c47a818f04cd102e02b88350c52) (ReplayFast.packedGroup 6 0x1c4a9081db11ad0d2e04d821c866f3fbc18b8fce863b1d04010831c864f35e468e83171ab90c769138a4102c210c2174c36d04210ade01b8db0851f0b241ba41c59492015c54e41c183820714564428d8b5e43d2033c067081210dc1f1423b8f6a181486541f580f22b8c0c1917b15c1048e0448c20810f3e04043828f1bfe026c0fa86f505d20adc70282430b62382420182690bba341a043c29b051a410c7e4807103ea41d4043804b064e048a043c29b2086026c37a905d048608ec2d8906f080609a46bd80871f390ade038804b056d0ba6038809b04761c6c15bc32706390a4e0ab89cc82bb00841748ade81df057407741d588f60a4a0a3c33704221b4c0be8359033e0c6c2a7835b2b7e06c437d82910b261bf439086b502a6183c41a833b086655d415f814703aa0ada19dc07100f20cb456d8ae10a5a1f3a0a3c0150912051cae5433984d256fa072cedf1e1e3c2c75d80e51a510a4e1498f04865b2eac0108ae283a31ca40e8872a86430014a9842ed85d60bb414a42ff8442089415342fb867e109418742e784d6546a169c911004218aa152c2a500e20a0455542a5854a2864140915d13a10a9614a801d24aa28541bc839b0aea26f4140816303b6274214ac28113a24e2450d4281937a0a9450d829506aa0a941408370854b00741b84281854a0a048a042a5854a269a140c9a7041e085c50d89bd052a0a9414091c10ae90a9650d92af10fe44b48b989bd03822864b4e92930ae90a0604d84e30dc2588ca2382a502ee0a0450b42a58cea22640088370852b1ccc3074281a5b24dec394421186de18ba03bc077095a269c140802100fa2542106c0470d99074e30f872c837b11a497741a180fe2c420c5c00b047d062610a818386762eaa0aec31d052a41d4091d025062e3a6a077cfb11ce20c5c7e540df8522190432740c989ea5aec18383092d4e0bec3769192803f007c50d80211399016e23786a48077011c1a5401d80b60a44077851326ce0624077851326ce448c00e805b00f2048c01d86f3058e1d7201dc0ef0a720074064805b02460cac2dd86b301be1ad4148807906b6057401d82ff1dc1048e00e80ef0a264d9c8918079037903be00e805b052201e407782a70246060c0c4c6c90db20e920c1c2c714b5048e85886b301be1bbc3a49367072a135409140ef80b60cd4590805b066a16ec858801d0d66037c148807901de0ae4ae6835b02b903be2dd85a0819301e4064401d80b60a4400e84ed01dd057628f820e81df164c665403b835600ec24f92971819037e077818901bd03be276801d0d5a332c02d80790a9a14e485a86db2da25b340778465024612ac2c682b926ce0b4c30e83a081bf231c276801d0d5a332c03c80df057a0a9c077851322460b1c9b340ef89da42c409a856081bf016c14885bb0316037c1639367066a048a06fc05b09da00743568ccb00f20ae419a805b2b9a0d6c077846b026a04cc148805b0b76062c1bc95c70d6a01e437d81a11dde06ac6948eff07da037a077c29100b616ec0c595cd06f2571c35a807925e604c48f081a10356037c37d881a81bf0b9c58d88171495032629d959080b701e4148898f00b613b400e83b51996037c377854d01921d249b38edd06f2144c2e8815d024642c42b097152412080c09b813508ca3c4415e85b12b82181c9d98183041a084419080ef054a2dcc0e9941d0ca503be2b78c3b01de2a52190cc55153203bc62742a5952e0dcc5d2421196122c4c5248adb06e62c32106c021041a489c569420d80420834108802101d20bac9138ac4841b008452640c980f20a444c784ed003a0ed466580df041a0a9c15c85b1019108364c78291054a16c410642a589da00741da805b199601e415e82c72c361dcc89142119636569c570420d858e17da06fc35304ee17c42fd8a5b054e0b1c328405b931e0ed4148801d09da01e406f82770be217ec2fb8651058e016a0b3c61d0c220a9a06fc0df131e059c0ae820c82cf037c4c7820d01be007427685130ac2059c28990b107564222106c01d00f2448c9b390f30fea06f616382a682cf57cc868415d86aa048a06fc01d131e17e42f782910bee1944163860509da0ed46658079054e0ae4064c15d0642059a02dcccb054d00763f98079041a037c02d80c9076a0072064c6d5019100760de801c80b7016c9a19231111a008444c420d89da01d41a780c9819206f6377846f2c1e4c52064c9410039016e064894100b61c5408686ef0fe6561c00ec4ed003a1f449b3401d8cb619540de801d0d2e13e200ec079003a263a0dec6550cb61bbc27680790d265314322898f0bca1b2431c415dab9a1ef44c7405b8fe608340de805b021a42cc1d98355069e10a462d8b1518aa15bc550815d089908362769343052201d462541bd9236488200ec3350b1200740078225054903261cc84ed257a25043f1405b8dde14e43c5894b05220322018c05b0049007e0de80710e66084410680570fba267400f91e3006108466598070841b50644da41bd80f21ccc19c89c6822f13b403c808106ae0af410886a90cd61a3a072c053096d021e08d84a68077127c5454037806e021c01d83ad0419021e043803b013606f201dc0870102185c01d864508fa045c040403b806e0eb4043808106ae0cb201bc081006e0dbc01d8617010200dc32285b7010e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4018928b075606da018c079003e084c75a825109ce122c038809b00623bfc32e80ed0785022e03c801f042619b404d808b01cb09a413a80e481bf01e400f82130422139c00f807101361b4c29e865d28c21ed417b40d9950e2eba052c551003a01fa045c04b1d4d021e2bf858b0c7a0bfa03ac2910c8212cc38084130b9a2812034d32102f9019e03c801d01b2019c03480812e3200dc0e4406980d202041ab823c80cf020403380a500f20adc00e80d90721019e1058069010201e40be8067074601a40408243001601d404580f3010d022e03480810486002c19284fc810f01e429d81d280eb01a40408243001617f437a843100f20204079867280d3019c2db8357081e045a033c03700f2007406c841b010101560438fe48063127424c946105ed007e018801f01365a9a00fc09b00620d6c03a88432b7e01a41ac86b509ea01e410880550da6063c0dd808b003e062419687ff00ce1a34010967505761234570401f811600c41ad80752b7e13d404d884306b201a402a818f037608442f182910b2601e4015801f03260bb412281ed1fe1022e018835b0df601d410886c5013616ec11e8149052246fa03ac07500d200c437d835906b6037c0d782110da61b443628079042a0a4428f808a81bf13ec0a38030811701e410a81490522064c0d491bf00e200ac1c582ed03e901d603480310df60d641ad829101161c8436886c501be06bc8df807481bf00c4045872104aa00c4045872100d201c46c7876502bd022e1ac80ec80eb01c4170838a80d30844018835906b613d414880692b7e0e0402a406989ea00c41ac806900ea01c43be8147055901d61488397028e0e02034c64b0061019e03c832d00ae0cea02ac031033e0c6a018c211006201d492a802b01360d6c03387b50cba0db403c81fd023a01a40a4850d0192015404580b583265482045c07120b6408418b8e9480ab0d6c27a809b02a606bc0d28e9f1db24adcae5952100aa1c4c0ed8ada80eb026c1ad806700620db427a807903fa04740348149019201d40d781b11ee6012c3278edb2d621bbc1cb861903a901d61ad806703fa026c08e806902920324018836d00e201e4136808b00560e5c03a81830c3202d2045c09b00ce0d6c08e83c709ea0a4437793690e0216c41d2407580560e5c30c82ec80d3178c038809b0d7e1da4077406786b60db40cf807104ce0524286855300620d6c1b684f500e2026c03c8309238615ec2c185870dda037c0a680690c0e0f641fd83f90866114419681810ffd00c61ad836d09ea026c148807100f2499c03a808b033e06e40a480310a9e063c0c9860f0192019c0f881af03664a2c08381f5060e10cc00a824e81170d6c2f1829109ea01d4933836d033e0524045812100621434064801f031e019c0f881b3048906e61cb952100e2026c25d91c3049106a603880790042015c1b5406785220b14168869d24c61a8437c8aa500ce134a018c07906b60db414884f500ea04840c9814901924adc0d78030832720d401080570712318a064c5150efd00c61ad871501360a4427a807506da022c00f81210062063c0a4850d24ce01c494582b106120e9cb348307019215ec2c386ed03f2006c00681b301be464c2698da101c2019c434819303520c648268e011b3a414a0d4cf591b6636747ad41939a620c646b84031831e065c04d829100e2178c3da811d03524bac0dc81b300821ec40188192837306e4114825d02360cda12ecd6b1ae2131c6ad42299c020c5c6f541b99a36135c73b41a9835e06c4114412181360a4427a807506b60db4045801f00e201e410a9521072e032477d87031dc6178c18b822903623942045c1490a1a026c27a926705fa022c1e386ed0e1a0c1c39383690a224c4a060c25f04a634f2045c09b0522052417e84f500ea0d6c1b68071061206a4060808b0372054c76c89790a7a1d3429386192a420e5c090926504ba102c7ae425d84ca10820dcc0c1011600240a481a906b60db404d864f09a20c2414882fd09ea01d433a807125160e040dd83cb2a420e5cb268e91056207f40dc825d04ca15cc254802119662ec212ecfeb1bba3f9c3a78fa283730c9c6808d470e9e35aa060c1490352026c184829109ea01d4933867506b60db4038824f04ba1c9c29386192a420e5c0dc80c1056106e604d81530362048423381fd0bc61ed40dc839884bb0d6c27a9267049e06a404d8309052201d41b680710a2a1864a90839704ba0c4c15884670241097604d829109ea01d41ad836d0a2a18641cb952124ce093c0a481a90cea07f42f187b50182054c0d88399024206e612e8d6f04b23fa2090c07902420cb2060c09b052213d403a835b06da18641cb81490352193c268869d0612054432c80df047203d406041a981360c240a482fd0a1a0a4427a807524ce0d6c1b680710df216142fa850f0a22144c28a853d09661864a90839705560da40dc83ad12f6172c0d481a502820ac434b81fd0c450eb6038809b00123b64b5482b08557195c15543ab81da056a1d0c2330c810dc61b88f5c87333de47c88f950e9e371a00cc0191ada41241f69050803300646b583ef209500661f5801886ff095c7c24375a5ee1ee21b8cf9304a63fa21b7c02100e201e459b8a530e120dfc29984b502a618b202ac021244e2b5c02a835b0ae5076e04d807f0c1e) (ReplayFast.packedGroup 6 0x1a7435293cf00b646fc32f865900ce121c376870104d2089c35580d309020914a4195c50aba4f62069c67501a5018e2768549004e015403184d1098a01dc1d982b90d3a016c68f95cb0572068433a817903ea07240e981d5087608f203dc07b03a501de013805505220a1415086410bea0362031d5c7037a13b4013805501120a44031828505060a8406c85f50bd212cc243814908de019c122815d058a07cc03b41499f76035c03340d98d3a016c164819280c70ebc1d98700804f015431b80632b82009a031c055029218dc07282d0804f01541eb81490522091c01384ed03da1c04b3685830c6e12bc9e782a301ca571c0de85492b5a002400583e309a611fc06c869508de0b5c16a81ef00c5036601b854901124bcc3518a0500ee083c0ea80d883db00dc02a8637004e052407295c7037a0abc300869906ba4c842034149806e009c2768055054618dc29c9163216a4884a3a874d2c621a544a5835b02920ce416b81ed05a905762a4810d01ae0914231806280ef00dc918806700ee0bf4136815d0e810b4602a95c7004e13b41578291048e0f5c3f9867504a21804118835b0e0205f4134832b01a648c42408193848a019a069c0372a420e5c1b5836506b20b442cd9698804f015415782a3032656b402080270f6a0a8c15786750392094c0fa81d30166046c212819705ea1a4c0fb80d32a050bd60e980f307be099420f4193806e1fcc33a825106b607241298161081607d408680fd032602cca6b82f5047a07f40fb87c7104e0b341244055889a1bac005872300a9113602a822b006110de0e4811b04a50c36186839888570d5c0e983eb023910a616182a682c300dc0b04425806e0d72210c0370815106e01b8b0b00ae141a1d3c0372c8611540cf41ab806e06ac18383a6882707c4040c1c901020c72207c52f197a0472043c24306ae123c184401f803e021a205c01f216d0bfe00f82fe8813007cb0e4407803e1aba0e8c01f03a1100e00f855e82cf007c0b34297803e0a5a1fdc01f0de1034600f80d0865f007c19743f9803e15521efc01f1035032e00f80ca87ab007c2f242b5803e0ad21e2c01f0a890f0e00f84e88687007c1a141df803e077a06bc01f01ad0eee00f8a888767007c3af43af803e1d721d6c01f0a4905ce00f81728757007cac843a7803e3b221d2c01f20250ae600f82b88747007c38e43a1803e2f821ccc01f2d810af600f82bc8567007c1594391803e3a1a1c5c01f1b890e2600f8f168703007c6fb436f803e3e321b6c01f1ea10dae00f902c86cb007c7c54361803e37ca1acc01f20510d5e00f9036869f007c7ec434b803e1cba19dc01f0e510cde00f8e3a865b007c7f04327803e40f2192c01f1bf50c7600f8f56854f007c153431b803e405a18bc01f1ce90c4e00f902a8613007c74642fd803e3462176c01f19b10ba600f8cb085c3007c7e642d1803e358215dc01f1fb90ade00f8f7c8563007c79742ad803e3f6a155c01f1be90a6e00f8cfe8533007c7144293803e3b3a145c01f1a4509e600f8dda84db007c6a5426b803e38f2133c01f1b09097600f8d1084ab007c7174253803e37fa124c01f1f1d090e00f9046847b007c71f410b853605e2040c29902f1015600f810a807705e400f83651be900de01b803b003e0204b3581788077007c01b8081085601543b585790075051600f8fe5028a37fa114c02100ae3142108c01f1dd9082e00f8cdc83fb007c81741f7803e41120fac01f1f7d055e0d5849f00ae303a06cc10d2462198c25481571762036456d41578042055c57441f1803e1b94a5941a58e22148a033c067003a0692033c34f00cd076e00f8251132210ec3e08d690eaa09ac13c88d083ab072400f862703a7007c6b441c9803e3f920dcc01f11423f920d4c01f294e3f741298f50834b0a5401082928343007c05b80e1008e0b24153419f80422c620c4c01f0266536415e418380820b9c1358577047d05e600f904282c3007c423415f803e24aa0adc01f2965053600f840682933afc0be4147803e14f48cf8e4f07520f5465f4121803e336a08ec01f2075045e00f86ca81e7007c81f40ef803e10aa03ac01f1de901ce00f86688003007c000403180aa007e0188075010201cc1ca801e806301d4040803081db3b2c75a828b1dbd039613a83ba81bf0b2416381f68137321c02b8b1281171a1c76f407180e241c4837867b200d01e6019859680eb067c1ab82e880e7026c52d801e80e341cc80686770d0a403a00fc0310136007c03984e704224a2c369817900f20d7c29e819f02921c9c386870f0cba1c5404580210906153c0388075078a0dbc1d7836080f30844039853d0da6067c0a487270e1a1c3c945865d009a026c00f84e710fa00c4148807901be41e42f6835d08260e8428140df81fa00c203cc01f00f247da045c0310116015c00f834a8117026c03c81a080e700c400f809b00f2183c06f80ed01ca01cc0458b3280e7026c307807909b603bc0398b3681df026c307883522f503b604d80310c1e007c0388079038a10c49d38b1081bf01c400f8741013600c4307807901be03965298a5110f2296206fc09b0c1e01c403c81612c3e022e49b8b2e8063007c038809b00f2084c018817d063a395a018c0df00f2007c109803101164a2c076814902b608c43c2933b01c900c603c801f0426)) (q (ReplayFast.packedGroup 6 0x51a0f8c0cd05c60674b8c89932a92139410689730c421b5c0f8420d819a0b8c0ce899308da0832195c417024106760ce832b000106060c082f08657067419582e3019a0ce409a91410c850ce627682e3033a0cb696b8642833b0cac171809b033a0482195c07706560332171c0cd082608ac077429b8d0a0722066c0cd0061096651e864483c3144c309859103c103361dd80cd1e1a056a066c259019a0a6c23681210826433404d429b82760b24351425983a6185c06682e302420a6c09d82c10b56185c86086030392092412c8054853716ac14d42e385c60f9486681f085c716ac30b809b21810a6e34c90c0819b01dc21b826d05360b8c066806686570434b8c420d80ee07240e98413022a083411e428ba3060a2a0d4c26d03520aea168c33509990a9685a95c6821f35346ee810f1c610a56adf8281857a16cc0af4257858a0aca09cc13904ad030e06182c104af18a403b421f8b86095c88141b983721a1c33c832c83731af415641a987da0d3a036c1a900da0dba04dc09b07bd06ae236812082d30d7c348415f857a56ac15940eb87b20482056c1b9049101de03b821f003a0a5203bc077052a0084441407780ee057c1524077854a0cf401089c700ee0b44082802112aa225c4e5839b0ae901de97d82810042272c0b4835b050201dc006839500420d540d5407786560414140818f004201dc27886ef138e223419c80ad2dfa0d344e18395020a0a0402a818f004222342b680eb050210bcaf5433989120e54282432b85020cf40af431386a60152184c4eb02410876b67812082272504082cb2500420872070ca4d016b00840f740a7822602d405382a6816b02d40538113057102d623188150a22011c986810501c100de01b80b482af00dc0ab41d9806e07620e0c0370381071601b81c485a700dc1694281806e0a0214ac03705290a9601b82a4860f00dc24a42fd806e0eda0c0c03703010bd601b86c085e300dc28342e5806e5482168c03705e10ade01b837684b700dc41a4241806e3afa11dc0372a45085601b8214842700dc109420f806e083a11cc037189908ce01b8c42846300dc6054229806e2daa10ec0371891085e01b8c46841700dc4ac4205806e2a620fac03718b907ce01b8c4a83df00dc54b41ed806e2a8a0eec03711cd076e01b88e283ab00dc60741c3806e2d6a0dec03714c106d601b8396832700dc60a40e182020382053c815279e029c34984630fee048485a957f0855029e9e7860108c64f3c3498557290206d40958511087a0f843fb80a70082064a0dac5690ace12f470b41a1844608840cfc82504fa01520c9c1130565063604e8120829b05340b6c415024105861f0936c814302840904149a80e08143ce83eb0bce1242049c0370896312203bc94101260e5403b835514b501de01b892302920f041ca8077038a227c0c3816102da0d4c0ab8307081905b601b81c502420dcc02a4161924611c20a4c03704522c32049c9410292024c0b6801d10e205820b6c395135a0e54175805506a6296a0b0c367190d05260b0801d012600844e3812102d20cf44e4845506f605220b4c01d0042271cb7789a682c30074010816102421b7c1bd8a53067a321c22c81498dde00741ca814882c30074377812108ae0e544a0892908f20dec18940938126008400e92fb1669024e01b812109ba154401083950dde250497d8929085a10e44ba8831100e024c02a835b113e0d4c0d540939056024c52b8871139504860cf812082bb489497c4149925211e41894143889e26348ba92f8824300dc61c40d9806e085a069c2910741015601b805481371a642154087807a010415e4077806e026a036c1a9056e09841c440698d621aac2014063824e03b202dc037043a06d441a839f0fd21fc48b991c5164659945f78a58804f018c184400380b6000c013806d00d200dc419406d80062b7c013805b00d304840dc820b0a8e0922033c0371615016e01b8003004e0724079831d04c201565d2802115bd000e3008251004e02241488675063a0724079805503e218c431b835b00b607d400181f70cbe37241dc817d07320c2411380638632090a001c59d10c220fc42090c90f52540c00192ec80b7167415482530f7615943d7824910420b0c43081f680ab03cc18e859d039219d4153869d05860b2412482e50479009e33a8055004e016c031869d0d4a019c15c806906b607240bc81f502c2076c094823c80d3015401380630d3a19d403382b9008e090435287b50b2a0ae4090820b039205e40fa80f306ae183403482490ab60b3c0e9823d04ca04542df40698b86096c1ba406785420b0c16481c901e6094c124817f0479018e031860104763dcc37d808680c7009c02a829109ce018c30085f50bd20ecc3da8f73050a129436384b280c700dc14884e700b6009c02a87f30d3a1a941dc8665237e05a411982390b7a129476d8739084a05b40d881af2d6211cc0e180f50b9601b416680b503f9016e0138055052213b402d853924421d343008233077246fa02dc037004e01543f980632b76010434e86a500b611a4072823303ba02ac0a182b90d860b1ca9081fc80c7571c2768549004e0a440de80631d3e05f47d78ed9009601a4070802505720634089807709a603642e6836880c7571c2768549004e01543f9829100c6094430082310466) (q (ReplayFast.packedGroup 6 0x11a4090402b8052002c110804f0b7a3c9cae390cd296e00ac16887b50da64a2c0658329078e027404440a9821e02a408a811b1b0d02a668081111a25027613482d11d4e1b4c06982210022139404e80a9040d02260058591011102761f2800b0996132428c854b0476182cb7d834b08ee331c65285d3055e04342eb8ca88113130c1a5402f805e00c609d80768057571c0ba804f0b7a52dc1ad83028053010c014861b0b724a2c1e8402980520cec74e81b1094500a60218029017e00c401583cb0112027c212408980160d0a02ec49f046100ae0188425017e00a4021800b068600c405f8029297a010c005809f079a4bd40ef81890af60f0c098870b0c8e0174015820119f5017604482f72b5e06da018c0bf0052010c0058031079a4bd498e857f013a0d0c1538159011a02ec2ea805c813b010c98e80ab03be01740c481310c8d00c60218409017e12fc3c79177090610141d480290086002c064809d011e0a9c1128030813b1c3c021800b07aa0272064c09f068502fe021800b0c763a748a794b7017e0a4437084e50016074205fd14f07ee1004021800b0c7652dc74e86d309ca473c148800b07ae18ec3198425013e02fc48e8386817f152428b85190a36152c66682de81532474b22409d8c82125a018c28302dd00a602185bd296e571c16880e48017002c01881f107f203ba005c00b00ee02740548617005202fc0a240a987760276005971880c30b04122400b80c20824005403b882a048401d809d01ce354204ec3e907de353a01dc41500760482005c00b02b50216160819e80170214005407383c6079201dcffb1aa60fac7fa400b815200ec00582bd013a07ca01dc0a9057a018409090cd021601cc0f081a2801702a415c82bd05fe0184018834b0c3e002c071810b0076048403981a30b6216442f8823e80e70fa40ec403b81520ae4018834b0c3e002c386870f057a0bfc039803a813b027c05e40738b62170411f403b80c202a415c80c900620d2c30f84f1057a038c01d846b263100ee1f384cf007604dc05e403b857202fc00d800b05fe00ec09d8073013a0414109869f058e18fa071c0312b8e0b4437a40a984120186054806101c501ce10080f7030101860548061045601ca054c061017a00f41c780a9022d01862d1829d052e16dc391806100160d4c37541e583ca079c2b641f38daa1bca0d6c5010465037e22980df008f00841194031808e14f420995c703e6083411e80310242068c1f4810b86c2042c1a741a38576042c1c0403183e6104c023820d017a00c4288853b047a168c09582b9088e145404f809d0346084c99181f9030206b4082423d808e104c05e8031045604c4071420d8826078636e80bc8063011cb8c8030808f104c023808583c20eea023c4130b6e07cc29d8511008e1d640838447020a02142208180841304c405e4201874e0bc20f9c1f12e3202f4099811c83e300c41dd815b03c3041c78641d9807604dc17141cb964e00840f9418b841201da022c285008905ee6dc8d7f1e1236aa0b0c413051200c2013c0270639041e08386d50005041e19d80f58c6a0f5c20980f50776000c1a9806081eb4aac1a9897e81db13cc09040a984ea25fa045c6930bc102061b886a71e61018e11b8637054d01862e4818b054501160b380450b1616042bc8650808b01140b3858b0566018403195b3022e172a031c04500c604140408061054e18540b3858b0b0215e41598055011602a4303956b022e172c0c095251aea400412f8f6a8117022c0318105010202a60b384928117018c0408061008a059c2c585810af20acc30384ed0116172c06e952507ba42d4ab8408b80c6020419682a680c701140b3858105660a9c318873f0116093c03182d6811702040b386010d45020602282b3054e04cc04080bd0c61020602285870b16160404082b3026a0a9c07684c2810301140b382b302520b5c0998135054e01842c586430b96092c054406983023c12030c2a70566162c07a8045020a003400d8167011614540348061036a0b9416c8129024e0404979808080c3003400a819100c20002045c489054e184c30a808b036a153ca13408b854e0acc07a804502ce0b640948127020203f4172808a81eb1cdc318408b820a159c040c18120a901a62c5948102620b6422e81b480c303f41018168808b0a9c30985870b16160415985df00d239fc68f808b061e007404080f5008a01840bd925d03fe565a07ac55105660a9c07a833f06aa0d4c37d824f22fe067a07ad66d020e0762040c4e30101022e034808b003a0b9417940df88a62c7a054d5ed00a9022e034801d036902062a485390b1d01a615982a700d218540b3840f05660a9c0349481000101a6b8c863080c301142c580b701ea41e202ec2a7057a02ec1be813300ba0414782808b1e1d01760f08355057a020409982a701760df406e82ff0c0217fc01180a900ba018435080150bea02ec1d481670402037c1c384870a7e52a40b081cb00d24f620f0c2bd02661a9206fc5f301bd006600c816c8347133c26086a90dba10420cec8c3024105fe15f81a2828f12cc2b886c726e5039e7f983ed1ff5033608e8253049208f40e480f30d1205fa05ec0cd05c6067402489930b6a5524272874301ce0e3c05c80bd028e08340f884c907b60fd40f0919f04b1051e32187350b22) (ReplayFast.packedGroup 6 0x11e15382c30865002602a822f00ae01d40c58011001201bc098808d012a0ad415e82b30506031427185392c2605bc2d2954c8013015402b807f00be138c29c96130012037403d400980ae08bc03a818b00220ad41598283008e00240bb85d52c460904140405f8c4a08bc02b8011010e0ad4159827f0136072c02f82e50491026e0108011038221ac02b87070e3221bc3ef8363003a0b92043c22f008a01d409a954900ae4c640a6809b2ded01fe02a822f00ae01d415e82ff026a036c06e8047031210aa023c04700f7169425040478a72138c37185ad2b4a175200ac05700ea062c0108015040a07ec98c805700ea062c010801500fe034c008815903790056008802100fe0054023822900ae07ec02b9319039614dc5ef815300220b9442a4015804208cc03f801100ae00840fd81010626005401880c70452073c21840158202015c0fd8015061203ac9e5843e802b01d409882b500de094402b80a7020a04040fd818b0022176c03d80870b52005442986490cde03fc31282bd046e0fcc29540ff804203fc090868b030a215c42e93290f1a04f2043c057014e01ec08285db09c201bc0088021046a021c15980ff0242061409c844307a60fc4402880926521d6c09ec19b03e904e6128866f058609a43ab4121804208a207fc021045210c411c838d029103c60538104818b008411480e1053e10c2008c01101fe0484062805701fa0bfc078412180ae00440fc810501fe03140f9809d03f60bfc0908747004208cc11c870909fe0d540f7412181ba021c11f40ff8022015c0f99141056e072c00e80210c4a1c1c38c886f22e64abc11c40f189da03b60f9813d0332036c06e85f281af07cc2b1851101fe10fc267819881a303f409e40c580ae07cc0c3807b83ca093a008c057004201ec1058431018a00440e540c580fe038c03d84310972015a03dc057003a01ec07080e309b61714189407f803a015a03dc05703fe01ec33a929f0d8613bc084801f041a01fa03dc35500f502ae14194fe814715dc2bd832e80f70414051835300aa02ac03d811a8157015c0d0807b0521028e02b810509da0d4c101821d0112046c29c80a31db605fc74e86a48147015c1018089043a143c08d84ed0a921bdc09080a3001e0a4204cc0d101ae040ca7f4057838a0d5404c805702ad0266055802100ae075407881c280af015c0e580ab0e8a085a048c4890a3a1484062802480ff063c9c380ed00fe05ac0dd817129fe03e409c407f831e4e1c04c809129fe04940b48025063e095a02bc0ab004201fc02b816303aa4bec17e935d2236142202bc0ab210620bc8968509105a42f402b802102c60b4a03fc07f02c70d540e2407f815614d4010807f02c6064a03fc07f14f202aa0c9c15703aa070ca9e8192838b075c01081c48157075c01080ab038b071421040ab8156085e010821682b32a1c0e540ab8862056419e80ab2566038a0acc15903960e6c17a4159820a14c4115912d105e25d42ac8bbb03020bd433881588457041460180c705be14c485e882d12ea15645dd84470302063411542df80ae00849ae822885a74d740e141d783ae02aa151c13100e90a7606c807483af065c0eb84208523000c276808902361a9435186110cbe16243808edb0522190214bc1af01b106de0db814b05ed0a462da817e824303dc47f8120817702eca7f428f91fe16a208fc11f027d0a260a581b1064644ba13ac4490d3e0412134c5ab07e5097e08d810481df045c077421d81120872109c2130421033e33a80ce84b3010c0c4415982020562127c1d902f103262be80c880bf14ec02f83b4849306d4179415981d60564221423f83e603f409c423d835605b211dc665020908c60988210830f07e4979415d823617a44a240ef81de05fa0a1c0eb08850166118837b09be216c2a08187060e057417592fb01c61ba495782f90286220444284f723e247143a9834912ea01620aec4df0aa20e0c0ae80e31246060203bc03100ee03f41094231adde072a115c1010061085647f80a2841f080403a410d821a53aa106c10d08e9082608688e8819f043406740a3821a028a103c10d08ed080e0868e728403043410a40d9821a03620a0c10d041d01de0a08076827b04f403b413f827e01da0acc15900ed025e04b8076835706ac03b409f813e01da047c08f00ed06360c6807683f7119403b4129825201da097c12f00ed04d609a8076824f049c03b41f988de01da096c12d00ed04de09b8076826704cc03b4095812a01da080c10100ed03f607e807683e7080c03b408d811a01da07dc0fb00ed03fe07f807681b7036c03b40dd81ba01da098c13100ed07c60fd8076825704ac03b416180160582065c5830195079e112828e83cb002c16941e385120a8a008c3a100210786005864483bf16c445441d98016190a011c00b004507461f283c883470f941e7418987ca0f2a090c419024105fe208812082eb0ffc090415b880204820acc4610241025e04b8120828b0fdc090413b8c06048208dc5ff0241027e04f8120822f17bc090410f87fa0482047c08f02410246048812081330264090410b89ca048207bc3dd024103be1ed812081cf13c409040e38472008459440d3868a07b2065c58708390326111817e80bf173c005805f075502fe30281208157008420d8306813b048423580768113)))) (q (q (ReplayFast.packedGroup 6 0x2fa005c05b0df6006c02a804f00160b547d082db00b609ec1418065002e013407c828701f601243238068809306bc0a040178506013c015910500d20124013805d06a2005a034c0f9050e03ec10094ff015d019602a805b001a4cea02dc01b00160b540278275055200ac0cf804f010a1a8c014815e805f1a8c05a400b8016006c02a805b005e0124015933b033d016e02780850056011402180650906016c2d282b50566042c0a282830c820ec2032c043009e02141e8400b8036013c042800b278a00ac0cf9539005f013c01582bd01120aca005c01b00aa00ac032819f009e021403482c5011200bc02485a50276002a034c19f010a0acc16b8049016e1694a7f813b024e0404082864700d1022615482c5005d019602780850056010c02d82b3058a169404480a10282387202dc043009e02142d29481013e02ac16b401b809e021401580450446016c0548065057e041c15984830b4a042c05d9525028a0154050809f028253fc00d8641032a034a05dc02b009e02a4032805b00aa0b2c027802b01520afc022824d0496013c0158107056602ec06d90b50402047a05dc085044612cc2d28143020e042c15982a7004a108c99d8621099e132405d81b5018e053c0a340c78ae205448cf82270bd618f205dc14b093a474c0da40a98092010c04cc2b3058200ba032c05b009e00ac0228055049a02640548065055209c413a4065810a088c259810705b202dc03294ff024e04043238fc104261cc40c08227060a06dc09140a9809e09cc13a82a929020b6204cc02b009e0acc160826f005d022604f803080b70224027808500560154126824b01520b2c15f8395020e0acc02485a50286016c06d82bf05660124137809880b701242d2810b0056011411184b3090e153c02794ff004a108c06380ed038e07c405d80c9093205bc294859100b503262d2810b25d6473c18294b700b502ee24e86cf01a902a6027802b019202ec0248043015102ee125802b017502a615982c1015200c205dc223024a01cc05d40c982060a0c16c40bb8446198407e82c129fe0aca044c223009e0214015804506f2015412680950afa167a042c5b50b5e09d2027c085009e00dc05d809c810b16d40278037013a02240ba815b021e00ac07f81cd28f2011433380848173065421284d30dee0bea042c5b50a92057c024954929fe02e429c879880c30eb402a4037809e05d40ad802b01ea021401580f5050a0184027817502b603fc13e8037019216d405d40c9844a032201bc0f5009e056c0ba802b01fe09f415f8061017600dc15480a881ff03fc02a4107854e552415940f5805603fc030804f02b60acc024810700aa53fc00d9483052e03641a880f4820f00ac4c482b281ff00ac027815b02ea0eb2079c35500b9034e17484d280e3030c1594061809e056c069404f8056013c03a80f3026a04dc09782b3056a0af42da8e1103a2013403883fb033e0afc2e3803700c101c609a82bd1c22013403840f381fe013c03a820101e601241048109048903fe03a804f03660362038c2bd0b6a01c494581d081eb0174186802681e7384405dc02b017501867b08e031c8241646b980b10149013e015804f00c2041401480f501760af415380dd25d204d407940f5809e00ac2da85a503a2003402691052c460c3402e4061809e00ac07a80bb03f1013e015804f020a07e405d86370d3216940248043056601840cf40bb857a0a9c02480ba81e7067c161834080e31694024815e809f019c33a802b009e01c42d281d1009214e4271817280e300ac2da85af057a0a9c038813300ef0b0c0cf404f83960bbcb3e800e805716f402785a500ee00ac044809d020a019c17782dc80ef0a940154017802e01da06ac1c703225a9c0a840b589260412015c02b0f6a02d414e804f0b7a169404f80d3000204ec35282af00ed034e0d5800081a30a6c07940cb99d233443408cee818b043409b40b580560d6c3da402b86aa019c01580b5039608bc06240c781a203f406d835f027e023c01240c580aa03841789665105a45cc0628105084225048b680e2818b0e74b3240b5ab8e14e416840a781120412004c0090459016e004805a80f3002403c40a58012059204dc00913f90256004825a8127002487e408d80120352043c00914a501fe0048b3280cf0024033407b80122cda037c00903b9015e00481da808f0b24017400b80160412010c0d90421005e06c80ae8023041c08240098012029402b400f803a038a004c0210022003c0048355037900569c480e2801f4e2402b801d001200841aa81ec8013004401080570012065c0a08229003a08e48a08158801706e40bc4009802200841148057003a002404e9319039606fc8f380e28013015c03a818b00220084004800b017a0adc037822901c203140df818509c2138c29c9137127e054caa681e90b490026023862500f603d40e582b700121a4c02b81f9002a004401081c10e0e150c38c811d05da07dc43784270a150026023807b0c6e18c4004805700ea062c128800f03f21a8c32f8dc90b121bb48de400f802e003c2d481a080f7041402b8009002a01d40c580b5105620243ad8392808f002400a805700ea062c0108047012602d403e811d026e074a023c2ff001201d402b81f921b21a8432c805f057a04c4023405f846e12cc98a85130195) (q (ReplayFast.packedGroup 6 0xcda00dc617003600a4006804900fa0aa4026800700763da46db8f6305863c6c03980351c4901ce003803b0036014609582108077006c0068049009a04dc758801b026e185c014804d1d5a0b0c00d8137001a01f4154804d00763a8401a8d9a8077013400d8137025a384a00dc00d009201f4026801b0076013c03b85a680770034024804d000e00ea00dc00d00920134003801b0077011c7b4401b801a012403e82a9009a1764027801b00760b0c69d80511a1634cc67b8d2b006b00d4783809280a317644c580511afe387c2538e2280a339543b0876321b61db4049817a807701247b28d371c4e36f401a82651caa2f34049401b809a04bc0cf82cf1d61003602682b100fa0aa400680071bc2006c67e81371b3d006e03e800d0552001c6f0804f1bbe0fb4131953100a2360c0978d9e801b01f42ec800d003600ec023800a803700342ce804d00fa1764027801a804704bc02a80c304f9006e1d6826d03520d3c1908078801b167403e800d0162002403c831104a2005c0c68424801b001c12a812d0559001e01180730036185c0038029069d001e00d807d055201340118019088e00340238de71e7635540528005000d011e03e804680ef176403b401b803605e2039c0230036111c2ec83bd07d205b4048808d00e60b2471b809b068e3792046c00d0122006c011859b07d202346f282a11e72111c03985d9077a05b404f805505860dfa048c07d0552008c2cd83e904f202360068035077e43140464029805216d40184041909a01e2007c041001e01d406c81b30001022e045804f01d6067203dc1cb012201ec8f180e280f70e6c1bd807b08610246178801d01c60106020960480070344001408f819e000a045c1070005016602c8002811303f4001408781f6000a042c0f90005007e00f8002810310d4001407d81ca000a03dc331000501ce22f800280030004001407181a6000a035c0bf000501a605d800280cb02dc00140639d72000a02fd4f30005013605a8002809319fc001404185de000a01fc2eb000500de3268002806343ec00140238d12000a00dc6830005006633e8002802f176c00140138896000a008c45500050036001800d01be00440a089230006116c178844701c6019c177931900350046001845b05e2019c177800d03fe0c1c008880f01c50046001845b003a0bc2006c00300ce0bbc149400380ce005c001800d012a07f2001c011001a000c8f2807a800701d40e48379001a06d400181ff078a019408a811903a6047401e837d014e004c0624011801a038c0088445039500360898003003a083a001c0750006003405e40038006008c0f980370032003401880f50142015404a81b524ae030478c4003804603fc11080030062160c2c3805e8047008c00c40378032008c0018031090e0ea405086ed09da5b6a00cc00d009200c40cf80370132037406d803f033e026400181a1015610a416182cd074a0c1404a802500d6006201bc0ff006e0102024c00d00560102018c00d000602f401881a100920354031823700ed01260068031017a002c020c3df020100fe005814c8063003405e8003010a028402a8031026a049c01f82230442089406591de807f02f40428069019203540384031856a03ba011c0030046072c050805504be00340e9835500fa07bc043837b09ba57ea00bc0110395003609881370256000c054800d05660ae426c8091011202bc17380cc801b000c09882b501520d541418137001a10840188097011e097c03981e7002d00c609b800302620ad405480a3050a0044320808b012a04ac018951d007e028411d805500e2078c056403f800604c415a80a9050a04dc095808b012a028c3208031007e3d0403882c703f900fe09b813102560ad404580a9012a000c05182850c820034018951d010a0d5421083a9057a02bc064848505b601340f590f68063000c00b8155058e0964024400d82620ad400180a901460a143208355026e022c04a83a903e6041498a80f109da06d4287803106a616a402a800d008200fc0ca80b92b96040c04040a9826204ac0b082b30572031c2db80a903c1031e159818305ad024600582b501da0acc16b9525008256b417390f10122538c1d48027034e0a3a045c0ab018e022c00b40478552011a084d0f12a360caa07bc0f7065504161488104820f19d410340a381460412081c15d0209040611e810481ff07e408240fd8cea0a52045c08b020903ee33a828081f319d40af406380c60412001c003020903d60d28104803f19d400f40ef865e0412076c2470209039633a81d8800319d400040d59b920412069c67521ad032e1d18104819318e408240c78d36041205fc6752ded008e0118104817719d4ad440b78cea567205ac6751e1902be34981048157198c08240a98cb20412050c6010209022632f8104810b17a408240718d420412034c5f5020901960e4825302220f1202dc071033d01362438583097a00c44a240499c82416470190550136413a021c33301c900c647f91090061009e07380ee803759f40e5400b809e002c01740178d460412005c017009e02140058251005601141e885a50906045c08d801b04461904082847f01960a3200dd4bd001600ac21940178016013c0158043015210ca005c04f010a015402d800b0df6005c026802b06a6009c02e40178346) (ReplayFast.packedGroup 5 0xcc0188065000e0db41a9805d07220c54ad7831a800f0154019806900da546c1d64005801201740038649006601f41a9800b00aa005c07380690212003400c8005006a0aca004c031000e012403282b106320c5417095af062d001e01381cb006200cc008807d055202142ca85b5001a001c02e807d05520014004801380ce00fc18940099bc6401479b82c9001238d2003c07d05521aec0038013000a019c1c082bb06da0c9c01f82c9004609aa009c4311f06139c25280250035001e35d807d0552004c002800708623e0c27384a500420a5c0d8805a80270e440a6836d05120c5418d4011806601f4159801100ce003c00f803300260a8c0a64013802604cc0004025851206c406c82f6803f013c2da805f005d004e03381cb006213b435d807d0c4a009c0098f830a72013c2b04013803a0e14409807e80230acc0198067002200b4009801f029a003c118401f801e04d409980330515004e01682b300fa0174033800f01b603740198037026a04cc094809d01ce007c19580f7099e00940b4816b08410046159807d00ce00cc0e580270052111c00780370022004c17881ad1f0610c4079801d09da038407180d700720c1a01bc00f054605b201ac19f02661d5a019c07d00d600cc0318044806701a40358617006618442c585ab0ca20154304803100fa072c013808503be00ac3c281c9007e10c402b806f04721ae435b890b06020c2c01b883d016621b2019c277056500c60138242805b01f4014c5b5008a00c2013c029066a0d4c37d8061005a00a436c86db0d920cd41a986fb0dee0d541d486fd2d1e021c01e828f042a04cc00f802f004e059c259402d80520cd41a986fb00aa33ac6628261199d00a6014807d0b6600c401692ab008900b6014807d0df616cc02f802f009e0194b368087130200b4aa68000805b021c01486fb0b66017c01680652cda12bc24d8089009601c41ad84b0805b020466840298df6000e00181788037023c045400d801e019a002c07d003616740068261000a008c02482a9000e0c94155804f06c208643d390db1e120b0c1c54023816201e2002c00d009200a4011812d026e386c0148023025a003400d82610b3a01f41548267006601e400282c3043e0a62011c07d0052013c006801b04c201241548023006a00b401d83ed10a21e9c86d82c3043638aa01dc02900460972016c07d05520034024801b04c200a40278023006a1674161802d19e634340198079000a087a016c59d10a200b43d687670082020c0298d80806b176468a8e431c8a362c19080a4804701f4006801b04c20aa402685d9004500a601485d9008e00ba014c00700a2))) (q (ReplayFast.packedGroup 2 0x1d40f880e103e6016417840018e2a0724000801300b9000603380030392000400e803f00aa0d6c07187dd01c10006033803f00aa09ec00040038006072c013807d006200142db802b00ce001c0048333008657041ad817d1f060002004c02b0f0a10c2003c02b0d760174117833300aa00fc0744005800a) (q (ReplayFast.packedGroup 1 0x1400782f10012001c07040098002072c0c59140800f001417891b50f4a221c00e92af01c50016000800503960c1c44b839b0861001600a83068007) (ReplayFast.packedGroup 0 0xce000403d8003060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34657 : (runProg 6 (evenMask 217) (s34657,get4 s34657 0) p34657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h38 h64 h78 h87 h88 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u1 Z3 1)⟩,⟨Z811,(R (R Z4830 u38 38) u102 102),Z811,Z811⟩,⟨Z1876,Z5499,Z1876,Z1876⟩,⟨(R u124 Z2672 124),Z7014,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z163,Z3883,Z163,Z163⟩,⟨(R Z1065 u23 23),(R (R Z4958 u38 38) u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5824 u38 38) u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,Z7240,Z2850,Z2850⟩⟩,⟨⟨(R u87 Z336 87),(R Z4183 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z5122 u78 78),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u45 Z2307 45),Z6723,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7383 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4644 u38 38) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1578 27),(R (R Z5291 u38 38) u102 102),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2511 113),Z6887,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3415,(R Z7506 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7711 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),(R (R Z5628 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7073 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z187,Z4027,Z187,Z187⟩,⟨Z1127,Z5019,Z1127,Z1127⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7293 u16 16),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z372,Z4250,Z372,Z372⟩,⟨(R u92 Z1335 92),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2324 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,(R Z7411 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4735,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5351,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6921 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R (R Z7569 u30 30) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R Z7792 u30 30),(R u65 Z64 65)⟩,⟨Z933,(R Z4904 u78 78),Z933,Z933⟩,⟨Z2046,Z5760,Z2046,Z2046⟩,⟨(R Z2783 u102 102),(R (R Z7151 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4098,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1186 87),Z5053,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2230 107),Z6326,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2971,(R (R Z7323 u16 16) u30 30),Z2971,Z2971⟩⟩,⟨⟨(R Z405 u88 88),Z4368,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1371 27),Z5198,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6805 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3252,(R Z7435 u30 30),Z3252,Z3252⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,(R (R Z5396 u38 38) u102 102),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6946,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,Z7833,(R u65 Z118 65)⟩,⟨Z1002,Z4927,Z1002,Z1002⟩,⟨Z2082,Z5781,Z2082,Z2082⟩,⟨Z2821,Z7194,Z2821,Z2821⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4140 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1214,(R Z5082 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2251 43),Z6612,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2991,(R (R Z7344 u16 16) u30 30),Z2991,Z2991⟩⟩,⟨⟨Z475,Z4574,Z475,Z475⟩,⟨(R (R u29 Z1489 29) u30 30),Z5242,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R Z2482 u128 128),(R Z6848 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3351,(R (R Z7467 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z750,Z4789,Z750,Z750⟩,⟨(R u107 Z1828 107),Z5475,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R Z6976 u88 88),Z2651,Z2651⟩,⟨Z3591,(R (R Z7657 u30 30) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R Z7682 u88 88),(R u65 Z19 65)⟩,⟨Z821,Z4834,Z821,Z821⟩,⟨Z1880,Z5608,Z1880,Z1880⟩,⟨Z2681,(R (R Z7030 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z167,Z3974,Z167,Z167⟩,⟨Z1095,Z4965,Z1095,Z1095⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5830 u38 38) u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z7261 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z346 87),Z4194,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5148 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u45 Z2311 45),(R Z6732 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7389 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4676,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5303,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2516 113),Z6895,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z7520,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7769 u30 30),(R u1 Z36 1)⟩,⟨Z904,(R (R Z4881 u38 38) u102 102),Z904,Z904⟩,⟨Z2006,Z5638,Z2006,Z2006⟩,⟨Z2745,(R Z7086 u30 30),Z2745,Z2745⟩⟩,⟨⟨Z191,Z4048,Z191,Z191⟩,⟨Z1131,(R (R Z5029 u38 38) u102 102),Z1131,Z1131⟩,⟨(R u43 Z2212 43),Z6070,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z383,Z4280,Z383,Z383⟩,⟨Z1341,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1341,Z1341⟩,⟨(R u109 Z2328 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u128 128),Z7421,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u92 Z597 92),Z4744,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1654,Z5376,Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,(R Z7574 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,Z7797,(R u65 Z68 65)⟩,⟨(R Z959 u23 23),(R Z4911 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2054,(R (R Z5764 u38 38) u102 102),Z2054,Z2054⟩,⟨Z2787,(R Z7174 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z249,Z4106,Z249,Z249⟩,⟨(R u87 Z1190 87),(R Z5063 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2235 107),(R Z6416 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2976 124),(R Z7330 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4442,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 Z1385 27) u28 28),Z5206,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6814,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3262 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4764 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1778 u102 102),Z5410,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),Z6954,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,(R (R Z7629 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R (R Z7841 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u92 Z1017 92),Z4933,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2092,Z5788,Z2092,Z2092⟩,⟨(R u87 Z2828 87),Z7209,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4152 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1218,(R Z5087 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2272 107),(R (R Z6672 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z484,Z4586,Z484,Z484⟩,⟨Z1558,Z5268,Z1558,Z1558⟩,⟨(R Z2486 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3359,Z7476,Z3359,Z3359⟩⟩,⟨⟨Z755,Z4795,Z755,Z755⟩,⟨Z1849,(R (R Z5481 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u124 Z2659 124),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3614,(R Z7662 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),(R (R Z4860 u38 38) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1884,Z5613,Z1884,Z1884⟩,⟨(R u113 Z2708 113),(R Z7037 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z176,Z3982,Z176,Z176⟩,⟨Z1101,Z4989,Z1101,Z1101⟩,⟨Z2177,(R (R Z5837 u38 38) u102 102),Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7267,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z356,Z4220,Z356,Z356⟩,⟨Z1307,(R Z5152 u78 78),Z1307,Z1307⟩,⟨(R u109 Z2315 109),(R Z6739 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4704,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1607 87),Z5309,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2520 113),(R Z6905 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,Z7539,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7776 u30 30),(R u1 Z40 1)⟩,⟨Z921,Z4892,Z921,Z921⟩,⟨Z2020,Z5645,Z2020,Z2020⟩,⟨Z2764,(R Z7110 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z4056,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1141,(R (R Z5034 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u43 Z2222 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R Z7304 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z390,(R (R Z4340 u38 38) u102 102),Z390,Z390⟩,⟨(R u92 Z1346 92),(R Z5179 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2333 45),Z6785,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3210 u128 128),(R Z7426 u88 88),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u92 Z605 92),Z4749,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5381,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6937 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R (R Z7587 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,Z7803,(R u1 Z89 1)⟩,⟨Z989,(R Z4915 u78 78),Z989,Z989⟩,⟨Z2058,Z5769,Z2058,Z2058⟩,⟨(R Z2809 u23 23),(R Z7180 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z269 u38 38),Z4119,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u87 Z1194 87),(R Z5068 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2240 107),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2983 124),(R (R Z7335 u16 16) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z455,Z4466,Z455,Z455⟩,⟨(R u92 Z1453 92),Z5216,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨Z2435,(R Z6823 u88 88),Z2435,Z2435⟩,⟨Z3320,(R Z7456 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4774,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1782 u102 102),Z5417,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2613 113),Z6964,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R Z7639 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z146,Z3874,(R (R Z7847 u64 64) u128 128),Z146⟩,⟨(R u92 Z1024 92),Z4942,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z2096 u102 102),(R (R Z5792 u38 38) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2833 87),(R (R Z7226 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z323 u23 23),(R (R (R Z4159 u38 38) u78 78) u102 102),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1222 u23 23),(R Z5096 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6710 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7366 u16 16) u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z499,Z4604,Z499,Z499⟩,⟨(R (R Z1568 u78 78) u93 93),Z5272,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2496 49),Z6861,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3378,(R (R Z7485 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z772,(R (R Z4805 u38 38) u102 102),Z772,Z772⟩,⟨Z1862,(R (R Z5486 u38 38) u102 102),Z1862,Z1862⟩,⟨(R u124 Z2663 124),(R Z7001 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3618,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7703 u30 30),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4866,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,Z5621,Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z7062 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z182,Z4010,Z182,Z182⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨Z2199,Z5859,Z2199,Z2199⟩,⟨Z2878,(R (R Z7282 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z363,Z4236,Z363,Z363⟩,⟨Z1327,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z6755 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7403,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4720,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1625,(R (R Z5344 u38 38) u102 102),Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7552,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7782 u30 30),(R u1 Z44 1)⟩,⟨Z928,Z4897,Z928,Z928⟩,⟨Z2032,(R (R Z5753 u38 38) u102 102),Z2032,Z2032⟩,⟨Z2775,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z225 65),Z4082,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u88 88),Z5047,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u107 Z2226 107),(R Z6280 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2963,(R (R Z7308 u16 16) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R Z400 u88 88),Z4352,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1350,(R Z5188 u78 78),Z1350,Z1350⟩,⟨(R u109 Z2356 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R Z7430 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4753 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5390 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z6941,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,(R Z7600 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R (R Z7811 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z995,(R Z4920 u78 78),Z995,Z995⟩,⟨Z2068,Z5775,Z2068,Z2068⟩,⟨(R u87 Z2817 87),Z7189,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4126 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5075 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2244 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2987 124),(R (R Z7339 u16 16) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z470,(R (R Z4558 u38 38) u102 102),Z470,Z470⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5221,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6830 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,Z7461,Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),Z4780,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),Z5439,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R (R Z6970 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3575,(R (R Z7653 u30 30) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨Z1031,Z4950,Z1031,Z1031⟩,⟨Z2100,(R (R Z5818 u38 38) u102 102),Z2100,Z2100⟩,⟨Z2843,(R Z7232 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z331,(R Z4170 u78 78),Z331,Z331⟩,⟨(R Z1226 u23 23),(R Z5118 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u45 Z2299 45),Z6717,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7373 u16 16),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4626 u38 38) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z6879,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3388,Z7493,Z3388,Z3388⟩⟩,⟨⟨Z776,Z4809,Z776,Z776⟩,⟨Z1869,Z5494,Z1869,Z1869⟩,⟨(R u124 Z2668 124),(R Z7005 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3633,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7678 u88 88),(R u1 Z4 1)⟩,⟨Z812,Z4831,Z812,Z812⟩,⟨Z1877,Z5501,Z1877,Z1877⟩,⟨Z2673,(R (R Z7015 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z164,Z3884,Z164,Z164⟩,⟨(R u87 Z1071 87),Z4960,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5826 u38 38) u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R (R Z7247 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z340 87),(R Z4184 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z5123 u78 78),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u45 Z2308 45),Z6724,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,(R Z7384 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z512,(R (R Z4646 u38 38) u102 102),Z512,Z512⟩,⟨(R u27 Z1579 27),Z5296,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2512 113),(R Z6889 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R Z7507 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7722 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4876 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1939 u102 102),(R (R Z5630 u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,Z7075,Z2731,Z2731⟩⟩,⟨⟨Z188,Z4028,Z188,Z188⟩,⟨Z1128,Z5020,Z1128,Z1128⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7294 u16 16),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4252,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1336 92),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2325 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3203,Z7412,Z3203,Z3203⟩⟩,⟨⟨Z592,Z4738,Z592,Z592⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5373,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z7570 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z934,(R Z4905 u78 78),Z934,Z934⟩,⟨Z2047,(R (R Z5761 u38 38) u102 102),Z2047,Z2047⟩,⟨(R Z2784 u102 102),Z7155,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),Z5056,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2232 107),Z6328,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2972 u60 60),(R Z7325 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4430,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u27 Z1381 27) u28 28),Z5199,(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3258 u128 128),Z7436,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4761 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1756 u38 38),Z5399,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2579 49),(R Z6947 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3524,(R (R Z7617 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,Z7834,(R u65 Z125 65)⟩,⟨Z1005,(R (R Z4929 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R u87 Z2822 87),Z7198,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4149 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1215,(R Z5083 u78 78),Z1215,Z1215⟩,⟨(R u107 Z2269 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2992,(R Z7345 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z478,Z4576,Z478,Z478⟩,⟨(R (R u29 Z1490 29) u30 30),Z5243,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2483,(R Z6849 u30 30),Z2483,Z2483⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩,⟨⟨Z751,(R (R Z4791 u38 38) u102 102),Z751,Z751⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R Z2652 u60 60),(R Z6977 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3595,(R (R Z7658 u30 30) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R Z7683 u88 88),(R u65 Z20 65)⟩,⟨Z822,Z4836,Z822,Z822⟩,⟨Z1881,(R (R Z5609 u38 38) u102 102),Z1881,Z1881⟩,⟨(R u49 Z2682 49),Z7032,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z172,Z3976,Z172,Z172⟩,⟨Z1096,Z4981,Z1096,Z1096⟩,⟨Z2155,(R (R Z5831 u38 38) u102 102),Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z7263 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z348,Z4196,Z348,Z348⟩,⟨(R Z1304 u91 91),(R (R (R Z5149 u38 38) u78 78) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2312 45),Z6733,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4680,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u29 Z1588 29),Z5305,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2517 113),Z6898,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,(R Z7531 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7770 u30 30),(R u1 Z37 1)⟩,⟨Z906,(R (R Z4882 u38 38) u102 102),Z906,Z906⟩,⟨Z2008,Z5641,Z2008,Z2008⟩,⟨Z2749,Z7088,Z2749,Z2749⟩⟩,⟨⟨Z192,(R Z4050 u78 78),Z192,Z192⟩,⟨Z1138,(R (R Z5030 u38 38) u102 102),Z1138,Z1138⟩,⟨(R u43 Z2213 43),Z6072,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R Z7299 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z384,(R (R Z4284 u38 38) u102 102),Z384,Z384⟩,⟨Z1342,(R Z5173 u78 78),Z1342,Z1342⟩,⟨Z2329,Z6779,Z2329,Z2329⟩,⟨(R Z3207 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u92 Z599 92),Z4745,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1657 92),Z5377,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2549 113),Z6932,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,(R Z7576 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,Z7798,(R u65 Z69 65)⟩,⟨(R u87 Z968 87),(R Z4912 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2055,(R (R Z5766 u38 38) u102 102),Z2055,Z2055⟩,⟨Z2789,(R Z7175 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z258,Z4108,Z258,Z258⟩,⟨(R u87 Z1191 87),(R Z5064 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2237 107),(R (R Z6458 u30 30) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1450 92),Z5209,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6820 u30 30) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R Z7453 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4766 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1779 u102 102),Z5411,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3547,(R (R Z7632 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R (R Z7842 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1018,Z4935,Z1018,Z1018⟩,⟨Z2093,(R (R Z5789 u38 38) u102 102),Z2093,Z2093⟩,⟨Z2830,(R Z7215 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z300,(R Z4156 u78 78),Z300,Z300⟩,⟨Z1219,(R Z5089 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2273 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7362 u16 16) u30 30),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z488,Z4588,Z488,Z488⟩,⟨Z1560,(R (R Z5269 u38 38) u102 102),Z1560,Z1560⟩,⟨(R u49 Z2490 49),Z6856,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R (R Z7478 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z756,Z4797,Z756,Z756⟩,⟨Z1850,(R (R Z5482 u38 38) u102 102),Z1850,Z1850⟩,⟨Z2660,Z6984,Z2660,Z2660⟩,⟨Z3615,(R Z7663 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7697 u30 30),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),Z4862,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨(R u113 Z2712 113),(R Z7053 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z178,Z3984,Z178,Z178⟩,⟨Z1102,Z4990,Z1102,Z1102⟩,⟨Z2178,Z5845,Z2178,Z2178⟩,⟨Z2867,Z7270,Z2867,Z2867⟩⟩,⟨⟨Z357,(R (R Z4224 u38 38) u102 102),Z357,Z357⟩,⟨Z1315,(R Z5153 u78 78),Z1315,Z1315⟩,⟨(R u109 Z2316 109),Z6740,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4706,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,Z5312,Z1608,Z1608⟩,⟨(R u113 Z2521 113),(R Z6908 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z7541,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7777 u30 30),(R u1 Z41 1)⟩,⟨Z922,Z4893,Z922,Z922⟩,⟨Z2021,Z5646,Z2021,Z2021⟩,⟨Z2769,(R Z7112 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z200 1),Z4060,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1142 u88 88),(R (R Z5035 u38 38) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2223 43),(R Z6261 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R Z7305 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z392,Z4346,Z392,Z392⟩,⟨(R u92 Z1347 92),(R Z5182 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2335 45),Z6786,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,(R Z7427 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u92 Z608 92),Z4750,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5382 u38 38) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),Z6938,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7597 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7806,(R u1 Z91 1)⟩,⟨Z990,(R Z4916 u78 78),Z990,Z990⟩,⟨Z2059,Z5770,Z2059,Z2059⟩,⟨(R Z2810 u23 23),(R Z7184 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z270 u38 38),Z4120,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5069 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2241 107),Z6510,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2984 124),(R (R Z7336 u16 16) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z459,Z4468,Z459,Z459⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5217,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R Z2456 u64 64),(R Z6824 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3321,(R Z7457 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4776 u38 38) u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,(R (R Z5435 u38 38) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6966,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3570,(R Z7641 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z147,Z3875,(R (R Z7850 u64 64) u128 128),Z147⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R Z2097 u102 102),(R (R Z5795 u38 38) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2834,(R Z7227 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z328,(R (R (R Z4160 u38 38) u78 78) u102 102),Z328,Z328⟩,⟨(R Z1223 u23 23),(R Z5098 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2277 107),Z6713,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),(R (R Z7368 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z500,Z4616,Z500,Z500⟩,⟨(R (R Z1569 u78 78) u93 93),Z5273,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2503 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3380,(R (R Z7488 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z773,Z4806,Z773,Z773⟩,⟨Z1863,(R (R Z5487 u38 38) u102 102),Z1863,Z1863⟩,⟨Z2664,(R Z7002 u30 30),Z2664,Z2664⟩,⟨Z3619,(R Z7667 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4867,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,(R (R Z5625 u38 38) u102 102),Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z7065 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z184,(R (R Z4020 u38 38) u102 102),Z184,Z184⟩,⟨Z1111,Z5015,Z1111,Z1111⟩,⟨Z2200,Z5862,Z2200,Z2200⟩,⟨(R Z2887 u128 128),(R (R Z7289 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z365,Z4240,Z365,Z365⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5159 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u109 Z2321 109),Z6756,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3189,Z7405,Z3189,Z3189⟩⟩,⟨⟨(R Z587 u16 16),Z4732,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5346,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2525 49),(R Z6917 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R (R Z7560 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z930,Z4899,Z930,Z930⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨Z2778,(R Z7139 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z4084,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,Z5049,Z1146,Z1146⟩,⟨(R u107 Z2227 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2965,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),Z4354,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1351,(R Z5189 u78 78),Z1351,Z1351⟩,⟨(R u109 Z2358 109),(R Z6794 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3236 u64 64),(R Z7431 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z613,(R Z4755 u78 78),Z613,Z613⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5392 u38 38) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),Z6942,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3510,(R Z7601 u30 30),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R (R Z7817 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z996,Z4921,Z996,Z996⟩,⟨Z2069,Z5777,Z2069,Z2069⟩,⟨Z2818,(R Z7190 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z276,(R Z4128 u78 78),Z276,Z276⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5078 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2246 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2988 124),(R (R Z7340 u16 16) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,(R (R Z4560 u38 38) u102 102),Z471,Z471⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5237,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6831,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3326,Z7462,Z3326,Z3326⟩⟩,⟨⟨(R Z747 u16 16),Z4782,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),Z5442,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,(R (R Z6973 u30 30) u88 88),Z2647,Z2647⟩,⟨Z3578,(R (R Z7654 u30 30) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨(R u92 Z1035 92),Z4951,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z2101 u102 102),(R (R Z5819 u38 38) u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2844,(R Z7234 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z332 87),(R Z4172 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1227,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1227,Z1227⟩,⟨(R u45 Z2300 45),Z6718,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7375 u16 16),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4628 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R (R Z5286 u38 38) u102 102),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u113 Z2508 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3392,Z7497,Z3392,Z3392⟩⟩,⟨⟨Z808,Z4811,Z808,Z808⟩,⟨Z1873,Z5495,Z1873,Z1873⟩,⟨(R u124 Z2669 124),(R Z7006 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3635,(R Z7673 u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R Z7679 u88 88),(R u1 Z8 1)⟩,⟨Z813,Z4832,Z813,Z813⟩,⟨Z1878,Z5502,Z1878,Z1878⟩,⟨(R u124 Z2674 124),(R (R Z7021 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z165,Z3885,Z165,Z165⟩,⟨(R u87 Z1072 87),Z4961,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5827 u38 38) u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z7257 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z342 87),(R Z4188 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1290,(R Z5125 u78 78),Z1290,Z1290⟩,⟨(R u45 Z2309 45),Z6726,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3108 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4648 u38 38) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,Z5298,Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R Z6892 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3418,(R Z7508 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R (R Z7729 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4878 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,(R (R Z5631 u38 38) u102 102),Z1996,Z1996⟩,⟨Z2734,Z7076,Z2734,Z2734⟩⟩,⟨⟨Z189,Z4032,Z189,Z189⟩,⟨Z1129,Z5023,Z1129,Z1129⟩,⟨Z2205,Z6000,Z2205,Z2205⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7295 u16 16) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z380,Z4274,Z380,Z380⟩,⟨(R u92 Z1337 92),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2326 109),(R Z6771 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3204,(R Z7414 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u92 Z594 92),Z4741,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5374 u38 38) u102 102),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6924 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R Z7571 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z936,(R Z4906 u78 78),Z936,Z936⟩,⟨Z2048,(R (R Z5762 u38 38) u102 102),Z2048,Z2048⟩,⟨(R Z2785 u102 102),Z7164,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z244,Z4102,Z244,Z244⟩,⟨(R u87 Z1188 87),(R Z5057 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2233 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2973 124),(R Z7327 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z429,Z4432,Z429,Z429⟩,⟨(R (R u27 Z1382 27) u28 28),Z5203,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6809 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3260 u128 128),Z7440,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4762 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1771,Z5403,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R Z6950 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3525,Z7623,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R (R Z7836 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1008,Z4931,Z1008,Z1008⟩,⟨Z2084,Z5784,Z2084,Z2084⟩,⟨(R u87 Z2823 87),(R (R Z7201 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4150 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1216,(R Z5084 u78 78),Z1216,Z1216⟩,⟨(R u107 Z2270 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,(R Z7347 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z480,Z4582,Z480,Z480⟩,⟨(R (R u29 Z1491 29) u30 30),Z5245,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R Z2484 u128 128),(R Z6850 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3353,Z7471,Z3353,Z3353⟩⟩,⟨⟨Z752,Z4793,Z752,Z752⟩,⟨Z1837,Z5477,Z1837,Z1837⟩,⟨(R Z2653 u60 60),(R Z6978 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3596,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u65 Z21 65)⟩,⟨Z823,Z4837,Z823,Z823⟩,⟨Z1882,Z5611,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z173,(R Z3978 u78 78),Z173,Z173⟩,⟨Z1098,(R (R Z4983 u38 38) u102 102),Z1098,Z1098⟩,⟨Z2168,(R (R Z5833 u38 38) u102 102),Z2168,Z2168⟩,⟨Z2863,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨(R Z1305 u93 93),(R Z5150 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2313 109),Z6734,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3137 109),(R Z7392 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4688,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1591 27),Z5306,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2518 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,(R Z7534 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7771 u30 30),(R u1 Z38 1)⟩,⟨Z908,Z4889,Z908,Z908⟩,⟨Z2017,Z5642,Z2017,Z2017⟩,⟨(R Z2757 u38 38),(R Z7098 u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z193,(R Z4052 u78 78),Z193,Z193⟩,⟨Z1139,(R (R Z5031 u38 38) u102 102),Z1139,Z1139⟩,⟨(R u43 Z2214 43),(R Z6236 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R Z7300 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z386,Z4296,Z386,Z386⟩,⟨(R u92 Z1344 92),(R Z5176 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2330 45),(R Z6781 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u128 128),(R Z7423 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z602,Z4746,Z602,Z602⟩,⟨(R u92 Z1663 92),Z5378,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2550 113),Z6933,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,Z7801,(R u65 Z70 65)⟩,⟨(R u87 Z969 87),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2056,(R (R Z5767 u38 38) u102 102),Z2056,Z2056⟩,⟨Z2792,(R (R Z7176 u16 16) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z261,Z4116,Z261,Z261⟩,⟨(R u87 Z1192 87),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2238 107),(R (R Z6460 u30 30) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2979,(R (R Z7332 u16 16) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1451 92),Z5213,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6821 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R Z7454 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4767 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1780 u102 102),Z5413,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2604 113),(R Z6959 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3550,(R (R Z7634 u30 30) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z7843,Z139⟩,⟨Z1019,Z4936,Z1019,Z1019⟩,⟨Z2094,(R (R Z5790 u38 38) u102 102),Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z7218 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z309,(R (R (R Z4157 u38 38) u78 78) u102 102),Z309,Z309⟩,⟨Z1220,(R Z5093 u78 78),Z1220,Z1220⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6688 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7364 u16 16) u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z489,(R (R Z4592 u38 38) u102 102),Z489,Z489⟩,⟨Z1563,Z5270,Z1563,Z1563⟩,⟨(R u49 Z2491 49),Z6857,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,(R (R Z7482 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z758,Z4798,Z758,Z758⟩,⟨Z1853,(R (R Z5483 u38 38) u102 102),Z1853,Z1853⟩,⟨Z2661,Z6988,Z2661,Z2661⟩,⟨Z3616,(R Z7664 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7699 u30 30),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),Z4863,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,Z5616,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z179,Z3998,Z179,Z179⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨Z2180,Z5853,Z2180,Z2180⟩,⟨Z2869,(R (R Z7271 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z359,Z4232,Z359,Z359⟩,⟨Z1316,(R Z5155 u78 78),Z1316,Z1316⟩,⟨(R u109 Z2317 109),Z6745,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7399 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z559 u91 91),Z4708,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1618 87),(R (R Z5319 u38 38) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2522,Z6909,Z2522,Z2522⟩,⟨Z3454,Z7542,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7778 u30 30),(R u1 Z42 1)⟩,⟨Z926,Z4894,Z926,Z926⟩,⟨Z2023,Z5649,Z2023,Z2023⟩,⟨Z2771,(R Z7113 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z206 1),Z4070,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u88 88),Z5042,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2224 43),(R Z6270 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z394,Z4348,Z394,Z394⟩,⟨(R u92 Z1348 92),(R Z5185 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2336 45),Z6788,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3232 u64 64),(R Z7428 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z609,(R Z4751 u78 78),Z609,Z609⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5384,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),Z6939,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7598 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R (R Z7807 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z992,(R Z4917 u78 78),Z992,Z992⟩,⟨Z2066,Z5772,Z2066,Z2066⟩,⟨Z2815,(R Z7185 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z271 u38 38),(R Z4122 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5071 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2242,(R (R Z6530 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u124 Z2985 124),(R (R Z7337 u16 16) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z460,Z4556,Z460,Z460⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5218,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R Z2457 u16 16),(R Z6826 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3322,(R Z7459 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4778,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z5437,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6967,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z149,Z3876,(R (R Z7851 u64 64) u128 128),Z149⟩,⟨(R u92 Z1029 92),Z4947,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z2098 u102 102),Z5802,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2840,(R (R Z7229 u30 30) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z329 87),(R Z4166 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1224 u23 23),(R Z5101 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6715 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3042 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z501,Z4620,Z501,Z501⟩,⟨(R (R Z1570 u78 78) u93 93),Z5275,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R Z7489 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z774,Z4807,Z774,Z774⟩,⟨Z1866,Z5488,Z1866,Z1866⟩,⟨(R u124 Z2665 124),(R Z7003 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3620,(R Z7668 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,Z7707,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4868 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1905 45),(R (R Z5626 u38 38) u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,Z4025,Z185,Z185⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨Z2201,Z5864,Z2201,Z2201⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7291 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z366,Z4246,Z366,Z366⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5163 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2322 109),Z6760,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3191,Z7406,Z3191,Z3191⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4733 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5347,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6919 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R (R Z7563 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R Z7788 u30 30),(R u65 Z62 65)⟩,⟨Z931,Z4900,Z931,Z931⟩,⟨Z2043,Z5757,Z2043,Z2043⟩,⟨(R Z2781 u102 102),(R Z7140 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4088,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),Z5050,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2228 107),(R Z6314 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2968 u60 60),(R (R Z7320 u16 16) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z403 u88 88),Z4356,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1353,(R Z5192 u78 78),Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z6798,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R Z7432 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z618,(R Z4758 u78 78),Z618,Z618⟩,⟨Z1731,(R (R Z5393 u38 38) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z6943,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,(R Z7603 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R (R Z7829 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z2080,Z5778,Z2080,Z2080⟩,⟨Z2819,Z7191,Z2819,Z2819⟩⟩,⟨⟨Z285,(R Z4132 u78 78),Z285,Z285⟩,⟨Z1212,(R Z5079 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2247 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R (R Z7341 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z472,Z4568,Z472,Z472⟩,⟨(R u92 (R Z1460 u91 91) 92),(R (R Z5239 u38 38) u102 102),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨Z2476,Z6835,Z2476,Z2476⟩,⟨Z3328,Z7463,Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),Z4783,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5465 u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u60 60),(R Z6974 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3579,(R (R Z7655 u30 30) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨(R Z1038 u88 88),Z4953,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5821 u38 38) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z334 87),(R Z4174 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,(R Z5120 u78 78),Z1254,Z1254⟩,⟨(R u45 Z2301 45),(R Z6719 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4632 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1575 29),(R (R Z5288 u38 38) u102 102),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2509 113),(R Z6885 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R (R Z7503 u30 30) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z809,Z4812,Z809,Z809⟩,⟨Z1874,Z5497,Z1874,Z1874⟩,⟨Z2670,(R Z7007 u30 30),Z2670,Z2670⟩,⟨Z3637,(R Z7674 u88 88),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R (R (R Z7681 u64 64) u88 88) u128 128),(R u1 Z18 1)⟩,⟨Z820,Z4833,Z820,Z820⟩,⟨Z1879,Z5505,Z1879,Z1879⟩,⟨Z2677,Z7023,Z2677,Z2677⟩⟩,⟨⟨Z166,Z3886,Z166,Z166⟩,⟨(R Z1093 u93 93),Z4962,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5828 u38 38) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z7260 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z343 87),Z4190,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z5126 u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u45 Z2310 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7388 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4674,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5301,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2515 113),Z6893,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7732 u64 64) u128 128),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4879 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1999,Z5634,Z1999,Z1999⟩,⟨Z2736,Z7079,Z2736,Z2736⟩⟩,⟨⟨Z190,Z4036,Z190,Z190⟩,⟨Z1130,Z5024,Z1130,Z1130⟩,⟨Z2206,(R Z6068 u30 30),Z2206,Z2206⟩,⟨(R u49 Z2902 49),(R Z7296 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z381,Z4276,Z381,Z381⟩,⟨Z1338,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1338,Z1338⟩,⟨(R u109 Z2327 109),(R Z6773 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3205 u128 128),Z7419,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z596,(R (R Z4743 u38 38) u102 102),Z596,Z596⟩,⟨(R u92 Z1652 92),Z5375,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2531 49),(R Z6928 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,(R Z7573 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),(R Z4908 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2049,(R (R Z5763 u38 38) u102 102),Z2049,Z2049⟩,⟨(R Z2786 u102 102),(R Z7173 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R u87 Z1189 87),(R Z5060 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2234 107),Z6372,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2975 124),(R Z7328 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4440 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u27 Z1383 27) u28 28),Z5204,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6810,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3261 u128 128),Z7442,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4763 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,Z5408,Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z6951,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3545,Z7628,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7837,(R u65 Z127 65)⟩,⟨(R Z1010 u28 28),Z4932,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2085,Z5785,Z2085,Z2085⟩,⟨Z2827,Z7204,Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4151 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1217,(R Z5086 u78 78),Z1217,Z1217⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6666,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2999,(R Z7349 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z483,Z4584,Z483,Z483⟩,⟨Z1556,Z5246,Z1556,Z1556⟩,⟨(R Z2485 u128 128),(R Z6851 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩,⟨⟨Z753,Z4794,Z753,Z753⟩,⟨Z1838,Z5480,Z1838,Z1838⟩,⟨(R Z2654 u60 60),(R Z6979 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3613,(R Z7660 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R (R Z7686 u64 64) u88 88) u128 128),(R u65 Z22 65)⟩,⟨(R Z824 u78 78),Z4859,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1883,Z5612,Z1883,Z1883⟩,⟨(R u49 Z2694 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z174,(R Z3980 u78 78),Z174,Z174⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨Z2175,(R (R Z5834 u38 38) u102 102),Z2175,Z2175⟩,⟨(R Z2864 u64 64),Z7266,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z354,Z4216,Z354,Z354⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5151 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2314 109),(R Z6736 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4692,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1606 87),Z5308,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2519 113),(R Z6901 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z920,Z4890,Z920,Z920⟩,⟨Z2018,Z5643,Z2018,Z2018⟩,⟨Z2762,(R (R Z7109 u30 30) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z194,Z4054,Z194,Z194⟩,⟨Z1140,(R (R Z5032 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u43 Z2216 43),(R (R Z6248 u16 16) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R Z7303 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z388,Z4318,Z388,Z388⟩,⟨(R u92 Z1345 92),(R Z5178 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2332 45),(R Z6784 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,(R (R Z7425 u30 30) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u92 Z603 92),Z4747,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5380,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6934 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7584,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R (R Z7802 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z986 u91 91),(R Z4914 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2057,Z5768,Z2057,Z2057⟩,⟨Z2795,(R (R Z7179 u16 16) u30 30),Z2795,Z2795⟩⟩,⟨⟨Z268,Z4117,Z268,Z268⟩,⟨(R u87 Z1193 87),(R Z5067 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2239 107),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2982,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),Z4452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5214 u38 38) u102 102),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6822 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3318,(R Z7455 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R Z693 u16 16),Z4771,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,Z5414,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z6962 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3563,(R Z7635 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R Z7845 u64 64) u128 128),Z141⟩,⟨(R u92 Z1023 92),Z4939,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2095,(R (R Z5791 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u87 Z2832 87),Z7223,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z321 u23 23),(R (R (R Z4158 u38 38) u78 78) u102 102),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1221,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1221,Z1221⟩,⟨(R u107 Z2275 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7365 u16 16) u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z495,Z4600,Z495,Z495⟩,⟨(R (R Z1566 u78 78) u93 93),Z5271,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2495 49),Z6858,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,Z7484,Z3375,Z3375⟩⟩,⟨⟨Z767,Z4800,Z767,Z767⟩,⟨Z1856,(R (R Z5484 u38 38) u102 102),Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R (R Z6991 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3617,(R Z7665 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7700 u30 30),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),Z4864,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,(R (R Z5617 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7057 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z180,Z4000,Z180,Z180⟩,⟨Z1107,(R (R Z5013 u38 38) u102 102),Z1107,Z1107⟩,⟨Z2195,Z5856,Z2195,Z2195⟩,⟨Z2872,Z7278,Z2872,Z2872⟩⟩,⟨⟨Z360,Z4234,Z360,Z360⟩,⟨Z1317,(R Z5156 u78 78),Z1317,Z1317⟩,⟨(R u109 Z2319 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7402 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R (R Z1621 u91 91) u93 93),Z5342,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2523 49),Z6913,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,(R (R Z7545 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z927,Z4896,Z927,Z927⟩,⟨Z2029,Z5652,Z2029,Z2029⟩,⟨Z2773,(R Z7114 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z5046,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2225 43),(R Z6272 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2952,(R Z7307 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z397,Z4350,Z397,Z397⟩,⟨(R u92 Z1349 92),(R Z5186 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2339 45),Z6790,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),(R Z7429 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4752 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5389,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z6940,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,(R Z7599 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,Z7810,(R u1 Z100 1)⟩,⟨Z993,(R Z4919 u78 78),Z993,Z993⟩,⟨Z2067,Z5774,Z2067,Z2067⟩,⟨Z2816,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z272 u38 38),(R Z4124 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5072 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2243 43),(R Z6582 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R (R Z7338 u16 16) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z463,(R (R Z4557 u38 38) u102 102),Z463,Z463⟩,⟨(R u124 (R u92 Z1457 92) 124),Z5220,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6828 u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3324,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨Z1807,Z5438,Z1807,Z1807⟩,⟨(R u113 Z2617 113),Z6969,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3574,(R (R Z7652 u30 30) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R (R Z7852 u64 64) u128 128),Z158⟩,⟨(R u92 Z1030 92),Z4948,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z2099 u102 102),(R (R Z5817 u38 38) u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2841,(R Z7230 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z330,(R Z4168 u78 78),Z330,Z330⟩,⟨(R Z1225 u23 23),(R Z5117 u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 Z2298 45),Z6716,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7371 u16 16),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z505,(R (R Z4624 u38 38) u102 102),Z505,Z505⟩,⟨(R Z1571 u78 78),Z5276,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2506 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,(R Z7492 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z775,Z4808,Z775,Z775⟩,⟨Z1867,Z5493,Z1867,Z1867⟩,⟨Z2666,(R Z7004 u30 30),Z2666,Z2666⟩,⟨Z3632,(R Z7669 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,Z7710,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4870,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1913 u38 38),(R (R Z5627 u38 38) u102 102),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2725 113),Z7068,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z186,Z4026,Z186,Z186⟩,⟨Z1126,Z5017,Z1126,Z1126⟩,⟨Z2202,Z5865,Z2202,Z2202⟩,⟨(R Z2889 u88 88),(R (R Z7292 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z369,Z4248,Z369,Z369⟩,⟨(R u92 Z1334 92),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3193,(R (R Z7410 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4734,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5348,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z7567 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z932,Z4903,Z932,Z932⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨Z2782,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4092 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1185 87),Z5052,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2229 107),(R Z6316 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2970 u60 60),(R Z7321 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u88 88),Z4366,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1358,Z5195,Z1358,Z1358⟩,⟨(R (R Z2381 u78 78) u102 102),Z6801,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3248,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R u45 Z622 45),(R Z4759 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1754 u38 38),(R (R Z5395 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2575,(R (R Z6945 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3519,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R (R Z7831 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1001,Z4924,Z1001,Z1001⟩,⟨Z2081,Z5779,Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R Z7193 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4138 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1213,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1213,Z1213⟩,⟨(R u43 Z2249 43),Z6610,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2990,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z474,Z4572,Z474,Z474⟩,⟨(R u29 Z1477 29),Z5241,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2479,(R (R Z6838 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3339,Z7466,Z3339,Z3339⟩⟩,⟨⟨(R Z749 u16 16),Z4786,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5473 u38 38) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u60 60),(R Z6975 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3589,(R (R Z7656 u30 30) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,⟨Z1042,Z4957,Z1042,Z1042⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5823 u38 38) u102 102),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2847,(R Z7239 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z335,(R Z4176 u78 78),Z335,Z335⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5121 u78 78),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2306 45),(R Z6722 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4636 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1576 29),(R (R Z5290 u38 38) u102 102),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2510 113),Z6886,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3403,(R Z7504 u88 88),Z3403,Z3403⟩⟩,⟨⟨Z810,Z4828,Z810,Z810⟩,⟨Z1875,Z5498,Z1875,Z1875⟩,⟨(R u124 Z2671 124),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3639,(R Z7675 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34657 ok34657)
