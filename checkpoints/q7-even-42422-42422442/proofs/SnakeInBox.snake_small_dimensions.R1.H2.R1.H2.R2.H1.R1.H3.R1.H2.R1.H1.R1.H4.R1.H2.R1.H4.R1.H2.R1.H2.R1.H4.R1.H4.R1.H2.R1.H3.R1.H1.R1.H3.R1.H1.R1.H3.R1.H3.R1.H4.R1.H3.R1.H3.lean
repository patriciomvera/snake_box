import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s34122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 1144026463994478622) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 107761669537806) (lf 15772246155) (lf 15772246155)) (lf 16040943823)) (node (node (lf 13490004103) (lf 109962102112286) (lf 13490004103) (lf 13490004103)) (node (lf 16040468623) (lf 950357387037261832) (lf 16040468623) (lf 16040468623)) (node (lf 114912791199944) (lf 1153049058962374692) (lf 114912791199944) (lf 114912791199944)) (lf 1693417238545760312)) (node (node (lf 10403094675) (lf 113254932398096) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 15973638254) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 9002947953457562779696) (lf 6241755165) (lf 6241755165)) (lf 3178761)) (node (node (lf 1400995) (lf 1135009369000722460) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 9002947931467330224136) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 7674728344649111994430) (lf 6912794663) (lf 6912794663)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 7527172394363048755240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713566560397) (lf 96766955749396) (lf 112713566560397) (lf 112713566560397)) (lf 1657385143260479568)) (node (node (lf 11476787339) (lf 92369916002344) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176328683662) (lf 140751649488910) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1098999269653364932) (lf 129753513033766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372081034555501134010)) (node (node (lf 117110136283283) (lf 1144016568389681168) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396149973103722518) (lf 1099008065611399276) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 876645) (lf 134152364916786) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 125906229436549) (lf 954876376337989660) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 7231862344203410636812) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047028777) (lf 1153051262549065832) (lf 7047028777) (lf 7047028777)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 138551552344080) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 918833285130879028) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 91270471270436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566579)) (node (node (lf 112711552835723) (lf 113260637044800) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959840787) (lf 1071972720797663268) (lf 3959840787) (lf 3959840787)) (node (lf 1630359) (lf 107763548586026) (lf 1630359) (lf 1630359)) (lf 1153060609606910172)) (node (node (lf 1237129) (lf 109955994861596) (lf 1237129) (lf 1237129)) (node (lf 11585104751532957843482) (lf 7231862342004387381256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 8781695115361749106744) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 22542605918217) (lf 927836086473162782) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1153022669072302092) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3473749))) (node (node (node (lf 10134610055) (lf 112163272884252) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 1144024264971190336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416623758) (lf 104464611000356) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 134705544077493)) (node (node (lf 26939175854093) (lf 94560953008144) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 1044951123838697520) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 1153022671488221232) (lf 1810643) (lf 1810643)) (lf 1153061709118619886)) (node (node (lf 10478164980977407000588) (lf 837764092583575580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 97865662087176) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 17181474884) (lf 15906709733) (lf 15906709733)) (lf 3309867)) (node (node (lf 57727649128457) (lf 1135009369000722462) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 9002947933666353479692) (lf 128107132035269) (lf 128107132035269)) (lf 130307900154029) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 1135023662652096542) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 130851414065166) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415)) (node (node (lf 110512261111941) (lf 112163272884254) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819193999) (lf 950340894631034892) (lf 12819193999) (lf 12819193999)) (node (lf 1728707) (lf 96768163708966) (lf 1728707) (lf 1728707)) (lf 8523833459)) (node (node (lf 7748434236364146507923) (lf 92363272028176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 2097363) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2072797) (lf 1153049059767681072) (lf 2072797) (lf 2072797)) (lf 3326217)) (node (node (lf 88255274414894044227608610) (lf 113254932676636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 1153049057083326472) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8781587032269226901566) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 10938974224) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 837764092986343468) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 101165002326036) (lf 130306960662733) (lf 130306960662733)) (lf 1657385142991847472)) (node (node (lf 7453250302387237781643) (lf 94568939257900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 950360686377500692) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 8560145025396877279270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065756252)) (node (node (lf 117110136283269) (lf 116553870213136) (lf 117110136283269) (lf 117110136283269)) (node (lf 466997) (lf 76974940848136) (lf 466997) (lf 466997)) (node (lf 942187) (lf 107764488110136) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 8412526037914533249156) (lf 774711497837576222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 93467883945996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542568) (lf 1153055660864077932) (lf 128108541542568) (lf 128108541542568)) (lf 3440973))) (node (node (node (lf 13221666949) (lf 92369915805724) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 1144013269854847028) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556295) (lf 8781397866791225835556) (lf 61028197556295) (lf 61028197556295)) (lf 8389566517)) (node (node (lf 918828891447050372) (lf 138546787123235) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 14161330214) (lf 102816485367955) (lf 102816485367955)) (node (lf 729173) (lf 130853293113386) (lf 729173) (lf 729173)) (lf 1720444884832075870)) (node (node (lf 1515669) (lf 138546786844700) (lf 1515669) (lf 1515669)) (node (lf 138001528610987) (lf 6494001586253917896712) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990819) (lf 1153051259327840312) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 57727649128487) (lf 837768490630152222) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166948361) (lf 127552744914956) (lf 48933166948361) (lf 48933166948361)) (lf 16846250155) (lf 3408215))) (node (node (node (lf 13356032135) (lf 116561319460892) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693907596) (lf 1144026463994478656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523155985) (lf 129753378816036) (lf 44535523155985) (lf 44535523155985)) (lf 1103514964915290292)) (node (node (lf 44533509398543) (lf 109955994845200) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 140751649767472) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728715) (lf 127555160834096) (lf 1728715) (lf 1728715)) (lf 1148555360443678910)) (node (node (lf 1279072873654419468) (lf 927836086473162780) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228341791) (lf 104462731952136) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 134154378182736) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 92919941079177) (lf 113254932676638) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747652) (lf 1153052355886694412) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104127393965) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 810740296198815784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827885064449117683724) (lf 8560226076996030562318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449976881)) (node (node (lf 1006739467) (lf 116561319460894) (lf 1006739467) (lf 1006739467)) (node (lf 16040583335) (lf 950360685840629772) (lf 16040583335) (lf 16040583335)) (node (lf 64327135043605) (lf 97867675353126) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027)) (node (node (lf 46732801187861) (lf 1135001672419213328) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325427) (lf 1044949469739245648) (lf 4228325427) (lf 4228325427)) (node (lf 778319) (lf 1153055656837546032) (lf 778319) (lf 778319)) (lf 3162383)) (node (node (lf 99517413531813) (lf 927851479636181020) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 7674485122781442850828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1153035866970128452) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 13086474256) (lf 4630618117) (lf 4630618117)) (node (lf 12550758539) (lf 927836086473326636) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 114359142055956) (lf 121509793800333) (lf 121509793800333)) (lf 13651140117478999998514)) (node (node (lf 15944059559941) (lf 102265520652346) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362477609) (lf 950350791846445092) (lf 4362477609) (lf 4362477609)) (node (lf 679959) (lf 1153049059096592422) (lf 679959) (lf 679959)) (lf 141304224768245)) (node (node (lf 2080563207) (lf 927851479636181008) (lf 2080563207) (lf 2080563207)) (node (lf 4362543157) (lf 78074452492296) (lf 4362543157) (lf 4362543157)) (node (lf 1925349) (lf 130854232637496) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 10847144904496058220550) (lf 918826688060915742) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302198343) (lf 8560081960708442816524) (lf 5302198343) (lf 5302198343)) (lf 128108407095464) (lf 3359055))) (node (node (node (lf 1006706695) (lf 98966985670684) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292621) (lf 954865381221597242) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 7674638258362913259556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329169461)) (node (node (lf 1171471) (lf 139648916504640) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 14161362986) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 761883) (lf 1153052357899960362) (lf 761883) (lf 761883)) (lf 141304358985975)) (node (node (lf 1269787) (lf 92363272028188) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 8560036922513145774088) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 129755123646526) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 31339370061861) (lf 927840484519739422) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754491495030974873608) (lf 17181016076) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 8389501029) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 139651063988252) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819243179) (lf 1135023662652096576) (lf 12819243179) (lf 12819243179)) (node (lf 5436448841) (lf 8560145024297365651492) (lf 5436448841) (lf 5436448841)) (lf 17114783975)) (node (node (lf 44533509398537) (lf 139646432673808) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716797751741530132) (lf 1062965522885083192) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1663131) (lf 17181311024) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 10551960982613777367054) (lf 837768490630152220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 129751499767816) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 134155988795496) (lf 16443547813) (lf 16443547813)) (lf 3506485)) (node (node (lf 128104984289447) (lf 918844280247222302) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044949476249731208) (lf 1153011674090078222) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1135037413930401964) (lf 3506545)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 927833887450071080) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 7231862348601457147924) (lf 114912724082885) (lf 114912724082885)) (lf 7315726417)) (node (node (lf 10403029131) (lf 138551552344094) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369638) (lf 1071933684510777356) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 134705007206597) (lf 104464745218086) (lf 134705007206597) (lf 134705007206597)) (lf 17114816747)) (node (node (lf 83418980840616371454885892) (lf 1135006070465789968) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3422871575) (lf 1098994321514725456) (lf 3422871575) (lf 3422871575)) (node (lf 2105565) (lf 107764085456946) (lf 2105565) (lf 2105565)) (lf 3375377)) (node (node (lf 125906229469349) (lf 927853678659469340) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 7231790286609372577804) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258185) (lf 9003056057440805912656) (lf 7047258185) (lf 7047258185)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 4496818192) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 17181081620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880243)) (node (node (lf 42334217805837) (lf 109955995164736) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 950363985986175012) (lf 11879686313) (lf 11879686313)) (node (lf 1728711) (lf 101166478721066) (lf 1728711) (lf 1728711)) (lf 141304224653533)) (node (node (lf 1237127) (lf 94560953024540) (lf 1237127) (lf 1237127)) (node (lf 12416614568) (lf 6493992579054663139336) (lf 12416614568) (lf 12416614568)) (node (lf 1925351) (lf 8707800052675719594040) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 1035920284480454790) (lf 837764092583575582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503843527) (lf 8707664920497642422284) (lf 15503843527) (lf 15503843527)) (lf 7449960491) (lf 3539279))) (node (node (node (lf 4765048839) (lf 10939269148) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 918844280247222336) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 101166076067876) (lf 113813078204559) (lf 113813078204559)) (lf 134706483601589)) (node (node (lf 13892706443) (lf 954875284275494988) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 14161412144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007691) (lf 7674674293757002055728) (lf 1007691) (lf 1007691)) (lf 141304358953151)) (node (node (lf 12550627475) (lf 954855485616750620) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 96766150443016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 57728185999397) (lf 102258876825630) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 1153029266142167052) (lf 128106595147973) (lf 128106595147973)) (lf 68726792233005) (lf 3228003))) (node (node (node (lf 9740205152082650513412) (lf 107214866432030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879637135) (lf 9371873843126332932172) (lf 11879637135) (lf 11879637135)) (node (lf 114912858317001) (lf 8707800041680603316260) (lf 114912858317001) (lf 114912858317001)) (lf 206715971502136)) (node (node (lf 10035389090457605734408) (lf 102258473943056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 14161674320) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820749) (lf 8707746005082144538672) (lf 6241820749) (lf 6241820749)) (lf 3293443)) (node (node (lf 352291) (lf 102258876825628) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 7231979435594699227144) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 17181802604) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 101716705222821) (lf 1144024264971190302) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 7674638246268285353998) (lf 13893214411) (lf 13893214411)) (lf 7449927759) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 954876376337989662) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 114358739402766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773452495)) (node (node (lf 110512261111943) (lf 109955995164702) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819194023) (lf 14161084424) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 1153051257985663012) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 12013707411) (lf 116553869934608) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 16375513171) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369885) (lf 1153035865627951152) (lf 8389369885) (lf 8389369885)) (lf 3211529)) (node (node (lf 1466531) (lf 1144016568389681180) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1153035862943596552) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8560172060188781084734) (lf 16040927463) (lf 16040927463)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 7822320299542938452008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871693) (lf 7674638249566820237332) (lf 130305886871693) (lf 130305886871693)) (lf 1657385143260479536)) (node (node (lf 13624270987) (lf 92363473551400) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 950349691261059092) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 130853024677926) (lf 990909030104334484) (lf 990909030104334484)) (lf 2072701)) (node (node (lf 12147925125) (lf 109955995140112) (lf 12147925125) (lf 12147925125)) (node (lf 1396149972701069334) (lf 140753327775852) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 942181) (lf 17181327410) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 6641602578041397330052) (lf 1135020364117164060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 1153011673955860492) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608430249) (lf 1153052362060709992) (lf 128108608430249) (lf 128108608430249)) (lf 3490121))) (node (node (node (lf 11074117765) (lf 139651063988240) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 927840484519837748) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 7010510435711887654948) (lf 1695823) (lf 1695823)) (lf 7852679253)) (node (node (lf 112711552835717) (lf 113262784528448) (lf 112711552835717) (lf 112711552835717)) (node (lf 7718002739) (lf 140751649669156) (lf 7718002739) (lf 7718002739)) (node (lf 2023575) (lf 114360618450986) (lf 2023575) (lf 2023575)) (lf 1139548161054703836)) (node (node (lf 1515671) (lf 112155286552604) (lf 1515671) (lf 1515671)) (node (lf 105015911276715) (lf 8560027915313891016712) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 9003056044246666379320) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 57727112241189) (lf 954857684640038942) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 104463000387596) (lf 40136939708425) (lf 40136939708425)) (lf 16846282987) (lf 3490133))) (node (node (node (lf 11208351879) (lf 113260637044764) (lf 11208351879) (lf 11208351879)) (node (lf 792728653582860428) (lf 927853678659469376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071970524325265550) (lf 107763145932836) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1135041812513980628)) (node (node (lf 44531361898509) (lf 98959536390160) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 1062965522348212272) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 104465416306736) (lf 1810635) (lf 1810635)) (lf 1153061709118619838)) (node (node (lf 1279072873654468628) (lf 94562295316508) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4362592287) (lf 101164197019656) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 127557308317776) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 57728185999369) (lf 1144016568389681182) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 1153035863212032012) (lf 114912455598217) (lf 114912455598217)) (lf 139104127590605) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 1144030862041055262) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 134149948997646) (lf 59928551661581) (lf 59928551661581)) (lf 1144045712696983758)) (node (node (lf 13490266249) (lf 113262784528414) (lf 13490266249) (lf 13490266249)) (node (lf 16040583339) (lf 950350790235832332) (lf 16040583339) (lf 16040583339)) (node (lf 1990867) (lf 7674638259462424887334) (lf 1990867) (lf 1990867)) (lf 8523833451)) (node (node (lf 1220629) (lf 927833887449874448) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 950373883335802942) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832804045) (lf 8781713125362212110384) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 116553870213148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1153055654153191432) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1153049060707205182) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 4496523280) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 9371783753541599313964) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301325) (lf 7674674278363839266836) (lf 121510062301325) (lf 121510062301325)) (lf 1657384043480219696)) (node (node (lf 1155085) (lf 94562496806956) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 14161182740) (lf 4362477613) (lf 4362477613)) (node (lf 729159) (lf 8560226090190170095654) (lf 729159) (lf 729159)) (lf 1711436586065690716)) (node (node (lf 954862087049461892) (lf 138546787123216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 7231754255613330292744) (lf 4362543145) (lf 4362543145)) (node (lf 942147) (lf 114361557975096) (lf 942147) (lf 942147)) (lf 3293461)) (node (node (lf 8412526040113556504708) (lf 810740295393411102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 6789194529629104635916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 1153055660998295662) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 107213658325020) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 900822184887844922) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 93469494558756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852564565)) (node (node (lf 112161729912970) (lf 138549404860480) (lf 112161729912970) (lf 112161729912970)) (node (lf 133603213615283) (lf 950373881725190182) (lf 133603213615283) (lf 133603213615283)) (node (lf 729161) (lf 134151828045866) (lf 729161) (lf 729161)) (lf 1720444884831944766)) (node (node (lf 12416360585) (lf 139646432690204) (lf 12416360585) (lf 12416360585)) (node (lf 102816351084699) (lf 6789149491433807593480) (lf 102816351084699) (lf 102816351084699)) (node (lf 1597603) (lf 107764890763326) (lf 1597603) (lf 1597603)) (lf 3260709)) (node (node (lf 31338833174537) (lf 98960341893150) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 129751768203276) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 138549404860444) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 954876376337989696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 130852890460196) (lf 5436465225) (lf 5436465225)) (lf 9298262528114529304756)) (node (node (lf 26939175837705) (lf 113254932381712) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 14161428530) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056403) (lf 129754184122416) (lf 2056403) (lf 2056403)) (lf 17249067261)) (node (node (lf 10551960965571011592206) (lf 954857684640038940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341883) (lf 107761266884616) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 17181573200) (lf 15906676933) (lf 15906676933)) (lf 3227955)) (node (node (lf 128104447402149) (lf 116553870213150) (lf 128104447402149) (lf 128104447402149)) (node (lf 936859236700815496) (lf 1153055654421626892) (lf 936859236700815496) (lf 936859236700815496)) (lf 1135037413930598604) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 837761893963087912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947084) (lf 9002947934765865107470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449944145)) (node (node (lf 2885787659) (lf 138546786885662) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 14161117196) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632900) (lf 101166210285606) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599019)) (node (node (lf 10182836931262867980292) (lf 837768490630152208) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3825623079) (lf 1044951125986181200) (lf 3825623079) (lf 3825623079)) (node (lf 1040479) (lf 101167015591986) (lf 1040479) (lf 1040479)) (lf 3211535)) (node (node (lf 95119098552453) (lf 954873077803057180) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 1152999579327774732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1153049061109858372) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 98966985670672) (lf 2483200005) (lf 2483200005)) (node (lf 15772115115) (lf 954857684640202796) (lf 15772115115) (lf 15772115115)) (node (lf 130305886822541) (lf 127553281785876) (lf 130305886822541) (lf 130305886822541)) (lf 16577896691)) (node (node (lf 24740957921293) (lf 107214866481210) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670225) (lf 950357388916310052) (lf 3288670225) (lf 3288670225)) (node (lf 778311) (lf 96768432144426) (lf 778311) (lf 778311)) (lf 141304224768237)) (node (node (lf 253975) (lf 927853678659469328) (lf 253975) (lf 253975)) (node (lf 3825639465) (lf 7674485120582419595272) (lf 3825639465) (lf 3825639465)) (node (lf 1990885) (lf 134152767569976) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 11342766215) (lf 954855485616750622) (lf 11342766215) (lf 11342766215)) (node (lf 13893181639) (lf 8707655913298387664908) (lf 13893181639) (lf 13893181639)) (lf 1925227) (lf 3408207))) (node (node (node (lf 2617319431) (lf 107214463729692) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577771) (lf 1135009369000771642) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 8560081973902582349860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 112434676543674628493180980)) (node (node (lf 43432789811215) (lf 139651063988288) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376486105250) (lf 950357389721616432) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 680011) (lf 97868346441776) (lf 680011) (lf 680011)) (lf 141304358985967)) (node (node (lf 2080612379) (lf 900812289282998300) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998078618) (lf 8781397851398063046664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 130854635290686) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 26940786647049) (lf 954862082686615582) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 7674701295563557027852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389501005) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 98966985670686) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879669903) (lf 1144030862041055296) (lf 11879669903) (lf 11879669903)) (node (lf 44535388905489) (lf 7674728330355460833316) (lf 44535388905489) (lf 44535388905489)) (lf 139654554599654)) (node (node (lf 10035389073414974177288) (lf 92361661333520) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716797751741415444) (lf 14161526846) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2056347) (lf 7674701315354766327856) (lf 2056347) (lf 2056347)) (lf 3227907)) (node (node (lf 86441664369572064459407374) (lf 98960341893148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17047216314) (lf 130851011411976) (lf 17047216314) (lf 17047216314)) (node (lf 15369543845) (lf 17181769832) (lf 15369543845) (lf 15369543845)) (lf 3359031)) (node (node (lf 101716168335497) (lf 927851479636181022) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 91268994875406) (lf 1663051) (lf 1663051)) (lf 1135037413527748780) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 954855485616947240) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323595) (lf 7674584206371291693076) (lf 130306155323595) (lf 130306155323595)) (lf 7315726385)) (node (node (lf 11476770955) (lf 139648916504606) (lf 11476770955) (lf 11476770955)) (node (lf 1071953479747289230) (lf 1098994316951322636) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 121510330671253) (lf 107763280150566) (lf 121510330671253) (lf 121510330671253)) (lf 17114816699)) (node (node (lf 10182981059645553156100) (lf 1144013269854748688) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1396149973103820838) (lf 1062977069569114216) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2105553) (lf 114361155321906) (lf 2105553) (lf 2105553)) (lf 3408145)) (node (node (lf 99517413499013) (lf 954875276826345500) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 7674512144379207122956) (lf 117111478853765) (lf 117111478853765)) (node (lf 860233) (lf 8781713142954398154832) (lf 860233) (lf 860233)) (lf 3375433))) (node (node (node (lf 10000343173) (lf 13086752784) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 9002947938064399990804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846315699)) (node (node (lf 80999653353768227677749252) (lf 109964249595968) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879678120) (lf 950373881590972452) (lf 11879678120) (lf 11879678120)) (node (lf 2023635) (lf 7674674290458467172394) (lf 2023635) (lf 2023635)) (lf 9445872513900345131228)) (node (node (lf 1237141) (lf 98959536406556) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 6789140484234552836104) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 8781587028970692018232) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 1384489) (lf 94562295316510) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 101164465455116) (lf 13893165191) (lf 13893165191)) (lf 16040960235) (lf 3375445))) (node (node (node (lf 9597689991) (lf 13086752796) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 927851479636181056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 7674674287159932289060) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104664461525)) (node (node (lf 13892706439) (lf 1135019269370642508) (lf 13892706439) (lf 13892706439)) (node (lf 1482805) (lf 11811938352) (lf 1482805) (lf 1482805)) (node (lf 614427) (lf 8560118009296671146032) (lf 614427) (lf 614427)) (lf 141304358887615)) (node (node (lf 12550627467) (lf 1134999473395925020) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 7231916385199915925512) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549)) (lf 3195179)) (node (node (lf 57727112224777) (lf 900822184887795742) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 8560226075896518934540) (lf 110514274869385) (lf 110514274869385)) (lf 110016824868412175078228012) (lf 3260771))) (node (node (node (lf 9740205152083120300038) (lf 10939269150) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040468647) (lf 950340894362599432) (lf 16040468647) (lf 16040468647)) (node (lf 14027448525) (lf 1153035864822644772) (lf 14027448525) (lf 14027448525)) (lf 206715971371064)) (node (node (lf 1204243) (lf 4295213072) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 15570108499) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 8560226095687728234544) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 417827) (lf 900822184887795740) (lf 417827) (lf 417827)) (node (lf 175926223028272) (lf 7674701293364533772296) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274535) (lf 134156391448686) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 97318121808009) (lf 927853678659469342) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 101164599672846) (lf 15772262603) (lf 15772262603)) (lf 8523735119) (lf 3375481))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222793) (lf 1135020364117164062) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679437) (lf 127552879132686) (lf 1679437) (lf 1679437)) (lf 17114718439)) (node (node (lf 11342520453) (lf 109964249595934) (lf 11342520453) (lf 11342520453)) (node (lf 11476983951) (lf 1062965519663857672) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 93469628776486) (lf 942163) (lf 942163)) (lf 8523849851)) (node (node (lf 12013723795) (lf 138546786844688) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 16376291444) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810645) (lf 8707908134668730171440) (lf 1810645) (lf 1810645)) (lf 3227913)) (node (node (lf 1351717) (lf 109955995140124) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 8707908112678497615880) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 8560226103384309628990) (lf 16577798375) (lf 16577798375)) (lf 3440961))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 9298059825442386935848) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 97866467393556) (lf 130306155323589) (lf 130306155323589)) (lf 13577299093589848621104)) (node (node (lf 11476885643) (lf 107213658521640) (lf 11476885643) (lf 11476885643)) (node (lf 26941055115281) (lf 950350790772703252) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098999269653364884) (lf 134151559610406) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14020088513050675347548)) (node (node (lf 14295408773) (lf 112155286831120) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 5239505895649074839560) (lf 1515577) (lf 1515577)) (node (lf 827459) (lf 1153049059901898802) (lf 827459) (lf 827459)) (lf 3178773)) (node (node (lf 8412526040113757855906) (lf 1144027563506122780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172896167502018) (lf 91268860657676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474212521) (lf 1153055660595642472) (lf 128108474212521) (lf 128108474212521)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 10938990620) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 954862082686713908) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806795) (lf 7674593222366639472676) (lf 61028331806795) (lf 61028331806795)) (lf 8389566565)) (node (node (lf 94567463469188) (lf 116559171977280) (lf 94567463469188) (lf 94567463469188)) (node (lf 63225878437907) (lf 950356289538883622) (lf 63225878437907) (lf 63225878437907)) (node (lf 135254024700054) (lf 127554758180906) (lf 135254024700054) (lf 135254024700054)) (lf 1153060609204256988)) (node (node (lf 12416376969) (lf 113254932398108) (lf 12416376969) (lf 12416376969)) (node (lf 105015911276699) (lf 8781388844198808289288) (lf 105015911276699) (lf 105015911276699)) (node (lf 1925283) (lf 1153049060304551992) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 31339370061863) (lf 1135001672419213342) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 107761535320076) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3539285))) (node (node (node (lf 13355835527) (lf 113262784528412) (lf 13355835527) (lf 13355835527)) (node (lf 1062946280693907620) (lf 954875276826345536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 114360215797796) (lf 1712209) (lf 1712209)) (lf 1135041812513980596)) (node (node (lf 26939175854089) (lf 102258473926672) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 1071972721602969648) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 107763951239216) (lf 2056413) (lf 2056413)) (lf 1153061709118554302)) (node (node (lf 1279072873654468620) (lf 900814488306286620) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8523358271) (lf 8560117987306438590472) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 129756331606096) (lf 15638241477) (lf 15638241477)) (lf 3178801)) (node (node (lf 97318121824421) (lf 109955995140126) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 1153049057351761932) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 1144052852273938462) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 17181032462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976937)) (node (node (lf 900812293645844612) (lf 116559171977246) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040419471) (lf 950356287794053132) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 8560081975002093977638) (lf 1728659) (lf 1728659)) (lf 8523833403)) (node (node (lf 46731190509587) (lf 837764092583575568) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 1062965523287736382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353237) (lf 1153051258790969392) (lf 16980353237) (lf 16980353237)) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 138546787123228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 6493893502061884063756) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 8560226106682844512324) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 13086457872) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 900814488306450476) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 104463537258516) (lf 130306155323533) (lf 130306155323533)) (lf 1990771)) (node (node (lf 15944059559947) (lf 107213926957100) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288702993) (lf 950363984912433172) (lf 3288702993) (lf 3288702993)) (node (lf 729111) (lf 8707908129171172032550) (lf 729111) (lf 729111)) (lf 14020088513050675347548)) (node (node (lf 1237015) (lf 139646432968720) (lf 1237015) (lf 1237015)) (node (lf 532537) (lf 1152998479547695112) (lf 532537) (lf 532537)) (node (lf 106994141370981130044981282) (lf 127555697705016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 1368103) (lf 837761893560287262) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 96766418878476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1049465172316979368) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 94568939094044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 918836583665762362) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 6789194542823244169252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852433461)) (node (node (lf 918828891447050372) (lf 138546787147840) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133602810945683) (lf 1044951123167608870) (lf 133602810945683) (lf 133602810945683)) (node (lf 761931) (lf 17181261866) (lf 761931) (lf 761931)) (lf 1720444884026638398)) (node (node (lf 1515657) (lf 774711497837576220) (lf 1515657) (lf 1515657)) (node (lf 138001260109995) (lf 91268592222216) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 114361960628286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 57728185999399) (lf 900818886352863262) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 130851279847436) (lf 57729796874249) (lf 57729796874249)) (lf 9224444023324234301610) (lf 3490135))) (node (node (node (lf 1122313) (lf 138551552344092) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1135020364117164096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523123217) (lf 134151425392676) (lf 44535523123217) (lf 44535523123217)) (lf 1135041811574325428)) (node (node (lf 44531361882121) (lf 116553869918224) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 1071972721737187378) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728667) (lf 130853695766576) (lf 1728667) (lf 1728667)) (lf 17249059068)) (node (node (lf 10551960982613777399830) (lf 1135001672419213340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 114358336749576) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 129757942218856) (lf 15906676901) (lf 15906676901)) (lf 3277107)) (node (node (lf 101716705222823) (lf 138546787123230) (lf 101716705222823) (lf 101716705222823)) (node (lf 1044945627757707400) (lf 81373390077966) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1135037413930598572) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 900812289283194920) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939107644646129676) (lf 1153055654555844622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449944113)) (node (node (lf 2885804043) (lf 138549404860446) (lf 2885804043) (lf 2885804043)) (node (lf 16040583311) (lf 950373879980359692) (lf 16040583311) (lf 16040583311)) (node (lf 102762089264516544363790356) (lf 7674674288259443916838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980598971)) (node (node (lf 10182981046450943836164) (lf 98960341893136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228325415) (lf 1062965524495695952) (lf 4228325415) (lf 4228325415)) (node (lf 778271) (lf 7674674294856513683506) (lf 778271) (lf 778271)) (lf 3244303)) (node (node (lf 125905692598437) (lf 1135017065582231580) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 8707908152260916215888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 107214463729680) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 1135001672419377196) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 129752305074196) (lf 130306960629901) (lf 130306960629901)) (lf 16846332147)) (node (node (lf 42333143965709) (lf 109955995140131) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362477585) (lf 950360687451242532) (lf 4362477585) (lf 4362477585)) (node (lf 581655) (lf 1153018273038991402) (lf 581655) (lf 581655)) (lf 139105067245805)) (node (node (lf 188423) (lf 1144052852273938448) (lf 188423) (lf 188423)) (node (lf 4362543145) (lf 81372987424776) (lf 4362543145) (lf 4362543145)) (node (lf 1876163) (lf 17181376568) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 15503532199) (lf 1134999473395925022) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 1153018271025725452) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 3440975))) (node (node (node (lf 4764803079) (lf 102265520603164) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 1144016568389730362) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 97867541135396) (lf 114912858300615) (lf 114912858300615)) (lf 139104664576213)) (node (node (lf 9961376916589078724614) (lf 954873085252239432) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1089970077883973778) (lf 950360688256548912) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007699) (lf 101166881374256) (lf 1007699) (lf 1007699)) (lf 141304358985919)) (node (node (lf 3959660571) (lf 918826688060915740) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 93467615510536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 134153170223166) (lf 7852630117) (lf 7852630117)) (lf 3227943)) (node (node (lf 57727649128485) (lf 1135006070465789982) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 8707718963693170966540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8389500973) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 98960543219742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468651) (lf 1144052852273938496) (lf 16040468651) (lf 16040468651)) (node (lf 5436448785) (lf 1153029267752779812) (lf 5436448785) (lf 5436448785)) (lf 7852597305)) (node (node (lf 10035389090457605750796) (lf 94560953024528) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 14161576004) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867216195738) (lf 7674728336952530599984) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3252619)) (node (node (lf 303139) (lf 1135006070465789980) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 134149546344456) (lf 35738356228145) (lf 35738356228145)) (node (lf 9003074085041038983332) (lf 130857722298476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424567)) (node (node (lf 128105521160359) (lf 954873077803057182) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302231115) (lf 93468018163726) (lf 5302231115) (lf 5302231115)) (lf 1957999) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 1134999473396121640) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912724082829) (lf 91269397528596) (lf 114912724082829) (lf 114912724082829)) (lf 7315529777)) (node (node (lf 13624254603) (lf 139651063988254) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176731369614) (lf 950349690858405902) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134705007206549) (lf 114360350015526) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707)) (node (node (lf 12147925139) (lf 102258876825616) (lf 12147925139) (lf 12147925139)) (node (lf 1396149973103820822) (lf 1099005866588143720) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 17181671632) (lf 127555295051826) (lf 17181671632) (lf 17181671632)) (lf 3440913)) (node (node (lf 125906229502117) (lf 1135019264605519900) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1153002877862707212) (lf 125907571875973) (lf 125907571875973)) (node (lf 860201) (lf 9003074071839315427408) (lf 860201) (lf 860201)) (lf 3408201))) (node (node (node (lf 11074084997) (lf 109964249595920) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 837768491032854580) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 6494001601647080685604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9224480056519836713138)) (node (node (lf 81000833945388945089052676) (lf 112161125400640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1044951123033391140) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 1153022671085568042) (lf 1728663) (lf 1728663)) (lf 1153060609606975724)) (node (node (lf 10134659209) (lf 102258473943068) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115755) (lf 90169080578056) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892547) (lf 9002947957855609290808) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 26940786663461) (lf 900814488306286622) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777927) (lf 7674674273965792755724) (lf 15503777927) (lf 15503777927)) (lf 16846266603) (lf 3391829))) (node (node (node (lf 11208302727) (lf 109962102112284) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 954873077803057216) (lf 130304007577765) (lf 130304007577765)) (node (lf 936862535504150670) (lf 8560118002699601379364) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104664461493)) (node (node (lf 113259295359110) (lf 2013495312) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339638579237) (lf 950367285326413872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007643) (lf 8707691961886615994416) (lf 1007643) (lf 1007643)) (lf 140204578889967)) (node (node (lf 102264984453258) (lf 1144006672784883740) (lf 102264984453258) (lf 102264984453258)) (node (lf 4362592315) (lf 7674638242969750470664) (lf 4362592315) (lf 4362592315)) (node (lf 7852564517) (lf 129755526299716) (lf 7852564517) (lf 7852564517)) (lf 3244331)) (node (node (lf 31339370061833) (lf 918836583665713182) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455614601) (lf 8707800028486463782924) (lf 114912455614601) (lf 114912455614601)) (lf 139104127639757) (lf 3309923))) (node (node (node (lf 9740205152083120300036) (lf 13086752798) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819243151) (lf 950350789967396872) (lf 12819243151) (lf 12819243151)) (node (lf 14027448521) (lf 8707908128071660404772) (lf 14027448521) (lf 14027448521)) (lf 1693417238545760312)) (node (node (lf 3422724115) (lf 109955994861584) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 15570985064) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820701) (lf 8707800048277673082928) (lf 6241820701) (lf 6241820701)) (lf 3326211)) (node (node (lf 1351843) (lf 918836583665713180) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 8560145008904202862600) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449927751) (lf 17181818990) (lf 7449927751) (lf 7449927751)) (lf 3506491)) (node (node (lf 128104984289445) (lf 954875276826345502) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 7674674275065304383502) (lf 13758980235) (lf 13758980235)) (lf 140203773485263) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 1144027563506122782) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 129751902421006) (lf 59928820162629) (lf 59928820162629)) (lf 16040911055)) (node (node (lf 13490004101) (lf 112161125400606) (lf 13490004101) (lf 13490004101)) (node (lf 16040419495) (lf 140751649439752) (lf 16040419495) (lf 16040419495)) (node (lf 1745107) (lf 6789194543922755797030) (lf 1745107) (lf 1745107)) (lf 8389615675)) (node (node (lf 12013756563) (lf 139646432690192) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 16375513183) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810637) (lf 8781695110963702595632) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 112155286831132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 8781695088973470040072) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8707800055974254477374) (lf 15638257863) (lf 15638257863)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 810742495222071340) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 7674647256766074994708) (lf 114912724033677) (lf 114912724033677)) (lf 1657385143260282928)) (node (node (lf 13624500363) (lf 94562295316515) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 950356288330924052) (lf 3288703017) (lf 3288703017)) (node (lf 1098995421161226388) (lf 17181229094) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1711436586065756268)) (node (node (lf 14295670933) (lf 113254932676624) (lf 14295670933) (lf 14295670933)) (node (lf 4362543157) (lf 6493884492663606050824) (lf 4362543157) (lf 4362543157)) (node (lf 876647) (lf 104465953177656) (lf 876647) (lf 876647)) (lf 3227925)) (node (node (lf 8412490009117514285188) (lf 1144052852273938460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 1153012773467504652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542600) (lf 1153052362329145452) (lf 128108541542600) (lf 128108541542600)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 13086474268) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1135006070465888308) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 8560036937906308562980) (lf 61028331806735) (lf 61028331806735)) (lf 8389566549)) (node (node (lf 112159649513604) (lf 116561319460928) (lf 112159649513604) (lf 112159649513604)) (node (lf 92487031319405306755432466) (lf 950357389050527782) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385289) (lf 129753781469226) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 1220745) (lf 116553869934620) (lf 1220745) (lf 1220745)) (node (lf 105015911211163) (lf 1153011673687425032) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990851) (lf 8781713129760258621496) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 26940786663433) (lf 1144008871808172062) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 114358605185036) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787) (lf 3359063))) (node (node (node (lf 11208417415) (lf 116559171977244) (lf 11208417415) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 1135019264605519936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 127554355527716) (lf 5436465229) (lf 5436465229)) (lf 1135041812513849524)) (node (node (lf 44531361898505) (lf 4295196688) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 1098994319367241776) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 114361021104176) (lf 1810587) (lf 1810587)) (lf 1153061708850118846)) (node (node (lf 10478164980977407000588) (lf 918828887084204060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 1153022668803866632) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 130855843250256) (lf 15638241445) (lf 15638241445)) (lf 3211569)) (node (node (lf 101716168335525) (lf 112155286831134) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 1153051256375050252) (lf 128107132035209) (lf 128107132035209)) (lf 130307497500845) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 774711499179786280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344237589254090412032012) (lf 7674728318260832927758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449976913)) (node (node (lf 1138699) (lf 116553870237726) (lf 1138699) (lf 1138699)) (node (lf 12819161231) (lf 950357387305697292) (lf 12819161231) (lf 12819161231)) (node (lf 1744981) (lf 8707655927592038826022) (lf 1744981) (lf 1744981)) (lf 17114833147)) (node (node (lf 46731190509573) (lf 94562295316496) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296204436) (lf 1071972722542493758) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980353229) (lf 1153052358302613552) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 88255274414894044026257412) (lf 139646432968732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 78074720927756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 8707800059272789360708) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 10938990608) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498123) (lf 918828887084367916) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306960629957) (lf 107762072190996) (lf 130306960629957) (lf 130306960629957)) (lf 7852679219)) (node (node (lf 24740152582155) (lf 98966985769012) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737416572945) (lf 1062965520469164052) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 8781695105466144456742) (lf 680007) (lf 680007)) (lf 1711436585663037532)) (node (node (lf 2080563219) (lf 918844280247222288) (lf 2080563219) (lf 2080563219)) (node (lf 466985) (lf 6493893499862860808200) (lf 466985) (lf 466985)) (node (lf 1892581) (lf 129754720993336) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 2751782919) (lf 92363272028190) (lf 2751782919) (lf 2751782919)) (node (lf 1630279) (lf 7674638245168773726220) (lf 1630279) (lf 1630279)) (lf 128108541313192) (lf 3539277))) (node (node (node (lf 1105927) (lf 107213926793244) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 927843783054721082) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 96768029491236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329300565)) (node (node (lf 112161729912964) (lf 138551552344128) (lf 112161729912964) (lf 112161729912964)) (node (lf 133603213598867) (lf 140751649685542) (lf 133603213598867) (lf 133603213598867)) (node (lf 1007709) (lf 1153035865225297962) (lf 1007709) (lf 1007709)) (lf 14093884496544365527102)) (node (node (lf 101165137297544) (lf 837761893560287260) (lf 101165137297544) (lf 101165137297544)) (node (lf 855786745484361882) (lf 7010510420318724866056) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 127556100358206) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 57727112241161) (lf 918833285130780702) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 134149814779916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1941613) (lf 3359067))) (node (node (node (lf 40134925950983) (lf 139648916504604) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879669927) (lf 1144027563506122816) (lf 11879669927) (lf 11879669927)) (node (lf 5436465169) (lf 17181212708) (lf 5436465169) (lf 5436465169)) (lf 17114783987)) (node (node (lf 44533509398541) (lf 138546786828304) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 14161477688) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 134152230699056) (lf 2056395) (lf 2056395)) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 1144008871808172060) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 127552476479496) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 130857453863016) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 97318121824393) (lf 139646432968734) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044949476249747592) (lf 90169483231246) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1067481769849749676) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 918826688061112360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114897932) (lf 90169885884436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449747505)) (node (node (lf 9597722763) (lf 138546787147806) (lf 9597722763) (lf 9597722763)) (node (lf 855780697633505422) (lf 1044951121422778380) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632852) (lf 8560118003799113007142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816755)) (node (node (lf 10182981059645083369476) (lf 918833285130780688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228276263) (lf 1071972723750453328) (lf 4228276263) (lf 4228276263)) (node (lf 1810641) (lf 104465550524466) (lf 1810641) (lf 1810641)) (lf 3293455)) (node (node (lf 99517145063557) (lf 1144024264971190300) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 81373255860236) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8781695128555888640080) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 10939269136) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1144008871808335916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 134150351650836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662515)) (node (node (lf 42334217707533) (lf 109962102112320) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215908654132547092496) (lf 14161313828) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12617996333166321254422) (lf 97867943788586) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 141304224719085)) (node (node (lf 1237139) (lf 92361661333532) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 6125057697579801018376) (lf 12416622761) (lf 12416622761)) (node (lf 1876131) (lf 8560226100085774745656) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 15503515783) (lf 1144006672784883742) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 97865930522636) (lf 13490512007) (lf 13490512007)) (lf 7315742763) (lf 3457359))) (node (node (node (lf 2617368583) (lf 107214866432028) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 9298113878533520130106) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717255) (lf 7674647265562168016932) (lf 131405532717255) (lf 131405532717255)) (lf 139104664576181)) (node (node (lf 9961593089371192508422) (lf 1135017070347386952) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929061900174174208146) (lf 11811840048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679963) (lf 7010591507102250238000) (lf 679963) (lf 679963)) (lf 141304358953199)) (node (node (lf 3959676955) (lf 927833887449874460) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 6789194527430081380360) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693637) (lf 17181425726) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 31338833158153) (lf 1144013269854748702) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 7674728317161321299980) (lf 114912455614661) (lf 114912455614661)) (lf 7315497005) (lf 3195235))) (node (node (node (lf 79791760605864921497911300) (lf 107214463729694) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243175) (lf 7600977402648716738632) (lf 12819243175) (lf 12819243175)) (node (lf 5436416017) (lf 8560226089090658467876) (lf 5436416017) (lf 5436416017)) (lf 206715971502168)) (node (node (lf 10035389090457605750792) (lf 98959536406544) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025331) (lf 13959323728) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 8560172052492199690288) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 319523) (lf 1144013269854748700) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 17180983304) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 134156257230956) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 128104447402121) (lf 1135017065582231582) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 96766553096206) (lf 5302214667) (lf 5302214667)) (lf 7449960527) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 1144006672785080360) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871749) (lf 93468420816916) (lf 130305886871749) (lf 130305886871749)) (lf 7047094321)) (node (node (lf 10403045515) (lf 92363272028195) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731336846) (lf 14161133582) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134704470204565) (lf 127554489745446) (lf 134704470204565) (lf 134704470204565)) (lf 16846250171)) (node (node (lf 14295408787) (lf 918836583665713168) (lf 14295408787) (lf 14295408787)) (node (lf 1396146674166186006) (lf 1071986467847127148) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 843877) (lf 129754318340146) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 125905692565637) (lf 1144026463994478620) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 90169349013516) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047028777) (lf 8781713156148537688168) (lf 7047028777) (lf 7047028777)) (lf 3424585))) (node (node (node (lf 13221568645) (lf 112163272884240) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 900818886352961588) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 6789149506826970382372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 81000834017446539126980612) (lf 112163272884288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1062965521542905892) (lf 3959857203) (lf 3959857203)) (node (lf 2023623) (lf 104465013653546) (lf 2023623) (lf 2023623)) (lf 1153060609606975708)) (node (node (lf 12416376981) (lf 4295213084) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957909018) (lf 7010501413119470108680) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 8707908139066776682552) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 31338833174565) (lf 918828887084204062) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 8560117989505461846028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726091) (lf 3424597))) (node (node (node (lf 13355786375) (lf 109964249595932) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 1135017065582231616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656526) (lf 1153022670682914852) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 139104664330421)) (node (node (lf 9346855575561) (lf 92361661317136) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 950373882396278832) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608356753915930) (lf 9002839867066505691184) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204578824383)) (node (node (lf 1279038238836817932) (lf 810742494416699420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 8560081958509419560968) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 130855037943876) (lf 6778560549) (lf 6778560549)) (lf 3260715)) (node (node (lf 57728186064937) (lf 954865381221548062) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147913) (lf 8781587004781436207116) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639725) (lf 3342691))) (node (node (node (lf 11342520455) (lf 109955994902558) (lf 11342520455) (lf 11342520455)) (node (lf 16040583345) (lf 950356287525617672) (lf 16040583345) (lf 16040583345)) (node (lf 14027432137) (lf 8781695104366632828964) (lf 14027432137) (lf 14027432137)) (lf 206715166064696)) (node (node (lf 10134659219) (lf 112155286552592) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 15839420524) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369933) (lf 8781587024572645507120) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 1368227) (lf 927843783054671900) (lf 1368227) (lf 1368227)) (node (lf 175926222979120) (lf 8560226073697495678984) (lf 175926222979120) (lf 175926222979120)) (node (lf 7449927719) (lf 17181868148) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 101716168319113) (lf 1135019264605519902) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 104463134605326) (lf 13893197963) (lf 13893197963)) (lf 17114718443) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p34122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20443fe4f378e6a1f5440b4f238d0a120c26486471e453cd63438f338c921aa26e6cdcd02d93cc627284e706a53cbe2418647092d3cb60b68f2b9d2e0df2794ce9506f53c9e08581629e4b02d40b24f23892e1ef43e188110faa1ff440f88170cee1b2430686a49e4337cc3fe477b90221dea3b9c81d0ee53c7e2ff8eac9e3b20743e384b69d5b19bc338854c9d330d8c74c8eac9e370af418e4f1989ba3ae278bc63f0cf51e2e3c6878a9e2b208c3dbc7ef0f6d3c4e3048dd8941f1a3c37149a98cbe143435f494d941e0cb44d4894c9e231e14787c2b506fd3bde28a836f1ded36f61948dbc9e1b0cb474d4efd8a263bf2785c35d06f13c2609384a49e0f132c2cd867e9e0b122c27a4f038b1216aa780cdb100413bfe34886be9dfb0dac3654ef78d0a3bdc6d94efb903a206c75d49a99d3626a2739c4871ce51d0e3c687429df31cf418e877590021dd26d4c5d31b513b0e40e8ec29def372c75c4ef59022203c3554ef38d1a3bb2778c5090d2a1afa777ce9902d93bb61b28eb79d6e3aea74ace9510353bae3c083769dd31a6434b854c9dcf122c34b863c9dcb207439c8dc09dc7121c28584a49dc334ac1748c649dbf121c25244a1872a1282756c1331d593b762b085ec9db7121c2504ed98b763a0a76bc10305a13b560aa81629da7142435f4ed18e7220743c0837a9d9f15842d54ecd8bea18a2765cd2318de30e416e81491a693b262ff86050a993a8e2418ea29d8f1a1c3544ec5857e345a761c51310361b2a760c2bf06a13afe40e881a9d7b1a1475dc51306ca1b2a75cc51306de1b2a75bc81b103a1e041bc4eb582ae1a1c759c51502660afc1b4833f0ef6204439d816c9d630ecc1f74eaf9022203a756c51506be055c0b64eab90261efc24b479d8f7a20443ce47bf90021efa754c80f1022207a753c5130d0a3a4c4078811103e1b2a752c3710dc53a8e24b87bf10021cc40b14ea18b061b8274fc63f0d511d063ea87409d3b20443974e9b86c6370474cc3791d2f1ce474ac81d0f013a4e34286a88803056c20084f4831700dc0c54e918a160e542514e8f87fe376a3a8c0770ea220243804e8d8b2616442624e5382fe164c7294e8b84521532744c09b01893a1e3b487449d0b162472e4e598aca3962741c5610bdd3a062e0809b04b208da067c0a509e9032e0658009019d397e0c186391cbe06e273fc5610b1207c42d44e7d8b0a18e436c86729cef060c73b4e7b8ade19923adc5b91ce9147e02b81750eb606c428f8527031239bc73a475b82ea1d443a9880910161d143ad81890a4239d273cc061098939de08182fd1c5939d604a821e9ce714142524e718702102c1c94e6f8eb21d123cbc7d30f2d39b671f87449cd714cc2a085ee9cd3108c21a84f49ccf0ed41f74e65886213d22edc5b70bb5398e1db80209cc30e0424883909cbf004c16c4daf830636ba05dc09101c202ea72ec5610b51396e024849f025539666ff85aa9caf158c2d44e5585b60ce2729c069037137d60248df49ca316ec2f64e4f82b60564010470b90161c2a726c6010a991bbe3778004856f038415b4e4b82b20d4a378c6f1000939262b685ec875b0e1421983ac9c8f0e042ad849107251fde217841f09e91da640487688df713bc21e41198ca60464362c6fb0fed1af635e84e50d89391603284c49c870e141d64e4180d213123ecc17d0fb138fe40487509c7b05f4025857303511d562c185a88deb1bd43aa47df9c7a16dc3b186ff8a5a1bfc3ef4e3d8b6e087271dc5eb1c7316f42df84f49c6f18dc3324e358ea61db6405875a8def1bdc3b64e33870a012c2b983a88e570e14025857307551bee37d872a8eb320243ac4e318b8217ba220c04f037110ee22084e3087538be1fe843c8e1f1f4c38747938ff21e4a716c63705ad38ae0be804b0ae6069a3a4c7f90e9138a62ac8033031d389e2e580a7046d1f662b8863705ae002c0d545f38dea1f6429645f18be214c42f94e2582f2015c0d84e238e32388640e87389c3f15942d34e1d8ad61aea53bc4b70e7a20043e549318c6e0bec334492f926211dc238892e926329dc4978467126129de23a846f14ed24be499846b125d386e63382ef18653866029857b0361385e05384f49c2b18dc2b186629c27028c27a4e118cfe383e1be8e0d8ffe20043c24e0b90061e863f787a08b63166c4e645af8b6214bc2d74e09890e1312703c1c9037a2d0a702c47b1c070fe422e4e01813609440624dff87b213126fecadd098937ee2e2860a9bf30d5c6fbc69f0d3a15326fac385093e15bc1d645c58b8a170c27a4df390221ef26f8c4fd092a37be0b08ded8f7e20043984deb87ea103a6f4c3ff08c5379e19b8127029d37961d983f908f211726f1c22505720a726f0c695044a0d526efc47d1bbb0ecc2304ddb876611f422e4dd98d361b926ebc47f1bab141c28e4dd38d2a1b0a6e8cb4916ae07345af4dcf8a2a055c346816f1b9b1b2c6e5c7410faa20921a8c155067d0d3e1a884f3069d37262b185a69b8f0cc41bc4dc58bba178c2a64dc3856a11d405a80f49b8314540a98db89b7f177c2f2854c9b7b0afc18e4dbb897e022c1f642f1857e0bc26dcc3631b6536de309860f1ad936d619b814e9b6704cc0b64db18132027427a4daf82060b525a0c17503152cae5a0802f00522caa5a0cba1004a2d026d6c041018d) (ReplayFast.packedGroup 6 0x1f3c26f47cb8fa2137a25bc7cb096d1f263e684b68dfb1f2425b40058dfa0012379c6f300093d2634681571e913f36099816d8a2a05b27e5c2f70c6e3f2608282d48943142c25046cd8a261b326dcc5151b713b5e0c18ed69cbf164472f4e47806a391a3adc1790eb524c62b889309c5b060c71647d985f61f620d5c17d035506a60be81a8874b0e141d243ab870a0eaa31ec48b0c7904262468108834b05f40d241a782fa069a0d1c17d034506e60bf81b88953121c25444a3890e128a253c487094d100e1c48402874f0e141d34fc7813236b21d4c38507510efe1c383be846f060411b42d783060b5a16cc18305b10b560c182d485a3060c16842d383060b4a773c66f1dcd3a060c08e809c4f06047134fc582d6136c2264fc387f210f27e0c6b708753efe2b186631f7b14ec2d44ea18ce23a827ddc3b309893ee617682ef18b13ede3bd873a9f6b0e2c1f54f3f9dee28da40dc5cf08751946328881a8e731ce440e8f3e9f670acc3144fb18a063b527d1c0ab0871203e328880e9d57054c77b4ea5902e1eb63ea87ac9037120c281881a9d231f0c40b4bb38ace16aa40dc6a902223aaa3e3c69b1d4919f6252894d121e0aec159867d1466121c28287c710363a442508395028e11fc5d8c3f107d6158c2c385a89037243c51a8a2f0be2032c2e980b517651f1e4a682b30b3a28b42d784771f46342233ec9bb02a61454487894d0b3a19f424184c91f0604cc3fd881d0e721f1c0b584b701a2034c1d78a310c122ec4230480f8a063e4a33ec4a5129a1bb42ce890f057619f415985af1a111ef634285130906132432386770ff61ff440e881110361ef440786c909261a942fd838b0b9e174c5188a2f1f5f0fe47d6c50708f610da7d5c6850a06192433d87fd0fdb204440786a889631ff433b44a58962253419a84a505620dfc3c387ef0fda1e1440087ff0d1e167428486eb0a3a119431585cf0d763ea631f8678921b0cd42ce82b112193a560858ede894b12c44a6832b096212940aa894d1de60ac42ce89c714570d7c77789b9895a3842486c37f0f0a20043ff8f8286ef3a541bb44a5896212944a68a2b066a0ac428982bb121a33541bf8cf10f02146c0a6881d1372339c5ac873902a60d9c073816e9e4b1a4c348854c8f3f139c27986c28f1b20043cf47378f1a1cda77ec1531f151dae3fc876a9757048c0a7472f8d1a3bf238dc68d06d63b02258c4a5145205544a689bb0a2a1c6c2ce86eb146e1a341b686cb1036207c40e88110ff61f4448782b31b9e373406880d3095a12c4518867f0666289c7848a3309fa137c1f98ddb145a01c423b8baa8e3726ec2528a2902aa2534284859d0a3a119448782b3176228c40698fa1145a375c51785011eda1c6c408872f1e493e860388fa09763253448782b3057611f423d85af145e032c05a8bb09efb02ac209449589061252252c94d094a0cd47be8e9b09493b961b18ee51dd53cb628a8f2c9f4f0d8c7084fa59d3a1e0a7d1c51b19f53de61588f789f433da47cfc0f71f371e7c400871c9e870e346c94db387620f4a5d5c79b0e320f4c07b80f9075e0ec406880b50c4b28c47028a2e894b25342ce8625099228cc2528a370dd60cbc5d58b539e120ce2252cf7d0a1218942658a2d121e13245198153129a0aec15984a50cbe2d4c1998a26894b243c0a984a1094a28bc065872d016a11d440e8f43175d2d4e4a6859d0c7e19e43fd881d0e723e2a33ec90f129a375c15d8a2f01960acc5a94625929a16742848f7d02a6145434a8f9b146e1bac28e8465121e0cbc15986bf0d8218fc2e7867d0ff61ffc40e88010e721fac6d9862506b617d46ec4bab929a243c15982bb19b616bc6eb8a2f019602d45d54f9b929a3df40a98f9a894b121c252810b094228bc4878f458a023d127cec62b0ffe20043f54f438a2a119423e8f4314613e6e2ce832f1f161ce440e87fb0cfd3a8e27e8ea29f3305f41844f978222058a7cacde514613e161848f8506153e4e0888ea28df300143e986f89e13197c7844f91890e14342524f8f82b63e361fe84f49f1714541b78db2968f078c5a34f89865e19ea7c3c5a11f053e1602381a69f070cbc33f4f819d3a1c6a7bfc67f1ebf1ffc4008f5e9efb3df437589c70a1223d415d851b129a16744dd82b1066a0d941be8e110f0a132c2648801137a270c3ff86790c7e3c242508339137e11d466c4f638cfe17ec7b188028f871f543e14f7d9376253447a82af0576167468485af1bae26fc0658b53816a2ed2391c78d0e452d165c38b4503862d4a3d8c81d0f613dee2c1860a9ef316747084f77807203127bacebf0fcd3dce26e84cf02c53dc617381629edf120c26481110c9a13f424b44a1890e12827b6c0b508d203d27b5c4871d213da62d084cb00e20ec423683d29ecf0d941bc4f6585620dfa7b1c6291ec31fbc3f64f5f8f0a0dfa7aec65d0d853d6e1d1804c9eb30cac1bc4f09890e14347844dd1991a078c6e84f578a1e1b027aac2af06fd3d4e197859d0cfd3bbe28a8eee9ea3121c7844f399e72203a7a7c6091bbd3d366e38f351e973abc3c14f4986da37362898dcc9e8f3c8433d412982420c2c32c86610a990486094812100413d1605a81609e87206c3d885fb01a61b2426c844e9e830fe427a4f2389f63c8a79fc72d02c93cf608884fd0c9a3a8a79dc72f1e73)) (q (ReplayFast.packedGroup 6 0x1f74514867d144e3dbc32683291e8d19f604583371ba6415c18585dd0bc60fbc16585a30a9918964dd896302a628d479f86250cfa20245c5846508f6375c5188a2d1d46132c2cd863f076226ec48780d320be1cf43da87fe9d4718942828a351dbe049c5138e038c9235fa400c5631b921ef629d86648cfb22b445486250a0a146c80489630cfa200451684cb0b36243c3de863f1376401482f8e029003121c0458f6b072a200409283eb07e203141da85a51dd236c23dec505146a243c76f84a1024e28b451384770c9235a2312ca3312c628d42818625146e1bb43de8b8b0b36375c51646259466132451a89bb121e189428d8b8b1bae11ec5168a3101a6414c7014b8b946a258c817890e8c4b28cc26486250c7e258c33e8a350a0626ec4879009200a380c3df849702162e2c04590531459380e4b189bb02a61cf46d4c13302d52e2e51a90871466053c0968fd28c4b258c5198a351376054c312810b0992191c751462592c628d44dd81531466132432384830cfa140c28a890f0c4a01b40458a2d08ee166c829879d0e7a1ed41c68a2f0cee1fec0998f1d20620ebc701847b1461189651a8a330c8e1324843848312c626ec0a98515121e053c82b812d1dee28dc7e984650a362e2c3128da908fe11ec5168a310786034c83090009b5328d451785f11b51189632384c912c6140c4dd8153121e124c3dd87c10f7e38843d5881302d640e406880d30c493f4e51a86470992258c28189bb02a6243c804900502d61cec39e8df30f96124c33b838b1fa5421e4b1867d146626ec0a98337144e1324407508587fa10fa841c743100d420631a8664a0ff0f3c1d78e02a0fb025c062507b8d361ba283cc4bf07dd3e861948fa0a0ef161c6e450758766116a839c3290cf53fa674e8eaf1fd141c626c8412a073174c81c840ca0df0fd426f506d808a0e9a835c4f1087941a602290678ade0eaa832c3ab0ad610f2818c3b12061418e81a86c2a0c3053c09684b6a0bf1f2c33b505d864a19ea701c4b5076205ac51880d11c05416e0d9806aa0b311440728628a0af13040a750558762034c3ff4ecd81a203947668462a0a71f2c7fd50518ae6390a827c3071c2a0c3a826c4b50899412e1b481571f991ffe09987fea093136c0b55047875e0ecc51885fb08a141162dd85ee952b02d454a504389de1b0a820c38b081d40fe02283a8a07b025c064503b882640e626c86a4a06f0e2c08584a2a06b13bc21f503388261eac39950278d0a409a818c0d30ffd40be51785f10196174c05a8be6a05b1edc39f502b9e4a13d2814c42d0191409e2fd86c8a04b00fc01c843aa04710dc02283aa952b140474e87992045171654a8501146e0ebc1d983b514620fd42fd844b17be1ecc3058e9d0b8a05440b0502382c2408626d840ea03f3dac25083950d6e10dc21d83fd203b0104062501b8896406626c86c8a02f08c41aa50159c423afc78ccf191f153e5606880d31f29404e31f8edea0231edc227500f8d0a1b22802c0d1200940361a684f48dfb120c1f783f1075e0e2c37e900b9be6124a75ccff301a23ae2804c90f145e11d44b18a35121e28bc06585f1016a174c5ee50078a76198a802c0d314620fe4801c60908bd1e761ea879d0925400639e87b50ffd3ae628a8eb91fe6208406984b714620ebc7024ff386de3fcc75c4fff8d1a1b2a74ac63f1d293ff601f83a69ff7191c7fcc59b0ced3fde2b485ec9feb0fec27a4fdb9c423f6a7f9c8250e8205c27e0c4a1072a3f027f8ce2102d53fbe75f86c89fdb1eac3e04feb8d0a1b2a7f4cf730d513f9e2e986269fcb37cc25b83c309293f8e2b783a89e433c842494fe18bea19b61fc845a8ccf19b429986669fbf3d1c24b4fdd89b611327edc0d102d53f662a98b409faf1be43e74fb58e761cf46f984b7092a0ebc7da4fd58aca0ea27e9c5970b360fc45164fd18a063b1a7e7c6ef0e493f16025857303553e862cd86809f271a3c3704f6787ea112a73ac049075139c639681629c530fcc70cc5cf0879381e20d84f49be315941d24dcf8332065c721481d8de21c0a408c03b007e128a405c05f09892026282851c9003142c1ca84a1087610e42b483fb0bd91ffe2888fc48fbf05e43ef47f988da3e823fac4fd1f2511060bf84408fdf120c6f847e5865a3d9a3eec36d1b9d062e2af818a8fb705dc73a47d78aae39c23eac1c71c0d1f4e0e78e188fa305d4714416f8a2a05ba163c17b058d06c60bb81b0843f05e410f421b82f2086a110c179044108760bc821c844705e4111438f87020e3a1c8c38107210e4e1c08392831305d40c4418f82ea063a226c5110899125e24184968927120c24946cb8a261b2a0b9c51502e505ae28a816a82e314540b846c98a261b22367c5130d9d114e288845288a31444228444b8a22112a227c511089d06360ba818c830f05d40c347c98faa1f22390c7d50e411cd63ea87348f471f543d146f38ff21bca393c7f90e4d1c163fc87048f9b202c3e646f190161bc23c8c80b0f211d1e40587468f571fbc3d5471f8fde1c7a25bc801096d1f2e40087fe8edf20043b747a790221f2a3ccc8110f4d18c640e863089bf207426f4779903a1de23bfc77f0f311c5e3e987168e0f1f4c38347298fca1ca2377c8090ddd1c4640487108c631fd4318452d8fb614b23e7c7dd0a591f363eb852c89bf) (ReplayFast.packedGroup 6 0x42ce29982d2a16313bc21b50af89820fb2856c00b05a942ae2a08668a153180c1c750a78cf63ce435750a58a1e428e2f486c085e33dbc08882f0a14300e40634f3d87ea113a3bbc4c91e791dc63b887772095427e112834ea13b17ec366509b82b20b5284cc11109fa19347ef471b8e361dec40f872e9fbf13247ef408f811e19fa84bc6471e8d425605a850102c93d1e7a384928ee304cc3b847778e821dda456c4f9071a22b23b8c3691b790bc63b882f0a11f423c84b90951965425e11d8247175142561208baca11f313c8478c4aa12708ec1248cc6a123090c675508f847a2e7a846c53b0cd1422e02390898ae206aa843c0491c8541fe2c385850989418622e829508b541762b886689fdb158c7f650559afe348c1728c6ea09b15b413081aaa0930e3424a50478c9a2462116c22d0a991dc63e18770a073191c264867aa063055428181649f6b3ed41f4502f8c8e1aa280fcfd11d5e1cea805cea30e59402602180c4a00b02840104ff9810600827f6c5610d793f962e984129c9317047244fe1859615327e9c6370cd13ed601f8e429f430e2427a4f958ae2198a79fc07101ed3c66249838b08713ae66e586cc9d4738848254e718eee1dd43a08df190423c626e7c043035530ee041808900412fae2d185a50a992f660d9820c97af16ec2a64b9b8f9e1e5c1c74b9381a641242274b8b84660d5251bc0d301e528d6069816a94673abc27d86a894631e4c1c749678ba6259a517c589000e06e23a7c18f0c071dfc3a745fd8c0617f42a64a2d8ad60ea2514c15302d9289e1df84c4879f0f3c3d088030ced26ee3338d7e92c704cc7a4490f901a1a92456c4931fda105a40ec4f91bd63fb424948058f5a2092312c62509251ffe34384de8f93125c312cdf30961023e3e4880480ab2074516890f12c61ffc51780b50a02032c047862500aa3c2451385091376054c456810b029205845e087310f9628a431f84cb1ff128a676d8beb1c660bac5d148ad903a28b448789630ffe28bc05a850100aa189428489bb02a63b7c31f84cb0b36417c3988164903b243c4b187ff145e02d42808055011e202423286250a1226ec0a9847d1462034c1fa881d02160584455c72d1c421ec4454d04d02d5207628084a30716103c3d7873702c91ffe02a808f101211943128f09144e14246eb847b145a28c43ff87fb103a18fc2658fa0903b3b6c21286bc811f258c487851b011e28bc06585c5816a11d45e3408f8a36015424386250a12023c09285c51db61ac435b843b1b6203122e2c51b0c4a243c2848055203e28b423b808f028e2db4092811f0b36132c3758a37090e26ec45488ad07160e7c2e287dd14521a5440e8a3107f213d40ad8021114f0eec06d8e04903b243c23b83b10ffe1e6c1e745c5945a166c23b8509115222b406880d301be28c470283bb077200842d38f251b622f6a047c6250a36142402a901f145a166c265890f08ee258c4dd815309463b7c1c5863f0cee417c401873d0f4241fa02ac963146613f431285091376054c48785c50a3a119402a810b011e28bc05a81610e5a1ccc3d8871f0f5613243f7838d145a11f451880d307ea113c33ecf6d0c22104a047c6250a121474232896309fa26ec0a98dd708f628b451887ff1ce101562e28a330906258c31284a5121e28d451780cb016a2e74088810f021a289c19b84c900aa28b41c6859b17b237c45f240558c4a142428e846512c612940dd89bb121e22ac45383c10116053c23e8b2d027228c4069867d1726015406e8079011e207251ac6250a121474232848312c612946eb847b145a28c426383b10b361ffc3cd87bb07a63dbc0368a27066e19f23ffc9bb121e38843d890548cfb26ec48780d30a2a053c830812d2001171651986250a12258c4dd8153121e146c3758a37099219f451780cb016a11d43ff810b028e1fbc1c5838d145a17141f547ff921e258c51780b5019628cc2648625094a2e6c0888a27066e1ffc31f865d146a28b41d2838d17ad28d64b18625094a26ec0a9808b20ae0fbc2cb8f8b210619da3ffc0cb121e258c51780b50c4a12945198b9b0222289c19b8be109222f5c6e7830e8cfb18943758a371466132428d896309fa14244dd8153121e19f431f86b70ffe042c0a384970f761f146f987b10e6e1ff40b086770156165c2cd843d145a0fe47ca83ef146211bc82347ff8c7e189451984c90a36258c27e84a51376054c48787ff144e3dbc6f987fd0cee41742cd8a3514591ffe31286b70c7e1bac51b8a330992146c4b184fd0906129428489bb02a6243c19b865d146a28b43ff8085075610dc21d83fd018928d60458f95029e415c09683eb02d60e2c805873a8cfb28cc33e8147021618943758a370992146c4b184fd1376054c4878a35145a11dc5b684830a2a04cc7c5873b1fca1cf251ac6250dd628dc264851b12c613f424189bb02a614540998fb51f1519f628d8963121e19f451684770b3628d451381110c9a30ea51ac67d145a18943758a370992146c2418963094a26ec0a983370ffe01b47c5873d0f9619dc31284c90dd628dc24189631376054c48781331f163ae439d873d1d3a1e347b9849107a91ffe4b189bb02a614540a79057025a3e2c1b7873d0e8212dc41283b10d9a3f84518467d8c4a1bac51b84c90a36258c25285091376243c45488ad1f2a))) (q (q (ReplayFast.packedGroup 6 0xfd4069816b205a11328f9cf9d0cfd47c615882ab129947be154837ea3db0d9c77784dd1d6d47ae688851b1a0147a60ab835f1e59479e28d8cfca3cb1aac838c4cf20e1478e1b3837d1e5a3b0e3c084dd1d853fe623e83b307d20fbc01f8ff8a3c319248efc5d30d4d0dde1b08377235d4776678851b19cd476e6bc851b1ac9476666c851b19c135266a4851b1a71475e695851b1a69475623a80b70bae105c8e9c62b0f5a1fc27a3c3291e8d283e3758a0ea3a319dc79c86a4a39f473c32486471489473e523864d14e11a062648680a39b39742b0916aa3970b248e4c1370211471e09c806aa0b70edc82d51c599ca33bc8e1c491184147061db806aa37f0fbc1f58f218aca390a5a4c05b00720232433c48309f21e9a296c86710d2008203ec59b169101ee37b852c800301ec000807c9d4f192475346819e421a023ffc1570ffd46f618783070c6e0b626f4c0d91bd146ee44a889900413d1e26584f9071a19347a351b98d1e387478f51b78cde0b528dace91092546ce2898ebf1e3a1354365504989f24122759c1571d653fce0998ff2a34317048d0516182fe458268ac23d1a2944ae2b18754a2530764894509185da44aa318c23b212112162428630a32f15bc8cb51b18b063972876c50721d9445e04d9116a1af00f486b418b82ea062a3ebc0310fad3c8e2898f22a1170c1484551af8d1a0d8436551ad85963b9a328c4c90ca14646768816ea17b118422f83bb2179203e8c8830e8ca3203c26e8650a35734bc6bb82eb18d1469629e85350b513eb640f8eaf0d492016233880498930e141c48fac968b141476d4b37966e2d140e781db189143fe1c285470a6a128c76d81270cc904f609e84c4995f022c87f4c7f9b2a33ec3088d96970f07ec0d34b37970e32bc0e08c7e8fab2cdc8d287d5188e074c5a850ff870a0e1c1f648ada1fe330a1a3c34709e911ce23988aca3531a5436051a78d2a13d28d2cb3716be314c0e08c8c9f0b07f47c251a383fa46028d0c2530bdd467e45f838d118d46760c883089fcf11d47f3519b8a0a128a8ccc0b3016a26fa8cbc49f075546562c185c30a991abe15691948d4f1a9c26786aea32b17543134da981a636a28c9c30f0ad2464618386370cc50eb6022856b0759463e0d68322a31b286c3238a1ca3170be41a95189830606041ab51878b9a15323e9c1770fa54616736818c9d0f3a1c1635183801a0332879c04321e545b68b6818ca303159c8bfc043034d45f6737912ca2f70a241ab51798c5e0b1a8bbc7050eb91c9e393875ca2eb159c1019173807a069a8acc1f722b145c61388356a2df1d343838072a2db1c1c3a6516b8a7217ba8b4c20905754526114822722c245240dc5167844e00828b2c58f0371458e1f3808ca2c314f40db8020a2bf16240dc515d8b1216a28a1c22904c92486483835f12410dae1b5914313dd456e737818ea2b316248abc05d037145562db821ea2a71e346d9515181be0144039514f8d6e198a8a6ce6d227943ee0c181b321f6151c010514b836a083a8a4c0150a99451e1b68a1e86d70dbc1b589d8a28b014c89b514386d229528a0c095043d44fe2dc821ea27b015c89b513b80ae06c289cc5bb0c1544de2bf81b0a26b17842a65133812e0372898c0570af606c2897c05b01b944b60178186864704cc1b78e71064544ae1748c6ca25307540ed8b56a24f00a45a0406980d2018c22e512587c638ca68ac093043d315e26186e105221b8a615c63705a9306e60d8c2b18b60b8c68a4c278072433a60dcc1b184e0ba462b4c1b85ba0b7c60d51238b7617aa815c50f205544861f28565007e0eaa51bc469146d22b626388aca23f040404f8020a0bf132c2cd905ea23b2eb4627824d19d5446e01f856507ca0ea288cc5c10ada095c2f7511784aa010c06651158b36217a889c59d2226317462381cb1685444e88981bf03ae2d42889cb650382325a3fcc0d30ff14446286850f1c85443e1e085a6a21b003400c80c4a1b315ac2b786bc969316744a94b37969207540e481e1166d2d2686c81db03862d22885d10b19e1436686c8b38a21731bc1238bd0a213002c0635107998a319c11d8ce8a20b319c5e4824719d1440e28785e30d8144060a38212996f315465b8241176d43ae8758c6ea1ff31941208bc6a1fb0c3c87dc10305b1438e87d90e31752090c5cf50e3848a438a87dcbcb18d2090466350f9848a359287bc1c30392313a87ac03d21e715b40d34b99806600dc0178b98a1e3353c19e8cc4a1df02d407c50ed88f61472875cbd104823332873c59b1ae5247e87380b90166247a874cfed0b51439e47280b712f943966328bc7048e339a871c24d1895438602181a2a1bf36c480e4e1d8a1a196c70e8edaa1bb05543fa50db80fe008286cc1cf1879435e0fd81a2a1ab36c485b80c4834b15b40d24169808204aa0afc15f09a205a2869c5850ce5434602290cf812e031a866c09b018d432e0658bd0a193011c02584a289a71cfc3db873d0a2a034c1d884b709a61132863c7cb1e0d20161fa85fb0826201436450c58ad21992861cdbf0d814306332856f094542fe27284e706a93ae61b78eb91df942067929080a17b0ffc01050bb8b7e100a85cc5390b4d42de0208045094542d62cd8da28dcf3ab4373504d808641327f2c4751fc93c7e3718f1f0dc9340e68180eb17c5) (ReplayFast.packedGroup 6 0x19fa9bbd07f0b514dd63d088031f0d405e727901700414dce2fd8988a6e302ac0af536f9b6203329b6c36914a13d767218f5d26d715ac72153698a660b5a9b3c0290ab2063275bceb726a60de29b2c10326c7011c09551978092465a9b0c2ab06f54d7e2518fe31dbd4d761af83671305472e08e91caa6b704cc1b18170a5ef049497b53599e4e3b7a9abc4cf1d6d4d5619b8212a6a71e0c74e8f7293730ac42ce89b8a6a3197c739534f8c7e39ca9a6c1c72289383e158859d1c1d4d2e2ce82b10c514d260c18181069d4d1e86c8e4294671a1c51953458f96132c33b53438aca16a29a0c32f12a14cfe14e933d80c606e299dc56b0ad23b6a3dcc7b90e8605aa99cc56b0bd9474634291d0a66f06441128264a66b3cdc355504187ea4102999c5390bd94cc62ea8d769cf315142f6406580ca39e27dbcfb706814cbe02d8020a65b191c964532b89923ce627d8647251e3ce47634f8789963e1a994c4c90c8e3e22993c37b1f4a0592961c32d25854c9605a838d0fdd4c8e014818ca64303840b2531f9e5246ba8e5c15923954c761968157263141968328438a63718fc2cb8678a6330d8c0998f2ca62b140498a531789c6376a98ac0b902c94a6694c816ea627191c763531186e24b62987c6590c794c362a9818ea6171e2c3f25309856a0dea983c371213d4c161638523031d4c0e154837a903702ac40d53018166059297fcdb108054bf6155837ea5f7175435352f9a16e031a97bc39b102242dc864804c9da3132432390a682db3b440b652f58ba6140c05a847502ca479639987370f5620648f24f2f89f63cba78cc7c307e63c62979c39507e1383e7078678944316742cd8a20a5e30cb474c4f4b8d0e3d2c3545191856a034c8c84f8d9c9e3e32977c39f16894bb61fd82330b99133626c84cd1e654bae3c287cb0cf14ba610385aea5cf0d8c8fe52e586624b541588f5ea5c71a9c1bf861b0cf147f6324833106f21e143e592e123fa134477752e1895a19ea788d0c71e2139ee2518e7b1dbd4b7e196837ea5bb3cdc0b248ab81a60fd44558164a5b708941335201865a3704863873c8feb132432687f4a06702d481990948c47480431152d9844a42fa3fac1530fe94b5e19a82af06f94b5619992b2a5a7174c8f94fa78996166c7d352d18e461fca967c59d0b362852962c36725894b361978a14a5970ca448a52c989f20e342cd8624a4c70cdc93152c7899213e4249525b8272496a8f4d2c7095a47a2963c35f25614b168f184ad25614b0e09991e2889b034c1fa844ca5831f2c6f84a2b8562167419a8a2a8c4b132c31252bf8cba195c2a652bd8a2a055c1b6868d0fba1b2c068881f1bb60fcc3d352bb8992189295cc3311de51ebe23a80b70f5e4a72795c15706be3cac0b752b788fa14727bec26504c6173c7be444d82e240b422652b5826647b2959c59d0cf14ac6707867a8b97172c2014deb88d237aa8fbc32d06c604cc06891f69fd70d9c7f551b5a36a1a9a957c0d301e94ab63f4862a889b11a422652ab876611f41f552a9833a0992731c3871cc540ee3cc8eaf20751ebe07a87230f5d4a9e38c80f4a54b42dc92e52839e4a4a0a900d20106fd3ed623e83b31f6a47ea951c56b0ac20fa2950c59b147d4a7e2cb91faa4370ecc90d529d88ea02dc2eb8412a53703442fa8ddea533388c07a5297857201527a7c0d11e9d4a568fd8a3ea52708ec6375291947a3d24524528f865a19ea946c5610b4d1d463e980530ea14a2e27f85d906f23bbc77ac78309ba3bd2944c65d0cae3b22943c65b1dbd4a1637c8756a5071b0435f86551b7d4a0629b85490cc949fe02192268f7b14bc3de527d98b2344c1718c28a42b05f490a527b9d1a06e2922c52f248949e629a853d0b4d49de83f85a6a4eb097c36052738a6e14fc2d451d5855a4752828c04b20a13d0e2cd8f4290cf0fd4433881e9d433a8487452718a6214e42d4526f85fe49b602381a8a4d715a48d052698bae18aa18ece7106de0c72933c3e70b5d4996023922aa4c7064418750fda1fa0c22930c10305ad497e31c8672a4bb39cc7f1919aa4b70edc70452598b8208da92ac17d0302098a20bc21717d64952208c411099a105a92bc19104c5495610b820d0b123722929c59d0c553f561f08fd4a4a303840b54f2f89923cba927c561248a397266eccdd1a8e185c69c524d8ad616fc2f5524b8ada06a2924c5c10bd5491e2b085a7248b14e42f55243876e020c1f652418a621504332523fa45e43127d6c6851f5948f613085f0a47714c42a08662a47315c412d917ea46f15bc0228e42a46b48bc912490f8d0e1ffc4874fad9f5a3faa919c25f0be148c631b920ca45f14cc2a085ea8fff14543ff522d876e0fba915c56d0355032604d80c8a45308ac1aa52278ae206a2912c5690cc501ee18e8321058e160403d4df18e7a37c2911c0fd058d488634786c0a43f0ecc704521d844a0a6290dcde908c2486606d8020a42f0994064521583020992909c19b04d93ffe1b68ffea10f15ac843521183de483e02e808ca41b15c4332520b8d36385c1aa52098b420f52855c5312155481e0be8306a40b173c31f86c2a4073ce433c52019ec21e1a8ffc36506ba278a8fec3791dde1e0c26e8eaf1e653d2e7a5837aa3f711f475851f98a3635328fbcf2b02e126e61b389b923c528ae0ab8a2aa3eb)) (q (ReplayFast.packedGroup 6 0x15c493647db8aa24f52001c57f0b72000a293ce3f0eb2389429387da981f303c62281cf26f9303e0c281db26f92cce6088b330796303a595c02b165550ee2b085eaa873142c1ca8436a3731bac8dc5437829239caa1ad08f04c60152067ce270b82033c11b4fb38b3a3eca772c46f1ec526fe1b2837d0f023afc77286cd0f0e1c7c3c287cb137d27060858e72937f17d478385fb137a27046ef938501a226fc6e188f4a867026406351f1a86a50ca0b9c13306d2132c069815709a605ca153d1f100aa0a9c1568908a86750cc4ea53c986c64f22a1ac6490c9a2822a19c64713a5202e09c880aa5ff4bfc27a53338a5e4cca823d23b1fed0f7682388ec80bf0f7402f83bea6471574991543182fe060414d4f01826e3c02823c647208d50be23b859b19f550b666a8ce7029a03b45ac50938b0a37fc2d74c4b989636dc6b1860d1ac9312e6b38d6f0c3235d2318cc4b212618c46594c4b989e31a411f8c4a9d23191c7e88e911e5d1ce677e80b30e7150ae69a8c6f037e329aa14cd7f0cea35ca7dcc1d703963102750c68f1d4130a67dc8c2898ab50a417082eb18a950a662c82e51a253ee67dc8d32a7bf020404392298042393c91453b1864e3a6a7cbc4fd1f2d2e4e2378b929b1f07d48af4c7982861312639cd8f18f2155c6394d8f8abe15646c74fef8bf64f7c8134fe78bf61a147f38fef0fcd4e560429394a0b704e482d53958246065c9d849298a064e52476c8ed12510d463438350a84f1a14481c32d1dd923b619689031d3623b24dcc33513713fd67fa854ca84b18fc412542388f64e72a10c3651d6d3c2e1968f0aa83f35e4637941d84863332a0dcead1f2550663ad86f90ec136d625e8db4a4bb1414408c81124b93a1e06080c300412e6e1c08b9a8a4314842948e87031d461e244848b09d213ac8c354178aca0eaa8a0c5b72281505620383c7071d3f2e2b18fcb26ed504e11c85eea60b1d743a4876b2609019e72981b900ce13129fec3e527f945368a6818c8fa3090c3e85411802200240464d2184ae45d2612cc25182e31b41738c54984b348461282e5186d348617782e31a41503e2c285a8a81b00d49fc540ba81600cc01b8c2ea817305c01a8c62a81318cc31c830c822f03f408b54078aba0bbc019818ca80b02543ad80d70e2e1d82a01c1bf0319000e0d88003043d50068688c2707d54ffe0998170a7fb15942d653fb9cc6008404083eaa54f034c5c992a6a7031ec4710815327011b1612185da8ca703f4248862f022e1b1432953f9822e1e541c9411381fa044a9fbcc6f18720b8c6914d6196ee0f2c6b053f5876a0fb29f9c2fd1b5d369e30a861b1b4d4fc69b583eca7df04040ae47c989921f2290fc5fb243d4fb671e81a90ace0fb274fce9f1ce54fae925826903454fa601e93e78ace06a29f2c48d090e04aa9f1cd090cea34429f0c63705a54f7e78a8450a7bb055c099836902e549b6182926ca7b7014401280df00ed4f662a887d327af0e3c3c887529f9f3dbc08887c50e6e057a7ddcfcf1f754efe25684b507a517262e48236a6ff348463682dd1a654d3e1898d1ea43f1ec475f844ea183140c74e8eaf1f624304763511d8e5a20347d88fd12183042c9a74c198a1643047714ba18602489a5ccc091017d2e565cc8c19172a00d45d04c19805a00c460c5019989a31740e48c3e9f9f3f3c88e824717953f3e126824917593eee63493bf2239209634785090dd61afa08acfcf02291b3e3d88e2126fd1b2e7dd921f091619aa257c08b23f5112625784490f4d113e80c844e88a7114c3658821104a12dc3a084d702e5114e26e84d514ee05ca0b7c17102de12d426d84dd08a63c54367467d87ea11a40698501016a054c0b587b90e761cfc3cc871f0cf94f561e5838e9e533ca475e53d386c604cc9e8c15302d93e567ca830a97271ec47108b92a79f0abc79f505b8106416a8ffc36323fd493620f924ca093131c824514982fe452282cc46f20b1435624390d4a0a7131c82950fb820643ea269c46d09a51e76263879ca6734ce421c53cd87f617327ffc6370cd5362675f8ffe9b0f36246c3860d1b0937360998dcca2f745ec1a947b981a61ee422753cb8c124f127cfcf9f07a54f269638780a78f181c23153c586e241ea3f6c7ed0f054f0e34283271dd94f061dc8de8a77f092c5cf53bd80e2167c5c453bb8ad219aa9dcc6850d554ede5c880eb17f14ed6246848b05a937966f2828127094e461068a10a58f1ec471080d31fbb05c40b784b51fb942be04590aea40b0cdc9c8440da58e481420653b38b1619ca7aec0451eb942be857814ea763413c10b53af866e022c0c882b9042d4eb6196836306f94eae1fe80a89f4312247d053a9828e08529d3c33525653e567ca8306a74b166c31053a39aee332c11f8ceea743122c33452078306481a9cfc081029d4e761fc845ea73717a436153998c9a41ca3cac7290f294e5e246848b05b14e562ea86aaa72706cc8e353918116053a454c7b11c42137426c88a8a71f0e84251538d9cd21b0a9c5c42d0846116a90cc0d924312e4e0698b92a4d30ab49344ecd9d9a0f525c9cb93096a114270cc0ab1c314e26156862aa70f18249c2c3f908f241d29c1c3711e3d3c162a68df71e094e061fa937f81a622a29becb7f18ee07046554f01897a04e4780537b8652431a9bcc5a10666) (q (ReplayFast.packedGroup 6 0x3c00d8dd7117e031c41d80b517d122ce42d8b3902a21bac099883b146a19f445f8dd728d222ea42bc0b301e90d7e1af887911663c3442b4db38f6a208480d4caf9db60c142514c5585f20bec254487990fa0cb443c889d10ca150c29e860b0bf631546be851b1acd3156237883090f30d7c43c8c55113221f41c2801b002a1bac8cc883101ba1194657919b1b3305248eb4caf913232bc59c8151108e224426484fd251e1ff44038e9d0f1630340b280e106fd32be31f8ef098ab1a8c87f887d065a21f4448864709924a3c403878b1e1e20c259cc389091214248d3416f88de05ba4decefd0e763a747cb48db88de113a46bc1df03b22ce2433c6851fe51abe3f386ae9097054c6d448438b3e36ca420c3710d360e2424492d909e920fe1c2838707d20fac04591a4907b042c31f88c29047080493747a7856a0df21afc83d0f4e219446b884b02aa0d7c41185111086315434691af10ce20fa411c33b10464cac420435f9096055427e82b508de36641af91910992236c323832d06ba4ac21afc2b520220d7a425c82d0992212c79c886c909711bc15a833b104621c41b0947d0bf61f9c7d986291096165c65748d9a8a60dfa46bc7a710ca235c434882d21fe0ad41c28b450676197c411885310e20cc41b089bc91af20f43d3886502aa235c47682b508de366446c8501232302d41ae93269b330e141c3847f07d20fac8d2820919cd235e87f87a710ca0e142868edb0cbe36641afc8d706bd36963c18f0a9b330d8495c931f056a20d246bc33b1045230e2818fb10e6e2064763483d8f4e230c41e48d59b4a146c6cc48c38676208c87f833b1046230c46b932b11a9230e007801f00360054265859b2322230c29692011121464619d8823001e007c00d801510da48048dd48c38d0e191c27d8a98907b150c29e860b24f21e9c432883d06bf230c44e835f2322210a9bfc51b1ac520f62fd883d08d6166c6d1851b1b2d20f61b0883d056a4c7a7d0c07116d922966668cf1047e35e23eed159053d1e9e41d87a7114a219443e80d31f421f744694fa18676208c46790ff27ba0cbc46393d50e791e9e3d3883a903f466c8458b448f4f1e9c19d885b103e208c46790ff0d0e231c323850309922a663548eaf0961208e284868f1f41207e2cb859b195e22ea3d3c86511a617ec34686c910421e3441187b71ec22ed445d881f0a8614f43058511001e006c42d815518aa22fc06383f5016a140454c87a698ab0e1400783890036141c6eb847f0dda10e421b85e901892ed623784cb0b360ec45da4a3398aa4dfa461c15702aa211a445d0390c8e28cc3fe486591862194786888aa7a3197c5a250ff8a0a43fa991c20327d1478e27584c49edb034c38c8f6ca373143476d51998a121472859ce391db9416617593229ff7093c5c34eeb83fe2e82692c5b71a2932c62638ffa976b41646d94ba78f56103a37fc1770afe1bfa5d1d0b3035125b659e81c7188125a66928d45062632c24b2c50f1e811296252891100aa25b40998363056a2e8c9e885090a3a119415a83631f4e4eb44b2878108fa4b1c4b44ba3856a04cc375947f23c625ba5cec5f501a2508a4b6c4a512da2382596c3712371129625288f500aa0f04a3a84cb065a521c33f49bf856a0d944ded47d1dd5129648889bd11ea015449c82b5065a12944df81bb0116271c3758dd72332032c5968bb5178207e40f68149040e2e8c5d38b9d17ca00cc2a98fe716813e9e19682b51f4d52361f783f10732398a80dc3b108d617ec80d548b81a2370aa44c1bf19b5521e7068f0ea90b146c679548389e210daa40c38b1bd5271609384a692db3c3402a491192da015448889c528ff0ad49e9547b88de51eaa3ecebf213928de2348a36a3c70cb48f149bf856a26faa3dc36702dd51e63d28412a0230d8498f416f8bf6113c069816e9fcf39b43e94805a04e0fd42fd88051fce208c070901089a7134c25b84d7146951060a994411e8951de8649088a8eb166c4de546d82a64fce77e8cd9a8da1cea645c63727e531466288cd9192a06f462d4c51991631440e28c44991706fc0e88c8a9f0b3e141845473812e36b2178c64d06520bc23edc02b0fb551c664b81d5190d51be7dc8b4ca8db3a7484a413f827e13123a0c74120953e8600d801f02ba3e82a35c53b0b5922ae28088aa9d8b0d7476254698996134aa33c0571c4a035438b87569fab109c7ea5465804e01e29fcc4270195194e248855701fa194c2ec93f8a8c70cec16c5461879600ac2eb93d89cc300d473047959c8e00d424887949e0707c4781517981fa45e2a2fc77f0e1201e2a2ec27f1f252e1e01e8b86a8b7238c32488eea8b308e42f854578472032a3cac79502350466248803501fa18bc1738118a8a351444cf5455a3f2355a96fc2b525bd514e706928ea8a33c34500544f824e39caa26c2b904c5113e3a188270e7e1edc06985fb089d3f76a1185f50d991ece3d9873b1fb9180e301818aa6e3042c9b84451876211b42284ad395aa2b4c1898ac4a353143c2f491a89d4b3a94355500d8696403251bc0b527021c6451b544b8022031aa24c50708f610e26f5c501016a37aaa23c50d09e95116042814ea887034430494229157054c05a8469115551069c0872ca87f173495f543d83d60a6a9eac7cb2071418e28785e920c54df62b39376a4db) (ReplayFast.packedGroup 6 0x3f41c086f9009e4e6401045218a4208f44a681df03ba2bf48ba8a828a4307a46da4441847a024c29085230a5616e489f875d0ec22bbc387823d012608640bc82a30156121c18081e715562c1401680fd08822bd48288e2b080a09a405f842501de2be2220c62f0702156c37c85f30aee1102295c221067a14a657982911601148e2908221067a2ae41488ac1156a18543088abd25162afa290c221067a0cec5778ac9047a024c163913f0eba1bd49a6814d15050b1e5808af316121b6c1b94221847a024c1638221156e2bbc1808aab0ebe2c12110c23d01260b6c017822101fa2aaa110c521260a0882163c23d012608640bc80ab05b613b42748489091a148c3b287450ed629ec01680fd0dee0b1c295852906260c44110875d0de6013c564817f0b1e0a4c0dc80a9052200840cb8ab894f7148c1898311154a0a4455647658eb2086a291c52316011d7e80c86f78dee1d7c10d4523847a024c89f875d0eb21d941968a850a462aaa3b5c02f03a2061a291c76b0e9208f4049817905b600b407e82c706260c44291852b031e1bcc0278a7d037629ea53ec2b714fa2a74558828f15712a1630a8afc94fb29ec0f58ac894f7457c564421f8ec6087c0fe8ad8843f087c53d84bd0ace08e40d38047029d29ee3b1821f0ace29ec53e81a7008e2a0625e814e94fb097456c4a7b843e12f40a782f915fe156c0188ad10126102c2db8aeb0c5e29ec3ae915494f70e042b38ad102f24e3a51dc589263d1d8e10f838b0156159c56884e9090e1384151823d150210fc3b18a7d150a102c55481a71476011c2488a7a955302ac1344a7d81562b4411e82a304d202ac270838b09d210fc24381a7129a011c0ee8aa924162bc23b1c21f097a29f4568856703d62a0c0dd855b00620e040be848b09121d8c2c1854d0b662b2407580531a2a1d7438280729503087c2ad838102fa12f45eb8ecf0ec629f6085814e8ec707ac0dd8ad1047a024c58085b9227e1d8c9bc8a7b14fa0be437f862f15014de611e809306922b22767caef043e05f45eb8ad1047a4de454180eb0062024c580913f06921d7456487050b12110476783c100ed4de60ee8a82843f2b440be9175040608e49bc8bd7043e4e4c204926715f14e4e0498e470f1e1d6489f8b00843f4de42ad8381043e10248ba823904062b440498179272616e489f875d15562be417c83e715d63b3c31785770be54e6614780a8a72705f45eb8b00843f4de48ba820300622b44049817d17ae08e42ad83810ace05e45558b0105f216e4575821f0c5e1d749c7c7930be60e3c2bb85ab878216aa9bcd17504722b449bc8aef15560be4575915927070c4c564537995fe124404987d7266f1e3c3ac9154a66b08049f3532f890e12349b1532b87821caa98fc27b230d4b6601f936aa5731d343cb8e46a54b0bbc8a6528b83ea3a125ebc58317ad49a62b283eaa41712442058a3aa40307048a650f3879643ca8fac6a309492f5e24584890ac22f5a8ddc05101ca01da8d7c6db0dd9469e01c8489091a025c997516f838200a4174916f2805468e02b8447232344f43ab871701ad32ce6758bad048a32ca8bcc19d06114546a288a68a123067413544598972116427a4c3789d2116a614c2db0672305e6149091182e0bac61b514194be0e345384e358ac619a21a4c5b9228a38d410f434786920d1a02fc3b507b6017c21b4857855a215a893c3cb072112ce34d9382889312cc22450f380564f627f5c4fb1fd542d601291508233156c08c509780fe4e4a82cc55728291b162ac86c48727157c1c95033847e4502724c2571c91407e0eb9058a0330b9c8bc4ff38b763b72595c06d165539862ad8e609dd700f47754c4984b6468a2e5c26121e5029e05385ca89f331241af407b896a01ea206c4f90819383e19a8e0e8f5f0ab43d74fef88d247d27f5c4c9212d3ef626593789e7311d4934431d82660c7278ac15b24153bbe26493989d3f14149524393806e0e4a364c6c91e2a11426e8c20f029a08426cbd01f20952056280881509b6136499a9094902b140405a841320661eac26e88150d55325e05a84ff1d3a3abc84a815f09ba042c74f4c8d82a64c02643c03920f9311e01c8e88987f08045d04b57808e0bfc0d14a2d808a10cc1f78a2c96a3142c9c74b4b96ae2d2c6e881df03ba2d425a5cb571696321c0f08c9696af30fc5ab81c703922d925abcc3f16ae073c66d4c3f838a07340e58b5e987b30f46cb9019038a07346294c3d987a51c40e881d9191930f661f8c3d03be311a6cbc1bd0386522260ac559224d2fa61e083be967327b432389ea938b14cc7de48b385724cda43cc4fd0162043c0b0486583220cdc106435f90ca21e4459835f0a8e006c29a801521fe198c06e8f0d119e231c41d864701a6305428d846f182521a631f8647138a23b2420c191209d113e0698fef089e12d451a435f90b622cc43c886d06be21c47f58821065a21a21afc87906be22cc59c884f065a21a439e8db902a22102434c86d0f9640e487f8868967321b41c48489284e21c434d813306c60cb49458eef10c2054428384f491670d7c43c88b3167205441b18db9065a38843c08be90f4e20b25f4c8791e1a22ce1af887910ca150c29e88b311a6182c2fd8be90a36365c41f88ba9b2f0f04235859b24f2365a5f4cbe9117649e485a4be990b6))))) (q (q (q (ReplayFast.packedGroup 6 0x329c6668c0d00ae50623bec6830a064f4c6e0873b1d5e1844355475f8d36087c36f8d531aae47e43af876b92e24bc449d475f9e1a272419686170ebd1d9e1ae836313911d7e281837f0f063abc860931313a51c3616f8c38843f1d7c10f868f0d2e1a0c272833123fa0de43c18eaf1e6613ec281870d029239ec4a3452b8a56327a3b2c58d077d1d8e8788d1c8ebf0d6c34d869705a63b1419383630d36087c341893d0a063ccc40c878b1e1e23e23a0c7ed1e1d0cfe3248d3285e3140c34184e51d3a3abc0b18e950d51087e34d868f043e0d8c1ae89e0843f0cfc10f87f50d1e1a6c34182f11d66295a178c3310d2e1a3c2728e7b02921c3210fc68f0662087c34b869b09ca278417887411411087e347869b13c21a5c169821e8e83052473d46df8dbe1b4c6ab470d9a4e1b5469a45f1a67217c219fc68f067e252237cc7790f010cfe347869b13020afc1ae868302ae0cfc3a0877c8a57076c620448986ba3d2a1a1c47b07f2408c7e1421f857e344a10dcacf1586070454340bb8a362c2203bc0770c22187458b4077963e185c58a402d961201dc10d8ad10a5600b41a1848b090e0c342b4914e805b086c568802d00ee087c584852b017612ec27586e90df21224297848b091a1d7c18682d9036a1c323afc48b090e453a388c30f0d6e464a386c22512991be637c80bb097212ec2ca84898a56086c56885c103021224245854d1612087c37686a30bca129237cc52b043e086c56886f9044a02ec10d8ad100ee14ac584870d0d6e4e5c1864343891612341a1470d8ac213ac245848d09761c3418686ed0dd20d0e1a182d88e1b122c24386628df315842e091f50bd91bde2058af48b6b0f8c7fe421f80ee087a291c057250901de03b802d0176086c56884ed09d6121c25c84bb0b6a1bdc11c86ef1c562aac57e856d056e2bd40d38595001200f492c8a8327ea0a0c1e583531446124429146f78b6a00b410d8ad1129a095c37b45b58b6a1bde03b85288ddf092c57f45b5833201dc05d821b15a2122c24384b909760adc2ca81e70b6a198c35b8b088b6b01dc2bbcafd15de19d4582407780ee14ae05d8aff01ab184458040779612086c5689119080a392415b85891a4200b405d84870d6e2b245418aab16022c140758025269a014c3a987570f221c1c7238076805b086c56881bb005a071c06a852b04ae1492295c6f90059035601681bd0176035401681c9038a05dc05d80ab15562bbc57f8b0115fa0bd418085b50afe0b1c5758b0515ea18bc2aa849107021f3c3cb87d68a4b43d4541402d805a2b2206acac10c222afa016c02d01aa162455b81d515f9035601681bb0372017455b81d3150500b60dd80d522ae2a0c292821b15a2035415b8aab03ba078401680ab15fe2c145778afd05ea0a141638aeb153e2bd40bd80fd012201441c084910dde1e3c3eb452586022a0c0ee8aee858f13a424384e120a21cac1f0843c856f060424584890b8215b42a640d58b1203540f08afc81ab2a0c29781bb04362b440c08489091a00f402e9167034d02ee10d8ad1051a02ea05fc1c9226102ee2bb8525058e14ac55b82390bea0b6c0de81870e8a1d343a38e3f0e221c3c3b38a9f0122038402b913b017602fc15b80d501ae16046e083f508ce40b4225452b843614ac56842c784362b4429585770a4a0b1c37b86f9837a2ada37bc2db156e2a7c02b80e10122091c0c387450e9a1c44387805501aa3a6c05d457784362b44145857680ef01dc9958af48aef15dc17a821b15a20a1c5758af3062e2b222bbc2c715dd14ae1438ac8858f086c568828704362b4414582c6888307140ef8acc858f2b2418a8af2843f091c55b421b8156086c19282c7047a086415182db043e0c3c1318ab70ed61d143ac8b091a4a2bfc110c5bb0ad21adc2f6421f84420bec10d832508820864582852b15ea087c33a8afc8a57121c828872b084a0f84294caff0c362bf210dc22104362bbc17a8ab6843708841638529155600bc0c28183047a024c10c80ab05b613ac2708aef05ee086c5eb86c3122215dc295870d0e921f440c7855d164115de15182b5286914ae05f85d315fd086e17b823d005e024c16d848b091a086c986818f0aba2c72294c18504320a8c05582628a4b00bc0168aa288831104290caf90c3a2bfa220caf90442060c1638bd70c3e2bf2110c22115d50b1e1108aeb0a42110417d82f5047a024c10c848715922c045828aef038a0b1c1a48afd15061d8c8908af48a432adc22082db0442149429082db047a024c245848d225a086e10d87448a4b08f40498aed158e2acc89f81bd22f9086e3ac9463043511065558221047a024c16d802d15d6110417a82f716022adc582913f0aba456a220c22115d60b6c2208523047a024c5808aef156e44fc737876a8a470bec582444182fe08642458489090e0b1c2208afd0b1207ac2b38763230e153457a90510bc238aa220c63f061d0b1e33a8aee84432aac220802f047a024c0bc82db01fa088489f875d0ec21d240c3818f037607540de85250df2013c564915f15f90886110833d06760b1a290c1bd1591110655b8221067a14842949383088114862209383012608f489f87610bea088419e8521033a066c29185891509148e0be8093043205e405584ed09d2122c2448487091a15348c385e126d62aac5798af5005a) (ReplayFast.packedGroup 6 0x23b40a98a71026603dc194832f148a286c3bd87b7a5ea266a3bdc1530a06231c4628fe100aa32343968e21146a05aca218a6a81ef23b453885030fea266c07b8667239e1dec52e847f270e29ac2378d688ef704cc0a98f070f6e1fec3fe8e211d3a4c840b540f7826636d41b8869b02a6140c46388c50a0e1dec3db8a5d08fe4e1c535846f01a628d439d873f1d3a1c7c64680f701ea015403680ab044a4c1c7f08355059613c49ec93dc8f6f04cc2cd84771e0e1fec4018e211ec228d40b58629173a29aa3bdc8c7118a0acc1568a1b1fc20152228c37102a637642fa860914d619f40698a3513361cfc6eb87b708a22972393ca7102a623b452886871252140c9b6904b0ee23a6c39d8e9d0ef63abc8188fb106a2045e35580b1012645543938116a60342544cd4fa5899e4c0278dc7731e360d4a79ec4671e792b067878fa515814f7623f93dca003140c80053dd87de0fc425f83971d924f129dcc80d27714f6672e843ca7ab2b04504539fa19a0992402c4750ba61a1427f8804a737001ca255399816a14041fa938128f11fd623a81530fe939363038e4c902b174c23a8814a72713bc2788352a71f138c27786bea62b055498a444f88de113a9bccd2f049231629b4c61319d14ce632783eea2a7454c6d94f8182be3e0407c46c98bf61b22494c50312523cdc980470d9a6a30e438682ed1c5a35fa993c0b305524c9a995c4e509de10e2909c0c324254c7e042820ca6270cc41bf530d8186393a7f0cdb511664c1c2f385e11fc14aa62a685e7255141ce2f0822904d1400698084dd12512996213826c93fb1fec83944d389a640024cdc9fd13362992982d0c71b65266e786899aa5bb35b4633824d17914a4e2ec8a20a51709b4131933b24914a1e28288010ece2aa2942d23f26762aa2934c5071e81180e3018392a417466c901c427101147d616a8c24a3cb010c9f3518396ee31bc0ed8d72a2fb2f446bc8245199945ae6368cef048e2f3a8b3ccef0476332a8adc14b102143d687a8c64a29f18cc3394d238a6651aa386c70d1a4533869f18ce0a2771a541ab4f7f9efe33c2896c1eb22113dfe7bf8ccca213162499e50f5998608ec67350f1999a4a4c67850a3870e0e2422d835ea04708048c0502199aa2eec1258d2e9c970b247254e8181363a042e486c0a033026c11b500f8d2a0b2c32b94090c79401e01b8ffd8abe45327fbcc59197208ec66a4fe98a1a1a4432a86be9f9f00648c14fb799de2f3c11e8cca85bf335461082df19a53dfe11e8bd0996732cc7bf8fb7047a2f2a7dbccc71eff092c11f8ba89eeb121ca234f4b801a00740954def9bde3dba799c471071a1042793ce3f22893b3e7e2881e9d9714347e2947723713b1e6e78ea526d13b16a3b8eda9d83041c0ae4eb3a02a1cb22d6d07f0b593a9600b800b01892b561258ad49d37055c7db904a9d2b15c46e74d03807a068a5c1cd03170539d60598fce9cdf0a8c07880e5276d37b629790069b83159c2d44db58c0a19c49e24d579ec23eca692c6970c661ba2512c59b1449348600b91089a2b13cc27390a298bb1a54629c50f27352c7e1f68480962f14cc0d44b039a4e318458182eb05d2355473b8c2c9607349c63082dd1a2d2bb609c939e959f0b2c31e4acd959a075c0ee8c52959b336c0e98c5c958f0ca47d546f986ba3b0437c8dc6929b11d42e9894c9587124426d81608c43403c7ba86208f5b02d439a87ad20424252560c50308ea02d42e9894d21292afe2cd84770c512af61968f7e957316946dd4ab58bc610fa559c50d250d2ac619b9444955b140c7f44aa9968a39d47394aa59bda4122551c2fb244d2a762ab8031071d29f62b6825d170e109453e4a8585b604aa53ec25d0e5638ac0fe83ee94f7154c0ed8b4094af090455b4a238a5e45aa3a8c1cf0ea126ee2f492d89303143c21e4751804a1d424bac50f0871253626d84dd1d4a104a488c15525e91fb63308ede8fa30ca493e46e796d22d5419e8b608d331a5c34c8ec90dcd1f3e7fb85ed0ada28ca3afc1550a064b747e846ad982e4984519464fa4d216ba2e8c17f03020a62295d2031fa111162e8864f0d590bc62958b4c843f1f3c3af87d102aa087c3f68911088a0bc439d904b1395111648886d302aa140c34784ef0d06473c3338ec71af62c1c581880d0a36137c6b48915088a11dc5219075147d244636a85030d2e1a3c34d84e50c923cd432888170e6a3ec40858e7b0cce27ac9b68d548ed71dac51947ed8d1e1f3c3af87d102aa140c10f869709ca1fb443a8e7b0216058c39b88191e6921d68e789ba8feb140c3fa47ed89ca147423281550a0624543f68a410feb42542e980b523c91fb627289cb0d1e14740aa847f147e166c6b988011afe473c17883690e763f323ebc3b518f11f463af87cf0a06087c34b868f0d361a0c2728a3d0c921aa440b87350f863dbc52889d90a06054c7938e7a8f9f1d7c10f869b12f225cc75a893e8efb042c765476b829230923afc68f043e1d7c3b5869b14a61a0c759476b8d1e27b23b3c5650ac63b6a3afc21f0d1e291a36fc00b0119087e347821f0dbe25d478689d48dbf1a6c10f87670ebe1f3c34d821f0ed61b7c36a877d1af91f3e34d869705a6087c3b3875f0daa348c0bd86df1afa24ec4e488750a06055416088f7056a33c4993827704e209f405880b3015a)) (q (ReplayFast.packedGroup 6 0x2d442668f6b072a128423f811f028e0fac94083b71f1a398a266c44b056a1334085832d0a060dfc3c187851d3a2ab43e581630c92054c78389cc899b2d4428190ff0a0a121c8cd8e7318320e7c31f92810cde18dc25993250a3605442788e4f0272202c0a7832506fe1e0c74e8eaf02ca3864353444ba1fe112c26689171c123b26786882e9c130dc428292f7024e466c7a886590cc2472c34d86ab08a60f8c040921b1c9e4d4a48bc127233614147a886590cc23f8c92e800d0d5736d41b88dc70a9a130c119814f05ee0d3a266c44b0a0a0cb426689170ba61aac3c187fd06fe306c08581491e1a23dc32492e30cf2054430f91551a91306e28292f721fe39cc73d92810cde18dc92d936c922f245c9d888fe899b112c2828487099a042c8cd8e731cf64d7c71987bd0cde18dc00384cd02161f1c9e2851b0c1224bc1df8f0d18f2306c47b444ba1fe14147048dd708963d449a5863f0cb20cb4764444b9bae112a704d0ff0a0a146c7048f51024e4d2c31f8659065a3dac764c5031e1a20bc47e84cb1d9138265a890ff08963dac1ca84a1028e0fac9408c8b076e4db2225c37116a21a6c87f8487099a042c7398c19250219bc31b93251c9e04e44058e0920ae0c94980844a899b140c78688f711fa1924971859b0996137454c444b9ce630643378d251c1217d41d78f0d11ee240447e90c708d61ed440984cd08953dce3b392768d57174c28186aa9b4b43046d249c1a06e4542355ce9d1d5e477c355863f13823dca764cdb50d363b242a692ed0b9e429a9b6ce4f26494b8e32483310a06058c55687370f061ff440c92e2a6b3197c41253538a0a121c27a80a706a94d2e33092eea67f0be47395327a336141497c8e9f21a23a3a693c2251a4e10cc45953258d360dc41a953218ece169a986cdd708fe4c32607cc0f16d94c5e28284871bae0e5497b847f1f8236c49fd530d9ed64dc47e05037816a11d42808f0f0f061e2474e87ad206e057a983d2690776393a78fcee90dd11a6634c8f1e940328044ff5301914e393c93452f5a33a314c0c18f249123089444852e5939a4f0c4fc4a0194024f0c4e74b51824a2d4284dc34f21360d5292bc50b279a270ca3b51f1a35a371e22993c48df30d7437c93531b8d470e77384529feb37dc7fa494d816a253497a4a038f02280c3c1517989ce05449ac5155890e4cec71d513588ba0d7a881ce390bd9424627882250bd2229c9868ac09c9b3174848865d0cae39325cec4a505522e72848cc5d0bd24e14837c65d068540c60688460a003165c25745118a2241ba7eec65d22f13f0e1448d509f63048c0cd8306954b02d45524f558922057a195c32b1ea92a96552815e9f37470c6724131883a032a097c131025e3f5a7cbc58d1bf53e4e9e989ce9f1705547cb4f6592c623da7acc1231e6f066c18743438a0e0d0a558c475098e01c42cf838d21de3e6c1ea49f586ca0ad44da8ab11eb226fc3c08787140a3afc38f86cd0bea27d44ff84751b8643bc06880711bbe27da4fad423270a03444fa89f69e074c9c2524efba62e4ada74dc47b0cd9349e15c92569a270644112944c973b0d94252837b264e1e0426e8efa9583141c135843f087a11fc3954ab1865626d2528c17f02fa0832513c5611e05283e2898efd026629da505c3272841280e75f8e9d1ee63aea1d1c3a3086d27d623b93ce93bf131c99249d38d3608941b8835509e24d249889091087a146c25949c38bce44d220ac491082926ce287868f22061b0435f85dd2512506a494c65723592316944943e91234cfc90e488f82462ac2446ce9d1d5e40023fac5070fbf11ec7e147b78ad60fc23bdcdbf11651de67c985df1d591d0e23493988e4f107421584f48c8b09948f282688c83004c09b8a2688a718241af8ec888a32be457e861915fd113e6898c93062e349a1a8cf370d4d05ce1b1813302d9045e1958f6481ef03dc08b835102e626cc2ce82b1065a23b42288a0b06ca26fc70892d71406132c3c0878713ea3afc38f86cd0bea113a228c8ed13660cb422889d325ca18fc41291f088a31674158888f111a224419d834114122b047878abd13361e0c3c2878709963a7475787cb1ec227d480093a7270e11fc4e186450c82280c112846f198618ac9a585f90fbd0d4608b80f702e60cb4476835114160d944df87a714061e043c287871d7e1f2c38f86cd1e0e17d44fa844fa70a377ca45899a86a30ad4446889106e20d444e993130f061e143cc87cb1e0e27d422785090dd6283c25992b71bae2ae450194811335113e15a89d326261e143e587831d5e3a7450493d523e2199c800899b0d4e19e44e1847f0c320ae46804351911a22441a08a0915823c3c4cd87831fc23a74757900113850d061b886eb1bb24a24778411781ee05cc47689df02e60ad4808815514160cb478581170f061e145048e9d0f961bac84a8f072332266c23f89f482e751fc4764117865a3c3c3c18e9d1d5e40043c087790a0605541ae86871f623cd48188351022e0d0207bc9eb01ee29cc0a988ed02e64fcc4cd417382a6144c7c58eb902660dbc3a185f50bf6209c5358fdd08f64e14068866d14ba0ebc265845281ef03dc47689eb02a61bac8cc813308a22944825873b1d3a4c0423f90ed14ba05cc53540f793d629c40a988ed01ee29cc376844f14d643b43db40f78e4e) (q (ReplayFast.packedGroup 6 0x45c266832d1de62784112823906ca0de450484c90896275444b88930d8e4ac4708837d0c86192c3c08ebf1d761b3434585790be61d7410e86ed197a0cdc4fa410f865a3bcc1b284fd09921f944818eb70f021e0c3c284dd0d161a24087810d0ee63afc74e87cb0d9a059433d867f0af202b43258fd700f604d48d94415816a0d9427e84c9256238441be87810f063afc74e87991d761b3426e84d90c1a10547a2432ba84e045e786832b120a3c3408b4831a0ae0faa3d6c2b111b1045e37c832b0f5a191c264844b10623b2447b832d173a4a3c445880711f21e2c2e985d511fe23d47f0811711e51eb6483832b9e1a0caa1a8c5d506a228023c4d2eb06fd0cae15a86f9065622243c489e102aa112c4ea84fd09922af41ae85970b36167478189f7275e26d23c4c2b5089627541968899112a13f42648489157a0dfc31f85970b3616743c18789235a27dc4da8e9d095e022c50293dd08de27fc05a8f550f59246e5f5847f18765232444c8890df1244e32384c90911236619a8f5f274d22262648647056a122619688d88657283437c84fd0896191c4eb82b5065612244f1432b8c8e13241968b9d251e173c403878b065647bc4db88b3138d1be61bc80f688970cc41bc909901ed0de62258f0906f21be4444891b1eca244a48dd47f11121be41bc844b1e120ad480889c891133c3437c844b1e12141444489d711ee1bac6eb89cf065a40da444c44b1e121be44e68fd511ed1be69d883790a0a222447c8f0b0f021e143b987cb0df1222619883790896141478790370f021e0c3c287731d3a1f2c444930d0df22772444c50506623c4478787810ee61e143e5837913b61be6198835d0df236f4085901325c1221e3759198910b362c28d8d8491030e141af84f923721adc87648338a362ef2417c5fb0c521f9c3d88ebf20350de64178379106520d627890749067112c7848881110a246c4198835165922169d8882e910351fc417c44b1e1220bc47b8881105e0cb4282888506ca282c3f2810b0f021e1476f8ebf0f9618fc84e8e0f0cf2240480088f2910b2204417832d1f5623f2440c82f08962214483882f905e112c784832d0a0a22044e08887139e0d944df87a713a21e043c287871d7e431c38f86cd139a4a6c6e1488788963c241968505105e22044e082b50d2a1a8c9898f11206e1e043c189f11d7e3a745018365099a26fc776822502161b344fd84dd099e3b7c2fa847d02ca19546ef942d04fa426a440c505089620bc19690371112221c596482f88963c2434a848716a2220447b882f106222144838a0b0fca042c3c093011ed61ec475f8901203623f2442c831105e2cb2440cb5108963c241968695090e4164820888110e621dc4df930113a12206225832d20b2410415a8b510d2a121c9898f110f063a749868885110226fc98089f2a0b3112c37590ed1bae0d7c78888811659410615a844b1e12275c9898f110f0627e474e930ca04f41048cd5017a87213c48c44fd5865a3c42116c22d06a93eae783930b100d3ea6234944080bf0ecc02f4f93865a4b2a7c6d0a321793c5e34f92ec9da314bc8464ab58a1e2ad2749c551224d2b3e234938094f700a453d4a9d88162a7234ec69d159d386617d92309c1300ac82c4da5808a3f52646d34927bd105e528841698370cdc9ca4c19a692405a5cec4fb1da12896851921a94430254a334a018a06323249ac59d14492466282826d04ca026c97c488d9cc60fba3a0c0d325311aae31b8e7a895b36c497c4379865a0d9c8f68eb7095a0de2266c365065a4d5c5ce44ad82161e142568e730f963c5a225c50508961bb435584cd056a1d047a8863f27a60ad4506832d06ca26fc9588a0509964adc4fb47418a0a2234266c935120a133480a832d27a63ae47a887fb0c2a3ea2355c44b0dda202428286ab1ea218fc48c8f0d0a0625343a0847f284e45423a0c32d0e8124667869427120d1aae28286ab1e1a140c4a68a011bae0cb478892e48d573c3435547418a063c443a0868513f11aae28188f7120e0cc43248fab1d26132c40688fd1d7e4adc81389008897141422589191ea2049c31f8c19056a1aac9e982b50a0a2784196835d206e4ac44ff84cb1ed627da355c2b527a6049c8cd838b0a0a3d4432c866121fe22543558a2113ed1aae19688950b36132c23b8f0710061e841ea806d0d553066786890494433dac7044919899a223615a93d3099a0ad428289d5065a4c4c81b878513fe1f2c78389f71ed60e54250847f028e4c6c1f844cd920a4ec448c444b9b4a112c281850514423d4409384cd129a22347b58c18911b18fc446859b268a1e1496f4a218896140c2668a21129a306678689dc9443112c266821f21fe14142438b5114423dac1ca84a108fe047c94093fb07fa28e66d8843894431414243888d0b3611dc48b87671002169c73989d3827641fa48bd37f1ae5223678689da899b3c3447c444b8a0643fc225894d099a223448b8e091e1a221a446c1271ed614147a8863f065a0ad4281837f0e821e0c3c284dd1d3a3abc44687cb02ca1a9c33c80ab0b9e274c7869474899b140c225894d056a13347c9864926261e0c556810b2336306c281894d056a3e4c198864926261e143e586790b361e0c75786a70b9e3a743a084dd02ca02ac4468a39144238cc15c92da899b1a6c87f8505090e) (ReplayFast.packedGroup 6 0x1a5435882d70ed51a165e38fc108ee27920afc10f139614144f685030d0a201c324875f0d520d6c4ec88170e6a057c0b2810b02a217cc73d8e730c6a0d4a1a8c4cf06a219ea2ecc5d917cd0d460878a4906a21aac3b88a548d57043c0a9877714e61a54194889a86a3043c524892d14ea19241a8467b821e27ba2f9c6ab1dbd133e2f984cf0cf51c6e1b78dcc899f1a8c26784a4895b121c25644cf90ee14240a9810f0e360dbc48a93f3202a3734520872d099e17a40b2816f01561f7c521471b90ee224c38d8895912a03da449c153021e3e4c1b790151d72373418e87fb0e5a133c7b8867925aa17ec78385971212249c25789228e37224c44e871b02a6043c44c471b821e1c6c80a8a4b0e5a4c3244ed37b1be1226638d93f31499224e28486951132224c0a9810f06de3ae49f9832902de17d445e88bf14b20c745318ddf25ee0af48bd80db1c9d224e28483291125226634a84870bd213e48d48c5d16a2146c31f8899113a231244cc4f90d2a405c44c48c5821e22dc1b7816f2602296a44ec4cb202a27f243bc10f14920ca443b877114aa1a5444dc10f125a234c46885091126298444c915108ea22ac05a91d714de052423e9327178d226698b811f1ed519ee33d85f2912b054c4de467b8cf6043c5238eab149120be055838b0fdd19ee33d86ed112a0dbc417489582a6043c755836f27e605bc53390ed14d919ee376810f026629d42818153065221dc324892d0cf6253451a8a6921da29ba441c5fb1e7919ee087873b0e7a2ab464b87cb021629a433d8f6b0996298243fc47f08f6248c9828926845b37dc11646c988fa0ecc77d940117c517ce2f9888288af115c26245f3821e27bc44a887e87a7166c26584770d9236cc1d885f30f1a03941e94895821e272c44a887313d5225635184a5044a225244bc487078211dc2cd8f73122d225608788fb090e1a5443d887d13961424194889313ca4bdc44a89e908fa4c044f38475016a12b45e34895821e23ec34a846f23ae05247c8919b1ed619541c589e7213637ac1ad947d0f49224e24383c108ee166c8eb891702863dca445c4cb1e0e166c17086769113043c02a487f821e21fa441c10f1396043c4f689ef158e132c4f288fb021e27b428186ed129a375c4f3487f93b227bc38d89ca90ef043c5248a7310e70ca484c482f821e24ac48a892d100f140c75347e5816a285a3c1c045086d16c66da8695044a36fc2d846f98c7e191c7a880f68d77195c3f246538d6e450c95f45b1918a374a266c0350ca5122633a8ce88897032c28590d4882b06446e8437982924ea2195c7670b51045e27e85011335043e786832d0656043c77988f9056a112c195810f022e105419b837901ee13f436391ff06e616c415c8cd6882b043c19584151de626b220ac32b06f203dc264810f0d8e47fc7bc41179de62722087c32d06560de407b844b0912045c47e888310fe043a08bc117082a1a8c252837901ee132497e87850f9619fc2ce85970f023afc19581170d460d94266909d11e612bc480441589121aec08b837901ee0cac37c8783100e13241b28f790829201e34a8509066e022c15c81911166344c5288865042e177c7ae81b525560d7c5f592bf0fcb0b2c8ce441593621054479478391fa27c420ac2b508291be62648c5d0bd218fc459867b100e1e2c41744898d760de407b832b022e1a8c1e08f0709121ff440387cb094a1e643c58db30f061f9443988b31a26173c0558f330df223fa439cf07100e1e2c264882f86ca1e9c7bc88f28fcb31742f4906e8f07240437cc3650f4d1aee19581170d46112c47b84cd056a112c195887310ee045c1bc80f709fa1be44e686bb082a273a35dc6950992142423f8c5d0d7618fc0ac92b106b6378237cc2b510e621dc26485090b3611dc3218e1123e627441ad85cf1bc2374c848863f2592273a35dc4c918a617a431f867b0ffa37cc249838b086e10ec1fe80c327f5190e23585f38b3620ba2d8c1170d4612947818ec3260512267838e0d25f90d766c8906d17c50cae195835d091223e41bc88ed09fa132408b86eb089623dc347832d1e1624343c1878511e63a743e583371daa3c1c33f810b11fa165c8578dd7011648148288c57042512261ae837901ee0ad42648117284a12221aec90706f2045c07b84fd06561a8c4f181550b620d7478145b18b620de407b84c9056a17ca2d8c44b13ad0cae08b844b06f21a5437c84c906561bac1b886e50c120d7c2d89349068116c634a86eb06e21b94304835f0f8e142447b8873056a2af44868489096616c44d5863f1bae2ae435d839d26d50cae37c84c9022e1a8c22589d7120e0cac25282a9065a2af448685970b3626dc4fc8337095e475c2378a068657241c08b844b13ae1be426486950a120de415a832d06560d6c84f8de10c86514423a87e51f8e50cc7ae803911160bdc444927523b1222e6e98f370b9e0cdc8f9859d136d222631f86b7259222cc4fc851b17611f961128d13136e16748f985cf1ba624c413546439bc213c484f82252396226c44e869518ba17a4726863f05ee322c4598ac1140e4a3c4db80c3100630643d08aed1ed227e22f9c32d121a26dc19b82b919a90cae08b84fd09921a54284832d25620df431f87831ba6314c74e87990b9e514405a847508262b0c20841179e1a0cac48282b50656)))) (q (q (ReplayFast.packedGroup 6 0x28d471188569eab205c39080f89e7b166c23591529e7342a40c64623866a16743114ef59dea24aa751cea322393cde32387ac9c53402c84a49138d1a1c6a487cec912251ffe7e8875f101a02ac3ff8e29121d3cce0878860928f27ac0878946927b043c49e48e5923a043c47248dd91f6043c46e494193ca043c4a04f199246043c474490f8d0e120c27d86471cea243c78c88169e5f11d423b8a589e23030c7ad4be1865229025eac15313b12ee65dc831117a9236e46d8efc97032f845c080eb1a013c3e29890b89e1b26bc8a38a129e170db44964351890e0d421b6c36d11f53c0e0b1838b0e621efc24a4efb842e08341f085891c3d3bd6755892c9de73bdc80a84d127713bb623f92f29dab0d8c099816d8baa0aac9b0816d09a23bd2764c10f05560ad44704ec5821e0ac415a88de8efb0d9c3be4ec387723a6a75dc46f258d3ade237921e9d4f1fac315436d86da2472592c0e901de2c925c6c0ed17193a5e9d68e9726b53a4e07b898a9ceb13ec8174e65859a042247fc42d11fd37be005804123e928165028dee9c9b36fc0654e4580ba49ea5facbf504822fba6e1cdc3165138c60158e929c23043c4844e0f85d234aa706c58d07dd37ce752815c9bdf358c5b683cb1ab1370e5aa8241167936f6662824118cd36466de8d911b8537361c38389226936f66de8b8e9b872fdc0718ce69b7b2eb40748bc69b67002c1684d9181de03846014247956e2b641238a929b17098404b90289ac326fc56c4cbf972e2f142488bce978707140e48d2c936b26d45ac8bad01da339a52bcad114ae2a4a065d10d1b8a032a4eecc6717920904662496798c232fc1208bc28ef327744b38c888bcb17943bc4cd7849a2f42664c6332419275e2c490e892db25b46278b5903b633a2486c90d13ae2d62003c007002203125f1c24317c532f6603823f17e9325e1ca8e1e98af026c12a900893af275c6734c3b998643e45e34c158d1e42925f3c25b20112f8e293874518292ef60a2907e976708e40624b2d925601c452f4ac789ce520a4eec96713ba313a561c27d18191bee27286fa957b139481a4ab989ce41aa556c4211cc929ce5aa8b71048a2ca2528c039241d283665c8d2f04863162505c2eb1ad1282687e82d293ef27dca378c9293ef27dc0e08fb918b127de59e81bf16c501a61fc806893eb27d44fb8d2d037e319a503cc6b04863322502ca051ab60f345b54a05878a0f1c5b749fb93f635b2501c52f0cd1280659e8b7104862d524fbc9f713e9278e4f18d6493ff32fc63082431aa127de0e681c318b10bc64fb82f093fb301c5c7824d17dd27864f08ca093f7319c1218cc493ef27dc0e181cf167915d6333857493f32fbc1218bf493ef319c5b781c1193d27d664f8c4103b2324a4f9cd6518ca09345e349f198c6090c66049e39986090c63249e19882090c64249dd83822d624edc0fd0de5275e0738bf693930504262463d85ea18f24dac9c913691d9e285876693ab1eac4c649d19a3631941718c30939f159c3aa49cd8f2639824e4c0f101d62f1a4e3c58b098924364868b6d01d22cc24e0c043009610fa4d8c0dd136239124dfc02d152526f66528c9b092230724dbd05107c220224dacb2901de2db24d8c06101b926b65828af509222aaa4d5c7590005267e1248d6c91f3017447c496d92da2cf40f08c6692db07540e98b6e92cf25b40e981bd169915e62bc857f193d25361e083a8921b03c40728c02920f062c6ae49058abe00dc0e08053078e4f5c89b490380a2039c06b490187ca16ba0fbc05d03ee23da47fc25f019523f61f08e3291f3051493d48f78072458a47ac5650ea923ce2b6825d170d23666b9860d1af923162c18203176522762b5903e8b0318e486940598b0201640d8489ba6e6263a15dc2390575225e6b08d72912b166c4a0488b84822f4243fd35d12f20db44c7487591e202dc4cf47ab8c8e262a3bec36111f11ce64f385d313d9175e39c84a50bae267239cc5d512cd1cce29985410bd91aae08785010a06299a342c32f135d17be27e8f2f0f8a1efc39b881302ce137481744cf977631641208cb886a34cec881415f84721a12096cfc51d8904461a884cf02be21d409685ef022e03dc0a9810f100e044448a8a41055a175c455909508ea290c399871f0f563d848778f331e7201b494f8a3e8223201c0a981111bdd17be4038239019614240878bd10a362f1c44d89250bae11c42338bcb1246249c99d90450bde16fc83a412d825a054c07b84fd021e225439c8914825b08e443a810f0d562454059810f0a121df42258695147a4a446c4812d0e5a225c9868a3e8efb2f4428d8fc1178e11dc51f46ab90ea226c11c8ecf0d56043c7c99015063a21fc3fd91991f82222c49146ab9d4a112c35586910d2a482c16b877c9137054c80a871b0e5a3e9244ccc6905ba347a449c10302d121d611c88750196201c3768bd090eb043c37688751baa08e47678b51112631bc0598bd1085a03146bc809b2839224e0a9810f1dee24aa43bc5d50bae299a0afc351099e057c43b4807821e201a43bc10f139623ec73a89ea900f02cc05c89248fbf31ac5e6824119911a167dd908f267638c20afc239021e23ec059815f0d0a432c08788fb1bae43b44f289e9055a190a342c10f11f6272c28d86ab178e1a1423a89e68d573b2c752844b0d22) (ReplayFast.packedGroup 6 0xe1e28482a305520e1c02a44f9871222bc43d84f90ee222c227cc3712691127668a8054871313e424e8389021e211442882a302fa060c19892c50c7e1daa15cc2b900a91276468810f10dd0e261c48549030205f429b818310a209942968149184a1adc3348385001a0064905849c8a5b0524428817d03064a04612438990a20e2427cc11110b1127683680cc871305f40c082650b9e060c519863f021e0c9c4378ff724fa01547a5849d070e21ac53a8ebc870f003c0be818104ca152429f85370d6e41aa1c2c18102fa4954847805484cb0994318805486bf317402a417389ca42c200fc00f0302401200dce7724c218ec36140159e120442007c54b003605cc1c48015001e1a3c7ba8151003d05ce00d885b109a0e2400a800f0d1e3dd40a8817280370d7c426835f10b6006c00780150a1a0e147848edb10a618fc794435f82a6007e087800f002a14341af83851db6466c44081470c7e042c9558df31176417c398401b91a6043c4384015a1fe003e0078535070e150c2f58547109d003e27c800f107e49e2007c5a709f2043c29a835f1f6a217c27c88470b4e043c007801f0036005429e92c90a59211e79985a7870e233c2d38847117e213e1c3835f0dda43b2423c547117e169e20285a7107f14d41c385430bd60d7c1c2800f0712006c955847d1bb63ed48518281051a46944708203242d169e463932d117514f61c3800f003e006c00a886d0c8e14b21c3c35f070a003c00f801b0a7a14d400a838708f611f42d3883f0a5a218442f9115071a20b241fc10f06be0e1c23e88bb021e14d429e835f070e11f42d3847b070a166c8cf882d8a36364a1c3c3870a9721f40878846870f22246e690a305020d7c1c4838720c220b4087854b10e120b66e690a305020e1429e8535107e20b42d388bb0b3611dc67d8d8d109e467c02a85e909f1152e0878367105a21346798477107e217a2a3c35f0a8e152c1c38535121d222629a835f0dd624e4412863f1112003c2a3801f0a960e1c00d80150a5a217c9648861121f114c74d4889821e0d7c0078387121e22fc27c88891c0a17a483e490f8dd6043c463835f121e24e628492b6921f0e1429e85350b4e3d0c45d483b878a2df2416c82d021e20ea470ccb304d309a402a488986be0e141c49448909f0ab4155883a909b216c15a882c8d3f10b46ea431b89e2139c23f843884d709ac871805482f705dc0bd831a8cc3414491b830e894b181c74d405580aa1294487805512d6198408788e08cc3198444489388cc3015428284a5021e366c4b0884d12de213c973832d12be3d448008db506e219842a68ec90d3e054498c4961821e4bc44b04d9b9bd612924b5c055021e25aa685c2a31b3631fa683c23f198a332c33a8cb8995b2fec60286751815254e087886b23fa2112450c37710dd2146457810f10a1190e4a989570c862572424c8a1021e212263eca2b0cf52e16309860f18fa32b40e08b8499ff26bc087893699fb33f467d8d050c1e341a67eccfd0c32184c6854cfd99fe33f263fcc7f0c2e18746cf4d9b8c2a187c6cd5095a6f23352744cfbb1d1218c2848c50b2675335e6bc8cd718dd08ae0ad822b227542362858eda9dff4f8477f82d2a0d74234836906aa11b143c2f4921520d53f360998fcd065e3be2841c50d250541be275907f1e4941b600c800d018e4952835cf252185416672b8dc1061d410671e90c9244e3b6a81fceff21f9220e0698882a06f1864674503594663b5c60b502f810648b2116cdf71c9e00841a982cf045940a6187810306113f6e7ed87faa0371f9c7d94c81990235140eb8b889e7f11dc79f4f899f12420c7e64db38d36393c1aa4ba39b662e8a80bc4f109ce10e413084369c6b271471a501385fe3b7a532c42514c92c5e00d9012894f2c5c25350138022002400b900aa02331841718d16962f38f493692270946002c6158f30894f38f476d84a71e62049458b8daea0174d2491450018cb246b27ebc24b19cd3a2e1368269033a3a2a36fc0130dbd3cfe1598f3e9fab00f401d830e9f8316741978d449f73379c44790da9f570bf417b8aec91f3048c47c484380e2210a788c5e7204a3c427d2c07124113e660c18f989f274e7c1364cff8c1a33fa7bcc1830a6e05f42a4866306113c7e3378e7a9be7043c45f8f45107534d6a148d3491f3065c187477d836a0a1c78f44df8a06137a268c46709a10db63be836c8d0b0cb434244cd813237ca173c1f311f106be17384cc826b04d40d74be383822f8a4dbc9b71c6529460f78a509d973c24765489d886622721c1c53924ad01ee1c1807a9ee70e1c983470d85b61c327b8c50525092ac61598ab08c8312343204a7d94fa4142754c5051cf52e2e029916e8d3f1a7c5c5467b8cf6252a4c1c10f130529d675486a6934f29d408789a69ecb06d410841af865e06bc19047af8c8e23b2268c2ad016e034c1fa80f50f5e1c6426886ce9ebf1dc449f4f5d80fa3512789c4bf26712e9e1b88f128f834bc44bd44df8d0e137a26dc7c109b62e9a26fc15509bd176605b85d8953318fc54c4811828e2042794c331258937ae1b382b51e51144628887a51bd529de28a813314ee412a7adc15712f1134e1d884cb0a2a04cc2694e2391d223ac32188f093db22a454c49a39346043c536494993da043c4a4436ba3fe0daa42bc15301a6)) (q (ReplayFast.packedGroup 6 0x2e3602d801e965f377436f8f8c8327064c1364b27829239cc17b85f2964b2e345b68b27164a2cba5c6cbaf1719420e5b88b5904922cf2840c659289d41f67808256a0e74a5c50e506f8bd210ea836c5b9012a088a835c09700c60082737c88b06ad2bc657084f495ab2a4456a8af0964b39bc5924c8f8b06323a681c1ff1a05206634a938c8f13206435386190c3a1e2240cc81310321f2c3c586790c3e0dfa831c0572321411e43786e8a07b07445af4b2781d2038c5934baf81ce2eba5c6d3b701e22e32703c58713653136566903d03b63132214c4291c0d41162c18589053140f60f08acc86b313ac9da8358a05721c49e25023823e0082357cb9308de1aba51ec029030d25c64b8810f14792ebe73793b701be2eba80ec56d0bd940666a89017862a3282685c2ff025533f62b68e508bb7155c2ed4c7f99fa342c30d8c7ea01714e41fd88baa01316542a65005844e02a2800c1cb191108e614f82a1019e094a062c239018932be11c8cae9fff08e480c4e5184723942429c23910a508ae11c90e080ab08ac02a4c8d991a0152744c2391d1108b611680549ff3405c02a4f119e22015262ecc5d00a93fde90980549833306402a4f939f260152532ca6500a92c5e58b805496cf2d9c02a4ff5847240f27f9c23926653dde11c8f7686a308e41a84fe184724432003c239000d032e11c80ca9fbb08e48b94fcf847245fa266c2390999305660a8054826308e40984ed984723b62399c2390e6504b611c812c9d9708e47654fc5847240722ebc2390bad112e11c844a8b6316c402a46538ca6015220ac41500a93ec67d880548d771aec02a4fb9a4c60152448c89100a9344e68980549233246402a4a0b94160152693cd2700a92b065608054936726cc02a4f858472440a7becfdd00a93d667ac80548bcb179402a46458c8a01523bdc77b00a93d2e85280549e8708e49b74d038472340a799d07300a93cb611c8fce9e5308e48114e8184723a024b5c96b00a9288e11c8a229e4b08e486f481f8472207a74ac2391d293c1611c90089d8f08e47634c878472321a752c2391d4926ee4dd8054819f08e40674edd84723b72292c2390a49088611c82208be308e42f847cf84721f3a153c239054d3c0611c92589083210402a4b5784722d5a623c239188d219643280549dd308e48594e8384723a0a76dc2391fe53b3e11c9044970f08e45c34ec984724fe2756c2391f893a2e11c8f849d0f3df402a4e79a0c60152735d1a900a9393e11c90469b9f08e46e7495f92be01522e4c2390b91393690e80549c5708e48444e27a13e0152709d31100a922ce45980549bf308e49154df7847249926f9c2391cd5032611c80c89bd708e48e64de3847245d26f0c23922d1376e11c91809b9b452402a4dc5847241f26dfc23921ad069611c81a49b6708e48454d9f847238aa6cdc2391c4d1f6611c87d89b27378402a4d159bc6015242dc85b00a917862f080548bbf177c02a426184c2015212ec25d00a9064e0c980548337066c02a41ab847206aa12ac25500a9096e12d805484bf097c02a425984b20152061c0c300a9095e12b8054849f093c02a425384a60152128c25100a908a61148054844f089c02a422f845e0152060c0c100a906460c88054834f08e40d341a38472068a066c239019908de11c823684db09b402a426784ce01522f3c5e700a906560ca8054833f067c02a419d833a0152131c26300a917b611c85ec98a7314c02a45e98bd20152683c7a90821057e0af928b00a93206640805499f30cd41bb40c5800e0314445809b06a917be08585ee84772b4456c823b156d33ce28486c299a332645b48d4b1a9e51846a84caf995e04b2667c2391d9d122624493a31a0e34bc33a8d6c89134e8c2448cd4935738fc4d54cbfa38a32fc1258c351aba12446bb4cb59aca31941248ce69967075c8b68078991f171c2a6400f801e41ba646c00f210508b6007822c9903003c7454c5f801e486262ec00f1d0d306600792a897d7003c7dc4b67801e402a3bec00f0ef92d1e0078e4c8197003c06545b1801e16c2329c00f0ca529d60078ff48707003c1c14a0b801e4bd248dc00f1235270e00793009367003c4e1499f801e26ca2f2c00f0bc925be00793dc8ef7003c3bd4341801e0d024b5c00f1fc11a66007869892c3003c95f495f801e32324a9c00f1e0112ce00784b29287003c60c490f801e4fea469c00f2511233e0078f04882f003c20b48c7801e3fe245fc00f232922ee007902a915f003c88f488b801e393a444c00f210122060078bea8bfb003c2fe487d801e3c92090c00f024104a6007812890e3003c756486f801e3ba2436c00f1bed21860078df890bf003c6e2485b801e36fa2a6c00f0a990086007802090a714dc73c4851801e36ca427cc81109e07640ed8b66909f2d1c62f484d8aca05ca423cc67133e33a2112c22500a9211616d8110907f282c632463193ce043c4a145a7801e12f40308e4f1c2600822a5c5691ffd151e25d8e688a8732d4667861719a114f612d8e2a8a6b096c0f2917e8a5b222c63744f9957613d21c4c4bf07da10941f74387991e33e48798d04864f043c42a415789f2043c428884506c6254c27c810f0712087c428884502ae05f40c1876b10520e1c19341578302060c0a8815706ae2152193c4f906c604cc42883271e59) (q (ReplayFast.packedGroup 6 0x11fc1f742698176367c2e7804b090e41440be848d2146155c54684270136008481781eb15a508662e78218846b0ae471e421995b2121c05d905109d2096c1278ac08177148c05d8ad8817f299c087899c81770f7405d82ff15de02fc0ef81dd038a2bf45649159150502fe05f83dd046a064405d8305090e28ec1348a9107ba08d40c880bf0432043c2e9895484d30f7405d82ff046a064405f8aef04d22874087895a84d307740a38a82817f13ac1ee80bb046a0c1427086c304ae09840be852304d22b4405f8bd7028e1bda05fc4b9017d09a627583dd017608d418284e10d8605f4245885b0972162405f4219846a09a4568821904c22bfa134c23504ae2bfa10cc3dd01760bfc577817d15220f7405d82ff060a08d40c885230882086413483c1097228c454583ed248a455a545c17d17ae44b48ac8af515262a0c5808a9f0062024c0ee913f22ee46ea518c52315b111065188aef065a2b642208487147746345824a31843209a45eb86f707ce26fe56c8b010c2e2be237bcad915262b245418b010126071c1a4452387ba08d40ce80bb05f20bfc0be824f04ba148c51d86ef95de4e0c575452387ba02ec18282ff0aed08d611a83dd01760bfc18282f90aee135e2b384d6846b148c05d82352172155c549423589760f7405d82ff046a12e41f68523047a2b4417c8a91033207a4545855716460ada2abc6ef15b108d61ee8523047a2b4405d82f9008e05f424584b91bc6159c64783eb034e07ac440823d15a213ac25d851b0dc2155c11a909e8aaf08f456884ed09d60a248bd85cc8a5307ac6ed45239522515a05fc14707d902ee05f84b901760faa05fc0bf0a4623cc56c4523817e1bdc2b88523170e2b62291c0bf0dee15c41e08af515b22bfc12d8ffb15262b4454e8093266d02fe1ee86f705f60f040be8b0915aa2b444df91a7017e148c1f38aab15ea2a7c57f8af9006a155c819840714621d72291c529017f05f48d3817904c2172c6f181e915562bd457e8aeb153e2b2401a838101fa025429180be937f26fc1ee4ad587ba0a8c56a4b239d9e1652584c3dd05462c2456acad51ac12c261ee86f709720fac1f6802d054615c40be8a931612428c7e78bd71b1650f2584c02d15260a8c0c88261154f44ac06a46f7954e1bdc548945704b52a9e56c86f7135a121c4768ad507ba12f455390a3240a172a553c3dd090e06445534ad59522445a557c595230d2a9e15982b514351bde1ee8d61135a121c25c8aa707d60fb4548899b155e1bdc28d8b22955f07f46f5825c954f0f7455388f31ac12a9e5488a9b890e26b4544c99b15fe1bde37b8a9287bb121c1ee8b09265e447401e911f1c5637e46818a89197e03dc4b94a8995aa2abc5538a8905da2a6a88fc48b090e4174997911d007a121c88f924b03fe449c4d68e92a24f238c1988aeea23f0f74584911d007a05f424688e10102089c010511da65e12f40a784b907da080419c4aaf95aa2abc1768b20954f173c1258ad5154e0bb45734b09890e12349b184b916120fb40fe833915012c2601e84ed1b7e093c27483dd02fa1234040802101520a0427584bb04fa2d9c579c6e90b9b0dac57943dd89720f74624825b1b7e0fb21eed04d008605f427584e9091612e41ee83ed27da159c4408dcf04aa1734243848b0cd213ac27086c31612122c22986ec87bb4134548848b090e4c8ca2b911d032a19a4275848709c21b0c57e8ad9223e473c15a83dca23b4c8c56c904d24fe2bf427584e10d86447c243911ca23f186c590511d9d8a473a548c47f2239035657f80d515b12a3e11e8ad095172a445478313151508f6549823d15b1447627484b909c210dc21c83eb07d2378c1305115890e4e82886ccc5047a33a2881c6151acd43fe08381010615235e09384a283c7078c46b46b98d7238e47c294130d6639a287cc6130c3e33b235cc6b9086a5162871c3eb04120fa2870d2770425437e04583aaa1b70f2c3ed802b28bd435e24681010fed435617c9260a1970eec06d845ca18734bc0e68ca0a13f12f425c848d213d43062d78c4a93f327e46034a5194a2483c01e826a97eb2fd45c750bda8ae2ecc21a80991b6242ee3598f84a17315b402381a6a16751642df938f0ad2504a4b9c8e312e542c62169456a15f238c0888972a11f0a1c132436786ce40543c092d6a0d7029c85d82649e3719bc6d78f1e92771704a0948e3821e24ec47182b51e364c744b84f1b821e238c15a897706e2043c49d8977043e0cb41b18133275a4c643c081511e3525de08788e3056a043c4bb810f258624ea25bc133096d40d68149034a01714c480546ad85b61ab2222c4fb08893e9623b8fa4908711ac4214def808637ba788d3eb04c5067e0cf8f109113055c4444fbb82fe41aa647c181191d23e619b88f89b17010c6c54263a11e098a7cccf9902ad3dce90381568707060c31b854c82f715141c1407b82f601ea288c5010a2137be16d8dee9d1712e47b944d79f323a2a25bc4b709ae135438d44b78a2612dc6f8426d9f7609b2854c10f066a256a852d07f1ccd3bd646e8ef511cd264652d810f1321428e5688ad9047e2bfa0c9c0c303252d3e0e18b4e89a723847828264879f132c1e7446d81a611b4269509f80d6008284ec2f91bed422e6d88f049ef33de40ab5089956e2bfc1248ad8975f2b4457f8243156d) (ReplayFast.packedGroup 6 0x14860c082332055135e36a82a0897b3c5c815445190e21b82220c3bd238d102e0bf9161119d0f764078666860b0c1465481c116f90c160ed8b4e858f0b1c63842ff84e609aa163cc43039e2cfa15bca071ae909a60a0927a8457022c9aa4115a8ae141c0f5842d24420aec20e842708f6375c08a827504fe08ac36e86970d3618143208007043e0b643b2833711ae3e5409d91e284571b8c26184bb0cde36c427a8bb3099a223c84d411583d6515c21682bb022a08ac0f2941e845707ac08a9457084e10b415d8405283e31240fd8ca716ee236410ccd6d21e635720f5cdd528ad06be6188c9d180635a463292a51acd06966338d5b1ae230cc95c9406822b026c13886e51bb2172207ecb592002335206acce516b233a48798c88817f171c2dd8264817321ac08788ca8107016c01040779072043c415406f80fe0082023c02d008e01bc0fd941117cd01be023825b189201bc0418a80808f011c03b8487005a1cac27484e1087e2a22023c0fd022a12ec12e80fd2172079402388f302fa13ac05c80bf01aa09f41408af281fb01bc0d2407781fa01bc03b81a591e62a0207ec07701fa045612e90b903ca07f40dd88f3090e00b43959457080a2bd45418afd1592014c86d40fd80ee097485c81e5008e23cc0be80bf01aa0a040be807711e6011c12e90b903ca02fc06a827d097601dc05c84eb15e5035627684e901a902fe0f281fd097212ec15b82750b2902e612e8df705f213b42759171231501de243848d00ee02e405f40d58152427a05fc077090e00b439580bf05f626b205fc48d09160b5403b40bb9d2a096a05cc04705f204aa03bcaff09d21384243802d0e5601dc21f84eb0172079405d926d0d862a4c57a81e524da102c05f8647160902ee0378a8104de07940168a50817301bc377407784b631240378077010736cc2bb407780de121c016872b15de26b457585710a6a4e0a037c06f03f2172c57f806f04b607e411582f516ae48e4243802d0e562c145758aab035e2bd2037c06f090e1234041936300ed020e245848720b901de0fc806f00ee069412e406f83f2121c016872b05b60bfc17a830100ee09740418ad100de2c1457a89ad15262bac555855b017203f4a0640838ada09740d3800909da13ac780827106a501be2b681a70046121c016872b02f22bd44d68a9315d62aac29283811326256404980fd00de045203bc4e1090e00b439584e9087e2a6a016c02d00ee07e404140778176121c8288077075a109c2908ad880ef035403b8d6081ab02ec025802d090e414425c8e3d266a135a03bc0bb009600b4243848d1a1500b606a8147017600b471e8083090e0f7403b40d5805a02ec03b848720a205f4212808309720fbc5eb89be80ef02ec24381eb224200b46cf80d504aa41440be848d18ba109c0418e3d0ae613b4275848b097212f454082f906ae2bfc56c8a8322ba01ac56481c700ee18747628453052a3c3458541eb817603542439051084e114206ac0bb090e414427484e10881020e05d8d9f0096121c828857302fa13b424684b914fa14f4291824f058e0f8c041827b04f2461c9d59160810713b404182812756427a041c4b909762aba016c0bb090e414425c802d03fa07ec182402d83d602ec025848720a205f4274848d09c20864016823d01aa08541f18083087a026c01040d5817600b411e82190ae6122c06a402d843207ac01686a30176121c828857302fa122c0c8866b04d208541f09127239e2b9c590861d163109a6274848d09c20f8c0418c5d0879086601686a30176121c828857302fa122c2128219032217843358881224e473c5738b1d0c3e2c6210cc0bb005a1a8c724823c83d7121c05d9051097207ac0f48304805b121c05d8573091600b410c82690aae198a134c2690175155e05d83e1090e41442b9848b0bd2148c3348191154d086601680bb090e41440be84e9091a12e410c83ef0aae1bdc2f489810102317237bc4b907de02ec24390510ae613a42708b87047a315c21e86b71ba9155e01680bb090e15cc2458662843302ec243847f20a100b605d8219005a0f841008d9f0a462b6424380bb043200b4100804b266a0bfc2ab83ad07c201dc2c180bb040215cc2d445578176367c1f085231ac100b605d8219090e414425c802d1b3e135e0ff8304805b02ec10c848709ae0f8c29181ff1c7a052c2ab8ae1162600b430e8a97075a2c6a2abc487017607fc1f185231c7a052c1ee85570c36187c58a455795be18645714523890e414427484b909c229f412d843c89af02ec243905109720c121eec3ad1ac109a624585731b3e168c0fe823d056e035664780d4847b121c56890a3075a08f210cc219276a0be405d84bd04d248146cf426984324ed424380bb20a213ac629819115de42a41978a1c843312e405d848720a20f742128219054609a426b83ef011638f40a3830a89af095c5688487017641440be848b13660eb48908bd70b121bda1eec4870176414427484e107ba110623f843c87bb121c05d9051084e148410c426984320a8c05d804b090e41440be848d1b3e09a4851855715de2bac54984270136008481781eb270509a605d8d9f04320a8c243905109720eb4212823d15a20adc2d1808b07dd086605d821915b2121c25c8a7d15fd086624380bb20a215cc25c82191d5a09a426b8b87060b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd46078908863f1a6c1b88e2705964d240978453033a17fc30485f51c2608941aa84f10b6205447258db5098612fc36b851d08ca0c7c1928337164e05240a6833f081a0a8c140827b00d6222c28984811366317456045138a3a11940ce8dd7073a0fb40268597015612f4289892b11da249426492d28a274a9c19544bd94d6132453692d314c510361318265183246c41d68b1e867f3b1419f83b1a632237219fd31906570ec467f8d5710050c7e34d86d7097e130c1b88e2705964d24229819d0c120894195831f0b5e0cfc087832d1eb90cfe2d7833f259e351219fc485065e242218fc3551c96375c4af814f0246049c7e3826b23624fc2097c3710d3608941aa84f11b6a376483d84c3097e146c22d831f025e1034192832b067e121619786850d2e4b32206c12f06e24d2434d8dd90a360c7c112835509e241ec25f845b1c4e0b2c70985b102a20af46da840d066e2c9c0a6833f07ee2db401ac44500e22cb445a89e514b622e401a8a5c888b228c44f8a1b1432287401a8cfe881b130c6da83710d360cac19f85af07ee4b3c69b43f788de11dc52d433f897e392c4af8f130b520fba195c3711c4e0b2c9a48e130d3608941aa84f10b622c5c72581911166344c4b58beb1b5a464a097c37126921a6c6ec851b063e08941aa84f120f612fc2618e270596384c2d88db5065500d6069846f09f6191c7ef90391fd600d43fd87fd1c422e4c36788a91d5e28d42fb85f907ee1214222812e8657043c112835509e2116c9a481511c4e0af458b8e4b067e25144a4846f065a0ec440187a10656251c27d86471fbe3fac085838b081a0cdc0a68cff07d63da44a0440d9292251c3238e4b1a7a053c70a895f112a34da195cbeb164e0cac67f859d1a6d0ec64a48e4b1e0e40e44a0894712be049c593814e863f0dc434d822506aa054471382bd11ba0c7c19fc13306c60cb477c8db8863f1a6c1b8822506aa13c49a483411c4e0b2c7098db511ce24ac18f86f90a0625ac4d98909097a10dc2ce934b07164aec476431f9256239c37c89250ba60c7c40686a6863f24ac49285d3073e00541b8907b097e23ec09988e702a638843b9816b01a211844938467067e08947138d1505420af448481ad065e0c7a19fd4591ac9058e47d813311ce054c1d8892b0a06005416d821f106e4b2c1cf85130eee23b4206810b029204940b1833f0e5a49046458e2114520d6c1a78e27089e03143e7826f20411036473801511f6054c3bb88ed090e145416d8e7b233639cc78f853b0b4e3dac64b8923081a132c2cd8c7915f60ebc04745a7802a0b6c49588e711f6054c3bb88ed1cf614cc78f8e730c92140c49285a7245e174c8538d2f1aca132c0a1846712461b2c49345a7802a146c3e345138a0a23b437085a71245103649188010b3634b21d8c3b111da23ec3b8891d002a1a3c41b840d1c3a12ca250cdd90dc616ec438440d8dd600521d8c8e705b64b2c84c40158762005447643b1890623ec473892d09923ae450785f5075e128449183b1124e3a6c20689248943239c4398915125a23ec80a87fb02663ae426484fd0a2617ec7a986ef124e242431f847d066e1282377c92d106e3ae46f889630bea17ec3e5891d124e3d4c8e5847d144a23e4484401591ce005477a440d88e2239c47d8153265a0e3449585090e36405426c86830f4a1eec206439f923a24ac34386ef11da39d44068e21073d1bbe48e892b11ce3a8c47d46e18c8e132427d81330a2a141c47389250ba621cc48a86e112120cdc28b84a08dc30cbc85345a78a1224ac283932d12491286264808b0dfa165c3e492bb02160e2c418439fa09623ea0afc15f0d6e09b2034c97300d2290c1cf891508de103c52083cf1395103e28292f7090e055c23f8f6b072a128408f814702760fc448790a50ac60ff44448a38879f140405a8fa9159e042c3d29026873f28fc0348a43139611b448a406992e624544e5815300d20e7c52084750a0202d42d3919b1f220e2c31f86e10dde28fc2659345079e19dc39e87a90fd60ebc25a8803081e05ac3d083f31d991bbe1cf8a410b4e466c1c5891502ae25cc28080690dc247547c88655156602d423a850508fa4adc35b86b1095a2f6c37782b9110208a447046ef8a0a41043aa891904d609cc6ef46e18b2e4a842ce84af1421169e0a385a70b2e47ec95045a792e6272c0a9839f148224540858f450e621f2c0a385a70c7e37d433b92ab099628fa2d3c91512e60e7c52089cb02a6042c7a28069104a3acc524439f80d225cc87686eb022101a64e586e116a201a40a3839e80d31b845a889cb00d20e7e739863f148e25cc282848702ae3aac6cb8a4912e2087c78f8e8b24d2381426281590b4d01a648a86e10dde28fc23b8b51090e047c09d814900d20e7c9509277122d01a61fc90ed08f614142438157168a3ebc21c8569209a42f462e825f00d231449c846ef9ed60e540a392aa8dc3291c48a89730a0a290423a80b50ba61b8423e83b325ee1bbc5ee80c728023a3a377c487267638ec89188348dc324545238a410ba611d49508f71250e365428d8da08dbb1bac9104577900e15da203cc07080e3002350cc5f1f190db61b689211e151a5e2368a188cd71ac435045c994c6034c4f3457791ce02dc4c345579c22237a292cd471a7e184c69c4523980a2fcc59894611801) (ReplayFast.packedGroup 6 0x36fc0f28d2d16de05dc2bccdc518090bb6176879482ef356c64f805300560e047008c9f02ee35b466285b7012a283c13f8d6f0af244f43a9876d0de21f3483680fb0c5e0cec16b8d1c941f0c546a74a078d2e41346b68ce9047e315c6624a038272202c0a749cf879a3c624e1c2d90a8208da4dfd0b712a51bbe62686ee933b1fdc9b549938c921a9a4c5d08d0255257e2c5925e810700e404b808292b325646d18da10c2234224accda71a1a183430d8d0e92ab0ca41978a10928b14ec299887d18a516ee2dd91c30c1524d6673936919d924b623b9295097924a60148c0324023272490cc2f183a30cca308c348193109c02280c89233146c66b490f982e42ba476c569119717042f648a991c601a2289c51319e1228e19692cc913f050c83f4895931e0dbc49f4877a01636b2439c563117d20ee41d8b7b1b020f2c6c2483b90762de41e68d8290770f1c41d486b83fe3f7241cc60d19d920d6677824b179d20c632a865b0a9920ae9c98d9a900f201c30e9036900f358c30d8ce6900344345e447e5861a055a3e7c0430ada42f23e3c2f926c91ec616c801720f91ea62858c548f07186430f8cea849309246bb477785de30823b9c2ef18d10926636824919dd1c8601e8df88dfb1bf46a0860f1a6d1bf630c860d1a751bde25c848b20110d6627683588ddf2d948948b3a8dc7011c84546e1840a0aea0aac6e102aa2f52370cf5b127d1b2e15c8e56824b049481146af840e0aea34bc0430ace06aa342cf5f12f1099e6d880a504cd17e608081688baf21c437445c585720a5a22bc60b08ae13d22d8c98513163d1c4c345a7840e0ce2289cbd1049635e226dc7e512110f3e1e784db14e2169c4d191cf0cce35a4237892a879f087c4c683cf0b4e11ec23e8a711256299c52f92870a0a02d42cd84ad17910f3e52389a3079e29c44c68f6f0f7638844a481531b5224aa1e7c3cf14a616c452343cf8a26268c4c6894912560f3c533847f0bad136e2e289a3043e2634495894909b6103c2ebc46d14bd1716523851314a616c63b889488b4f169c088898c8b4f1324523864d131a144c86e8a528a27291c4c6851310e629c2289c98d06e2169c289847b08fa515c4038f71025e2f2a2d3c50527963c6c7134513821e291c088821f021e25240a980b912561ddc538848709b62d444e144db8a0a043c53384ad0b890f3e23483ce897b290c2378914890b453c3198a0288d7058c48a4467804202960528e16889f15a435b869910e25172222c87301ed1036009848d01fe49ea1dfd08d02d10ec631f8fb8871b02d428089df20920e3426d43a39e9617a455e4387857216ba1a9cccb04822f3a19fc2b906710cae15682ab00290b8666a82e119a50c160be818104c90b1e18282c6863f0be40a781e922ad08862618f771f8a053a062c3712692066417c84530a420d3a008c371006a4f2c3e393c50bea36d42ff9349002247c41c18dc712521ccc1a78287018a0c0434d8f3109163c5413a851b04420c7c196844e863f263449f89890d5e239a110c353069e088462b8ab9025e201c5dc42219e0a4082062c7c706e24d240088dc71252146c9e28db50bfe47c41c1834f04ea3cc49c980350e6603120d0c4fb0d0106764c38467131104be43b810f0bad03161368e890f06515a008d3c527961f1c01a8371269236d434d83410a32146c0ce831f054e0044a2c8cfd1db608842b5933b080a04bc0628007007201041f88711077e050c63c8dfd22ca2b1457090f314fd04be1538e4b04c6091c14380d51016250c0a68fd480234f1401a831f054e06743e3851b0a320dc49a4834127961a6c7258db5025e06844e785731286031467480110876243c49789352526479a097c2a71d1204bc65a826d216e0114020828728ae00e4202908306560cfc72b91c4867f211c30c8386865723b407b846f13410c7e0ce87c70a320dc49a48341006a066418f8e8904da42dc60d431f833200d40ce87c706e24d241a093c51db6088418f8263050e374218fd3490d3623e4062419d8f8e146c28c837126920d049e285ff006a1a6c15d827503320d5419b84ed09e204bc99d85f11e4a464a097c35509e24d2413594570746031201ac3711c4e0b2c9a4812f08a606743048e130d3608941aa84f10b622c5c6da831f0f8e00d419b88b31a2625ac99d8dad0e2100d628d8b17044a0d5427689b10bea05447138067052e0a8c01a832d07620cfc98c8cff0656167426081410286193c69b433f821e4c640cfc46f128900d61aa84ed00ce146c1658b172692392c01a819f065e24242378a18833f0c940ce8b172692392c19f84c5033e257c5d58e62833f16bc3b2880b033d0cfe26081410c9e0fbc0cfcc0f090a242201ac4ed00ce146c4d8819d09e200d42608141028604ec32787ed061e1c441f7856f086e24bc5b68c9518b62ff465d8be31a9100d627884ed098a00d40cf892708d6119c49189251cc626cc9a580c31581067e1fb846f08ea398c5318123033d00d627684c500ce26c40ce82db006a325462d8bfd1976147c0e181c11a6e2db41ef85ae806b06742fa84f102a20af45938149029a00d419f826b2362303c2228908867f0ebc055939b286601141df83f10b2e18a43f387f10fd61ec439087cb067e03d42e48f6709790cfe484892b10d24aca01acb6d1366067c21b8e63282e)) (q (ReplayFast.packedGroup 6 0x184c6b6875d0dea31a48ac8c07194244f40df8175829a34ba07dc5f5017a2dc415d80fb0412312a07dc0bd16e200bc6038c6928ae3b2415d86e1080a35740dd81ef1a5e00dc2af8ca1227a45343a982db05d222643c88c351126123c1c940bd805e301c6348051005203ec15d8ea528ae06ec2028175017a3b246b690db1ab902f60dd81f1194244f43a987470f22369405e8d5d186a157c1c98041031a123c5424175980e17d46b2939d01ce111c493810f11d503ee1288cc7012a1d6c3ae87610e921c5c53d8d6d01f6062c6ae8da51aca111c48140fb84a2331c3ad875d0e9229ec6b68029038232842c480fb031e15743658d7681f7075c69781bb1ca902f60dd820703e236946978ca11aba0ba47fe402f980e31a45e5826d04d602f40178b7104de32840e0913d0eae1c1c85a402f84da00bc13583e7041209bc36f8d231942378411282711aa20b64290402f84d609b46348d6d005e070c42b402f83b635746b68bcb04d609b40178b7107964f6c3808e3f227a215a017c26b04da09bc0ed8d5d070231a46b68553179600bc048826d02ea328402b913d229a1d4c16d87470de23f6407d86e11a5e46ac615889883b735b438581db0e0705345b841db98d209b40ed87150e021c0c71f8747227a29ec650875183da0aea38acbcb18d2076c85a470b98d235b42a98bcb005e09ac1368d2f03b21c2c5b8885701be31a469781d90aa600bc5c5914d0ea230d48d587138782465a385cd2f18d200fc1f192111942453417491ab0de7465c61a40bd8bea02f462540d7965e242a05ec86916e2301c5e58d6501c601dc2238181005e02440ba85f5041209bc6508057234606fc06b8d2f0e2a1c4c3c986f30e1625b46ae843b081224cc1c980bd165e043401d8c3492db0f949744869980e35945e580e30122359443481c110ad21a660391a310af09bc6504835a27a3282337c61723b515d66ed82548a430c5c68f44b38ee6052461a444b8ac60e0a214c3151aa10d466b2831f8c2e33aa18dc64709f646d211ec1e103a635b46ed8c688443071c109c2851941065e0039132822b043c1cf40c5818a0454259810f042609b40cb8ccf239e199c41a8d76832f031408a821304da12cc0cb8233070a088443880108443043c0cc85730ae20a9c6778bad01660882109c10f09660454062819704661a6c724945911da232c76e8247212245ac8e78213069610a411e8dd50dae004211ec4b3021e045406281971c925164123869b11da08cc76e88cb212245ac109834b0852473c2b593c5097e3a6c514822190d224aa109d1cf061a0c240a5833712da46320cbc69b11c2098c1b88db50e6633f41aa834f0dd20a640ac82d505ea130c18f412d88de215a062c2bb018a04b48e5869b06e209d413993c5098612fc4479097128504b6259810f079e04b40628181057608c413a8273278a12fc3379097032e473c3339330832f0494754412d818a0aec08a84b3021e1704724812d28b223b44658edd04ea4bbc2b593c5239e36ec5e78d710166058c950412d8966031409682bb066e464c15d83370b823b741379100825b23b4a2740c585760454259869b018a1414096826b2676214c399835106e2371c0ac815b2136130c5f5412d8a0a04b40938220818b0aec08a84b3021e084c135804703f2065c06291cf199635dc1228bce818b0aec08a821304d607e42598047032e46b40628221857607e40fd814f098600420cbc17d0d3648ec33385711c3236cc0cb8871140639ba109c4b31c9e0454259810f0426473c5e780b308d5084e15d81150966043c19b88f904260e2c9b58425083e141c83280f70022022c83c84fd098612ec0a785971dd2042c0a884c925761fbc32380b31255084e15d83371f3223e408a84b30d360dc46da945910a20d541a78139036601fc18d814f251a4274109411589661a6c752800728ae112c4d682bb022a0dc44a1851b008a08841aa8ac70e66393c47c909a84433a94a2b89ad06e21a6c0038943008a002415d84b30896141c07b823d04ea4f1429084c309760884447896f0d5e15d24d6c69b0966112ca2b850701ee08f4518809b17663f140228a352112393c4d64a358d3612cc518809b176601147e28f770896515c28380f7047a001c087896f146a09246f68667183600440dc82a70cde1014331856301a928d68e78c1b054e3e6a4b7c09b1f8a3ddc34d84b30896515c28380f7047a3f8408787331cd2393c2e0834b1dba25bc3b5830d2542473c6b84a318896515c28380f7047a3f84003810f04ca08ec3998f25086639a4727888b1462306c6f78915055a4712518c2a7238908f67f080070dc6315c78280431cde36c43e38e19047a26b2259c69b0a121bac76986dd0ad20dc49a484b2945310ec87292a307ed289673b834b069a10a2507c23b1e49281e04d8099047639a23d4c4bb0ded1c9655b8af5153e2c048038ac88af332f45fb41a38ab6068c6748c57198a08fc6b69457005601b41c58043085a1014502838f0efe1c248dd85788347068c317c1e50575068e0bb8c9f03460be431741a382ee327c5038d7103463014192802b07160b6c61984910f52046c3928e3f227a35bc18a827f1a9d1ea60bb830b28ae1ea407b4a0785f618be1898d1c8347010c6e241778086413474a81a30d2e06ac75681bb1ae214cc2a78a0703f2) (q (ReplayFast.packedGroup 6 0x3c45b88c270f0635b404b912f051a3ebc13283e5118900be1468264803f000c6ba8077009e2f2c00f8ca1000635d406f802f16e101de1408c06809f013c00f8ca11a5e000c6ba827f0851013e0278b71000635d413a8cc7003e328403a8c6900ee07042c1820705760a043658c071aee12cc28f4077809e2dc403a8c69003e32846b6807728ae013c5b8801f1942000c6ba84050502301c10c80e7084e359203bcfe714f501d60fc803a809f007c65080031aea00be13f81751aa1009e18a8d2e804b1ac46d88f76803f000c13d8d74800702f46b2831f003e0aec05e8d65000607f46db401f817a35940178bcb009e007c07780ed19d62dc40a6827d1a5e354413c9016803f000c0128b71003e076c0fd8556804b02f46b2802719420c7c001824f004a331a013c04f004e09e46754027809e00bc1518026809f00bc5e580bd1aca007c00185f5180e024422380e320c632840278b7100a25014663824f063d013e0be803d03d2035a017c0bd1aca000c12d831e804f0a144704025803e000c12d834901262f2a00fc027003e301c00181bb00762f2c01280e323b500960dd80270576007c6038003049e331c0129405088e476a012c01f180e06ec0128aff009e015c1348ca0804b009c001802f004a093c66340258006009c0dd801f180e00ec0178b711796009406f80510eb650143ae87610886111c382870f1aca2e642028481078201d2017c1bb0575009e00f8c070376000c675802f010634bc0c48b7100a203940f0823d00ee35b412a86450ace208c66382f5186a05e404a875b1a3e009c0c34189800600bc62b80831a5e06ec0a28ceb15fe331c0c48d6d039239146504189810634bc0a58c350376000c0178043028a2e846bb801f180e2bfc2b38ddb177a1d6c9fe85ad0eba35741e089cc810733ac0ef81dd038a35b40c48b70805f33ac0178b71010634bc0ef81c51ada06268ac8ca081071c0c017c01f180e33ac5e580e111c206ec00181dd03c2071c6978d6d1942159c2c48283005e28bc0d3402f8376000c0be85f5044a08a42a6802f05ea2e8a017cd5106da3494773401f800600bc5b88083003e33ac11088e0803f000c0178b710376007c13c8ca1039634bc6e0800304f2328429d827d1aa20c5c68f82f5215a4cd200fc02f16e235b40e7801e830f276c3ae40838376020c01d8cea810706ec0f081c71ada4424650402f8376000c0be805b007a02340178083007633ac0c48d6d07ce000c0dd802f007633ac0be8083031235b42ba8186831306ec09b805b15fe072493d8ca0830f000c01e817d010604dc02d808d0bea2bfc2b391e507be0f9483f811d098a5004563817323924f3431c854c80770aec12d402f800600ec13c8bcb000600bc01d81bb0576093c66380931aca00f402d808d07822bfc89f875d0f2605348618d6d07ca35740188409071e156c6bb814101f741fc365403b83762bfc67588e1050a32840e481c51ada34bc5de8dc0805f2f2c0dd8003007a016c04683e71ada00bc67588e10392084a017c1bb00060aec1278cc7012609e400181bb0576093c663805b007a02341f18d5d07ce35b41e090c3227e3bac0a5875d1aee273461a400398d200bc00180fb00762dc402d818705fe09b20c3c1bb15fe23dc6b681c303b207dc650403b83a6070401d40fb805e03ec132818919420a246a8818716e205d618a8174830f0624650802f01f609b40018187000e062a0e8d4571d4a1c9c1a68e2c831709b4899847b28ad062601780fb050a09920c3c0fb04da33ac0018c69269a39b417340fb98d203ec5b88029000600bc13c8273194209ac8a280970ea61d1c17381871aba157c0c6852118d203ec5b8802f04f232848a287530e8e000c139826b05ce061c3ab87071aba014c01486af1ada0f2c03c4187884e01147fa40fb805e016c00180fb1ada082447b82fe81f700bc07d8d2f030e0aec13e81ef2031061e6348553005e03ec697818b03121d1413c8273194226ac66340fb800600bc634814b040a1b8461a803304f209cc6508cc71356499c3a28fd91ad9000e01785f501f62dc40018351040a312c634814b186a00cc3708aff12da35742af827304d62d245de83c11cae35dc3b9874f1cc1000e0178c691a5e000c0e881bf007733ac00fc2791941000e69780030dea00ba001cc69003e30d401980fb16e217d46258265000608243a282bb030d007e697802f01f62dc402d8c6900761bcc6b6870b0e8a007c1328209011a0aec1f28906803f03ec5b8803b005e016c142801f1942040c9a7470b8de635b407d8b71005e34bc00186f5850a328418a8fc280071d6471f802f198e099413c820919420aec00146f38c2635920c5c05b18d20b6c44c82e902ae30d401d8103003e020c13541879a5e31a40c58fd9030e35746b691ab05d20f9437940fb81f633ac6b28c69005e09e465081c10cdf00a4039d1450eae1c1c029807908ee01ca290c5211a5d15760228dc48a430ba47e28c3485cf29ec0c58d6d1b4a35720fbc2e71a5d00be01781db8cde33aa07dc6171ac902f623291da805f00bc6038c6915fe02f45b8803901f60944663875b0eba1d2437a81db1aca15742908ca103ee48441738d6d07c634bc2a98d5d03b200dc5a0455d837607bc41a4521a27a070c9338d6c83b702f45b8802f01f609446638c070eb6) (ReplayFast.packedGroup 6 0x1dac16893b510320d140e38985112a20ea0e3c3f106fe28143c08997038740544a041bd837a03a400986af0dc2035c35986b70bc6177428d805f0066143c73988450386277445686130fbe09fc4b381c520ca0eac2788355140a21fc4a041c59bca383430541c3802606f407486af13ba146c45686e1009a0e6430987df0502370c08a89ce837b05240744187941e098a074c0d70d6e017c60b8a33020603a421983be81d3004c07484ce822b370c0738bf481af004c13280d713f61abc50680e98652017a06bc0130a36035c4f1407787ee0052037c00113c243cc4f8405fa15e00ce019826504c610b4443403382ae000c41285dd089d004e01986eb00de017c2f4807718a61a44275879f00660454074826b0182143c28d81730026243c28785e904d6030403780e9022a00cc02f879f18a613ac34880770a3605cc19c801384ca0a8c187830d064a050c0a682d906d6004c93d8187054217d44af8c791f2e16341d98e1f058e063c67f8189021e0ddc4ae418992a23ae450f418784ca0a0406e8de5218102460c187e480bf17a413282b900bd020e8088c2c80bf062419280e90bd2099402f809110f6234445881551225017e0c4818701d20dac01983250cae19742f4826b04ca1ac431f81150546030c06080ab0a1e254c041815109da13c40ae801324f606f489593b3098a16344b086010eca017c1638cff031e47a400a80fb143106f69e682a10a9a3b0c89940838a1e17a413580c300661ac44a98189030e0bdc32b8265022a03a403780c10212020c13d9161279a2582041c26b04ca030c4a9810918ba229c1b580c1037a020c140814d213e3e5c0354083854226c428d8082837b09ac25d93b321a61c9c62541898066061c32e85e904d61ac408a80e900de03047b983070312130c25d8e5f029e3b044b2900b225e0e0c2c582a0831f284c087894e83170004696861923ad06260378187060e00cc2f4826b01d23dcc32b865d0d62030c2878953029e0b649cb81070dbe131480583b50705061e074806f06724f843e890ae806717a4074806f080a333435186bd1872000463785590d8a00cc3f18749031e0b6c9f093f6822b17a408a826b0d7a375c037920b20d21014132827f0d4633346be818700021b143f087590eb62b0a0c3c6a318ea320c2ed87e10eb21d6c13e8bf082eb1f2c959411581d21bac1b940fb88de1d02074c5e904d603a407d835f0cbe1a5473580c30bd2392c1a78b6706aa146c7d59067158d03ee1af80e90cbe17a413580c3022a0b240c18c5d1f56419c287869512a639ac132851b086e09fc27480fb189504561af80e90cba197c037900f0d2a39ac2f4826b04ca143c183913b09da13c428d83370286053421b827f20d24f3413b90a50a9a395c42480ef966e2e1460740e981d21a540ab85e904d6030c0098e6f06be18dc287848d02b23d041aa8e6b00de099439384f50842128c07785a7029a19a41f8852f0c821b6424240ef8a1e01bc2f4826b01d2056434a848d09ea1084251872704ca0d541ad81570186004c737835f0c6e3d0415180ab01de19a413f856306521bf429240ef92e6238c48a89cb148612f40a9874081d303a41af85e904d6055c62e806f04ca30ac89d80ef067e2bb2077ce6b06be030c2f490670a362b1a074c35f0bd201bc1328c2b05720ce43e888a881af186400040bd81ee13f43e440918bd2000c151810f1142215203bc5e905720992037c06f0bd209ac132807706be02f42138e5b232e0c0c17e813b028e44ec27690a501ae05fc365822b0121035e06086cb291902f62f4807706be39ac28d8ac7191644ea048d113109101de0a48077030639dc4a28a0880ef01bc2f4826b04ca0a8c06093ef057201dc0b481470292000c08580ab1efa0c2432b8091017a16bc06b83430c85035e2f4826b01860304132884f22261ac40bf827b22c24f342a640bd8006143c23f8dd717621ac421084f509720fbc895837306d6020a048c63f021e03dc0aa84fd02c21cc43df84c9092d01de0a38149027617a400180c10a1e121c78488a902ae006c5198c5d10ee20c40db88a720fe444c776807681072c3c585860f161901be2f48265000601bc7d78de5232e040c08e876b215d01de088864280df040400e848d201617a40018103227609ac132850f057203fc080848d002644cc1b9840d0542182c7cb89c6809f43dc67481bd18cd009e8e5806e803f2e941228c848007142436e4001803e013c0008d5100ee35e4376800311ce242408a80c5116611aa001c01f000235448ed810f009e237c001808305720d8c013408399d61e0c13283751ada08046974003800635d400f8d5100ee043c477804f11be09d41438ceb0f060aac1ba8d6d1a5e1e24105886528b501de28486dd002a043c03b4001803e000c1ad80830a121b7400a810f11e21b34413878b06f60d6c001801f002a043c47886cd10421f2c02788df1aea0a8c195829505220a2c6038ca1198e099429381910e0225dc1988d2f1e0e07fc0008b708107000c6ba91af1af1013e0dd801f000635d402780150b3a35b42c18e570eaa35dc412856512562d143d7407786ca23c2027c2b10006188a013c0031aea0a046038275198e09ec65082bb0376007c510857b1ada1abc013402f808600ba00fc0bd000635d400f8ceb1aca03bc5e580e9180e)))) (q (q (ReplayFast.packedGroup 6 0x16408788e900b20d9415a837b03861e0203dc6eb182901664c282fd02222614491894102a60bf453080c51e12297427e84c90606292c1b7871b096e3ae480a84d9075e17d43fd87a500b208940b78f531322285474d82b9032229647978e8680b32614491894102a603147848a5d05fa298418190150e5a21e43dd87a50ff63ae426484b70afa1c6c345868909b239c41b784fd05b622e445a80b302c2042c086807b03760cdc02c86770926154494e8b9a80b3132425b863f0c960c2c3e682bd0ea60164191407b899201f44518f890c9601ea181c94105fa258c53042fd818a1bac0628509130a22dc0ad88252442292c4a0904b0ee21cec51f8e9d133e234c52c82e7a62a1792062c9e5130a054c52f80c51dee2982062ca5f130a0b9c28380c514963ad46cb86f9147d03164c28a5f12461a6c1b880c5162e389c112835509da056401a8a3f185646dc32493cb1362302c069899085cf261452f8923102a29620adc3710dd6000c412856902b5063e0c882b904d9062628d8b7680fb0b9c03e82fd021e06244d786c7060601f408789af05fa1b1c18b9384831301f408789af00fa043c1958a17063e286428082fd121206240c78911143a3c2450d84832579062603e8153021e24241958a17063e28641d984750a02136c19f82fd0d8e21248e58189202a1c6c2fa87a509b241c46ee86a1253a173ca00819b044a09aa18fc07d05fa1b1c087831e867f0bf4363807d021e11f450c831f8bf60c7a195c2fd0d8e044403e431f831226ba18bc5f503110c0e50c85fb03110bf603e810f0606285417e8a17143e136c484831714364cb450e8825000618fc2e78472862f0bf403e810f09b6287c18185af259e141418b86eb0d1e26a4256895506722efa18bc50500fa043c1818a1505fa285c50e85d3062e3dc400043178ba611c446b86f90716417c683430380fa043c17e8a17143e0c0c50e85090dd6000c95b85cf143224243a189ae860701f408782fd142e205448442fd80fa043c50f850705ce375c23f86eb143a140c17e830301ee463424184c9135e0c343ff818e861b031401a430380fa043c6eb86eb143a0bf40938f6a85fb043c5088651081e286a173c07d021e285496785af121205b623b891680fb05b42848951065a0b9c4ae86eb1d4235cc03e88df1d8a147449c893706fe11949e4895685cf254419692b519fd05b64ad8951065a05b44ae8ebd06ca209c3c58ec506f905b64ad893712a20cb41b1813325ce238c74c816d006a253a164d245246a15a4282886f09590b1e6738b59078e3392158c039007a09b20eac04f1912075462042ab88de2622134c26d1ffe0992125cc2703e60a6a11ec07116ed08ae11382628443423c107421997a247740758b7684270ee425241f7827239020f0c137023a053a0edc073193507660be81810025074e18a83111921073e76884410249071e46c8000837b13d435a8f84832f480c40f40cb819635920c3c37902763a320adc69b0941048e125800081d3000460f823f1841035e65c823f19a9032e7eb8bc680ef1754000405f90fa217c7ab40138026017c875805f01ae10b48cc405f80ee035c35986b70bc6177401982db0026017c21980e90d72151c245823b057606ec09180411b8a032c0da872482470aec18780910d5e07b437b40e981ae017c03b80e90d661adc01980130a1e13b4792830f061a13341a2800722660a743a882a080bf1bac06b86b30d6e178c2ee80330026143c1318a570576017c7c7812302b223e419b8f990612008416581b3027201fc48d90e08247143c01980d70d66004c52b86eb00be3e3c13182bb0d6e178c8c48355227609f416482cb14ea0cdc0098263057600cc1878123077a425a091c123004101de37580d70d66004c0c3826304fe01dc278835500bd01de0c3801301d21bac131827f12ce0aec52b80d70bba182c29f853b0d6600cc28784f5032e1094456805f1c96056c48d8077021e0d941b1894a832f061c28d8974830f1bac07480d70d66004c0cb818709da08ec13f83550b99061e009803301ae108c3598ea50dd61774305858f0d6e143c27a8db11e4a0c3c186815d068a0a5c19b82ba81d303a406b86b30d6e178c2ee80330026143c30381871d4a06f4702828101b208ec507896501221534807815c837b1acc75286eb0d6e177428784c1097e12e422b8db11e4a0c340ae82cb0195061e453847b07f21bac06b86b30066004c13182bb050209fc22e84c100be392c447894281d311ec06b86b30bc600cc009850f28464e1474d84c109720ee422c927701b203a445687df0c262772074cea51e4a057480780ca81af00cc009826b01ae000c7d788a7008a03a46e2942281d3099413f89ff06d61a54725894281af03a400180d70026005413282bb04d6001c89989f90a36278c1fb80e701162802074c003021e035c13282a300262ebc13580330a1e0aec003913313f20cdc28d89e301d21ac46d88f251eee2ecc82b8a01008a039c1f58e2281d30cdc28786c31ba61a4487e40d7a83e004a02fc36b06e6259a019c03300be3d5c009869f21d5017e009803300be1a54348941f21d61ad482a8ea505ad00ce02f80330026143c06b86b70d6603a40c3832b189e1ddc8b340e9802603a4019805f0a36035c35b82a30dc21abc0de8433108a0fc4192850f1d4a) (ReplayFast.packedGroup 6 0x17b42de842f1ca21ccc00382bb03aa1ba413e81c483ab130c6f38ead0cca3c6c3b588a8835706ac017935903aa06ae00a81ab005e023c1438f091d5a08fc6e141c5884a0e540e28058850f14240d5802f011e3c24243856b1d5a00cc5118df3282643ac71c86b71d5a00cc0ab8487155239cc1cd88af0ce60192124c51b115908fe5fa811301be2ea428d852c83ab06ac0478ead0dd643aa0d5c02f011e15ac0038273234210941ca81d500b100be047856b000e00bc02c872b074a1094217841f035609cc0eac015038b11dc5b6811308ee300a0d5c059115a004c6e183cd0be23c3c4ee4115990a09045d2407380e63102017c08f0ad600bc2129051000e468406bc51b21d5032635b90ea805f00bc06b842f0ad61474066808f000e0aec06487f70302170403740d7805e0e64217808f0ad6001c06b8015057606ec08a828104e609e43ef88ad1b8603b45cf866f1749045600a80070576147406681ab1196045445641ab89da004c0c080cf20b6222a08dc64701ed035e2b5802f085e14740668399011e001c0d381ab03fa0e2406b8cfd0236001c13e86e90dd9046e00381fd03f200541f790571b6632b40898b2901c62db2089c0e701be2f1a06bc00703fa0e240fc81e502fa147435b90ff01ae399c42f869d205e008404f84ed0472221c1b940d78bba001c44381c4819b13ac27990ba8193103c52b87f680df12e4245888107dd00be047856b000e3b3ca2c8a232342421c82885090fbe22b428e86b70c2627744438e5d040e305c18790ae800f01bc0178007011f0114219856b075a3cb40668099013a5164511887d1ee9010e1f68058800f01bc0218007002a243404b80d5058e016495580dc808700bc858806e805f0354017806f011e0324021852903aa08fc02c402f805e3b2403740d5855a0052064c08f00de315c851404380de023c021802f28ae3c1462b8dc5085636c4000806f005e109c29f80150af20394047840501921a5c79480d71912159c18280d5081222fc14d40d585f20c4a064c2ad01a9023e00a82ad04ca023c1438ced000203243068846819301bc003808f019206ec8af40c9805e01bca2b808f0b12420c132828517ee014404d8fc5184210140008c4f0ab200a40648ce500fa07d484a82e926ce32cc3a683c10f2e0e4c6e491c4811f01bc017826501923394627809b210600043bc8c89047e01640ea83cb07920f0ca2b8fc500fa10ac610820d0226466c152808f26ce150431686370e8a3ffc66987690676488a047cc890ac60c9456b8adb0cd20bdc6698319011d044e6108c4f049212a48e282ef01ee3084627802904ca00049b387450e9638fc394811b0226471466985630c6e323c8a28cec854b158c62782db05c63f4c669423f80de00bc23f9456805f0054000806f121a025c11f8f051b8a134c8418045005e03c46728ced1c120a143c787791e4e322211fc549078201bc00a890d012e00046738b6d054a08fc7e28cc318620a346b38285193a014c9a687570e0e51922a4c06f002a243404b80590a923c1465a45498a920054037890d012e03c478290828a930054486806f0aba0b1a2a3c47719cd14de43e85368a7f2d6411f8b548a6f143c36145278cea33521b0c0a31ee9069600a82ad175a338c0598577123e0d8443a406f802a26d42328015055a4772011c2111d4a515c20e842b080a23fc0008ec900de09d47008023008214941788b6f15fa327c6b78c67186606948a285590ea61d1c0c682db05c634748068e2c80df27ec0378a008a4b18345b98ca328c2357a290c68f0d8511c62388ced0c3635ba0eacb5903aa33a228fc3012025136e136856906810c4e1898cd2899b0a2413144bd81ce2fea25dc5850b0e272225bc89d0967146c1f344a18ac224ea0eecce716da077469544858942187424244a58c1e0002250cce70c22359a242c60f19d9077e5e18c9e839b077c0e68c88839334b466a81c9192507561e58ce4809f013c0ea8c9e890334a469583c51a5911ce6738ce9078a3392238c6110c1a33a2235cb731abe0f2c6b74459969a326c1e58c9e873f0994835839e85c30b8466f439f8d6613d21a0c26d2492098a186d1fb00b10b9e12e843a82c71e248ee410d8766016200ac10d02c6245400a88e7061a04340b18915002a239c47d8837123a0e7c825882500061bac39d899f1d3a234c1738924821b043447292f111b90436196810f021a0d0447892b511b90d06471810f1052056c47792e711b90436196810f11ba04cc08691ed11e1043608788290682043447744578b2e166c2578058889f0a341408262888f17a437641bf9a6e06fc6554443934a043c53742118faa084403e4441859639ba214c30508660e12207c7f7081b121c016872a881318d431d830a87cf28141dfc3f100b1024629b817d0a92198c04843bd92fe043c527437d89c613bc360437b811601621bac82500061bac2b4869886db146c5c44351845220c21a6cacf1ed90d261fc8343a0ea016219fcc3d00f90cae6da837111210c7e2658f871c16210a18bc18916d90c0e0c8821685fb166c02c41c380b23d1c07b85b082c30ae403e40c58ba6000202cc0591e320ad40878941018a26540b092e711c503160628059021e265c42e882502b618fc4bd832d23d1058602c810f0f82031402c810f132e043676a8034818b)) (q (ReplayFast.packedGroup 6 0x2fbc0298c0880e7502c6ac8c65193a359c6018c310abe383c8a640318b9e00c40398c6518e6359c49482e9186101ce0738bef1812101c029cc01120a2fca018c4bd1a5500ae00f802f000e00ac03c803116e6357c039855f00520aeca2b81bb03e210142168ca31ace014c1e3945f071d01ce0178079003e015e0398006806301e4015801f005e001c0188073005e2dac01b855f1506007c00382bb28ae06ec10381f1086a004c5b18b4d1dba16f47928b3505d2453402b40318056007c017800701260f9c0578029057606ec10381f128ae101401880b705d2356464e855f00a644dc7369402816f00a401882e903b600a42af83c71e7102be03c802f01260f9c2b0802b003e001c05782bb03e202dc0649457080a10d4482851d159230740668f248193300c61880971f8902de00a80e715f230c47e29457013210d40098ee8815f35646178041002a039c6e28c00812701e400f88ff000d01e60158001056e090c666851b0002090c3078cc2805731ac01584a513c6146c637402b805e318c59e801f0056001a039c8ff07cd00ae01588ff18c900ae015807917de09e415d81bb00e501e60738014806334ac6948d31120a324a00fc093003e02bc03c8031000e005406f826f04e22fcc5fd831517fd024e00f80af00f200c40178007002a0aec0c480df016e081c0f68bf321e6301200fc079006202bc00f809317e902be03c80af006200bc00f8b2b000e09cc13c844f04fa1f7c4b38015057602dc0dd80e30482045466090f3228a157c6de8753040e1d1c3c884cf203e06341c9835305b60b742478cb70192152a071c0b718c631048798dbd040e0c542674079800e038c5c78279000e038c5c7802f178a007c5cf803116562e9402981c102262f241e58281179a01e48a241138062007c5cf8ba50382014c00380e3171e00bc5e2855f1656113c5e6857f03621d4c3a3818d0576081c5dd901f0225038e0178bc5003e2e7c2af80af00622cac00382bb0376038c02c83cb179215845138207174a2eec0bc914d179a09d40c5cecf002639420bcc2eb02270ba416e8bcf172e322c5db40e3800e0aec0dd803100a200bc5e2801f173e157c0578b2b0782038c2b081f1040e2e945dd945f071e0e44202848f1be63b645e6914d05b60bac3348bce81c7001c15d81bb00620144017801f1656517c0578007006200bc00f8b2b178a2e7c00a82bb1792038c5e781130fb6101493580d681c706ec2af80e3031a1d1471f87d3174a07b433a8bba81c706ec1758bbb03da2e9489887530f22193471840af803e00c400380af04d6005406f827313f902be00f826b0002001c1638014803f001c00f803101c62e94029802f178a00ac15d81bb03fa2f243e983cb00f31d5c3838078803f001c01880e3003e062c076802f000e075422c802f000e005415d8071015e02cc05b81f9047e356c0bc8c051a5a3314140827d08d616e48a287530eda088c19d8763213a1f6461982ed1ae108fe0178007057607e41e58c011a5209f418a8d4a83ab0aec0fc8015016e02bc0ea8c9b17e6327c649828104e609f43ed8ca3190a32643c785b90eb2088c19d833d0cea32443ec8ca483ab0aec0dd8015015e014c0ea8179180a3314140827d1ade16e48a287530eae1db4383822328ca1d8c84e8c3283ab014c15d81bb002a02dc05787d321e61d4c3ab818918021db43838cc1050209f4a328d5f1a9630bc2dc909d04460cf468c418b8062024e06f8014803f038c01880070002007c049818b006200bc003801f03122f120c5c27503162f343068bc8831709cc00a817901be51845f94189802a037c1398c0082f3005406f82731809024e0768006803f001c076802f000205e4071801f006251840494179978a091466040e38c5e001a049ccc5048a2f22018c0e31b86001c15d81e503f22d345b1803100af2cc413e818a8063001c0718dc3057607f45b781e5169a15ec0178b6b0aa207e45b181bb1652005405b8b55012605e453983810062389402b87530de206245b9827f03170c545b441898f221db40bc802f16d60e042dc906d0f9a0cec1628b61213a1f6459a8e4716e9038e0178b6b165200c45418007031209cc2e08b3103163a0c13a826f16e62d3400a82bb01c606ec0fe820716da2cf45b1855f229a0bac17482dd16ea2cd45128b6083172ddc01784b283132ca40178007000209bc0c48b6f04ea14920c4c007049a2cf4076c1fd057500be003802f000200540c580ed14e609d4139823f031206aa076c18b000e00bc07682e303aa0a945e342e381da062c0038015005e0004163c27504e608fc0d582a58a362f42076c01501da037c152818b000e005413981ab0a363032152c01501da00bc0c58c3b0a3645f20eac2bb04d607f400a846503aa0a04625428785f6074a11fc1d50c1e2dca0eac0e701da2e3a0d5cb6d0226300a0c5c18b000e515c2138045005e380400a8a0113c6039c6e289f8832f065c2d1886f10fa1bb20cbce670355062ea2b84270862001c0be8c490ae6065c0c58e670dc606ae43e81aa83170164a2b84270ae6001c29a80751892005401784771896062c64e827f062a35320e2c6d309ad065ea2b8dd7032e1caa0d5c51b0dda399c437408f8b362772017c02f035651641ca8059002a109404784770dda35aa047c08f002a06aca2c802f0ad6) (q (ReplayFast.packedGroup 6 0x2c405680fb000a01f4839811517f100161b4846f026616741978fb31f9a04d431592b3064217dc16182c1000a155437f411585720644266948481f70acc075807d01162db2079c46f01a603ec07982a3056601b403e833703222f640f08c5d172213345e94113817e043c53380b50d5600444a4813302a619f423a89a30c1211f41d98ddf20ea0344a0083f302d62f7c39d873f0f321c7c209861101e9004605f810f1292054c02c846d1346044c53380110a362e9c7148a52802302fc087811314ce252402c846d134618240998153002211840688cd902d5004602c80bf021e11dc2658949079e12fc1d7801114a62bdc53b4113817e043c4a4805908da268c304859b08ee132c1e78507042611ec33684bf075e00445298a7709062c4499080f681c702fc4d3801511b62522066c0590dda375a064c47d00b102fe4a480bf134e263496182b5002902fe4c6801512920d8c099832d0f4e3e9c3c080591c423aec0b88f4f134502de6aa8c6105ca345a057c2290055024e0e481cd03be33a203ac1ff0b9501ce2a6886d088101069a4822c8057098c015939b1a42099429c80bf00820a6414e81b9012e01d4a3990d101ba3eec95580592336099413185450a8214e45a38015017e01cc23b8c1b0b7a150484d836b28a901ce29c85bd0dca4a3425b404184c600ac9cd8d2104ca15142a08539168e005405f804100ea0a6c0dc824b01260b540a387d100e5024e01580bf0082098c29c939b04ca01d414d81b9049615142a08b470b7a051c1878095244901e623a846f133101ce4b988e3148e2054520404184c600ac9cd8d2104ca15142a08539168e00542de85cf012a0104108805703720cdc16a93bb0ed625cc471892d139629048e7874311aa115c521404184c609942de802b012a0eb49cd8d210a8a150429c8b47017e02ac02082d906e60b24923876b255644cc14d8d8f21fa25c44b988e3239e1d7c1e7404184c609942de802b012a0eb49cd8d210a8a150429c8b4728b200542df80bf0b660cec1b8809302d201040398dad1f8e0b6c737829b057a06b40dc81bb015e36c425c8ad11bd208743ae874900f2146c5508a8701ca2ba2057c54504c615041328539168e00ac6909459002a02fc2d985170a321a842a1821d0eba1d24057847508de18c41918a78815f2db451e8c7a812b141425640938a8a098c2a082650a722d1c015939b1a4251642de80bf2336024c00480971cde0a6c16a81b91b1e2102049c54504c615041328539168e0dc4015939b017e14c40498a81012a146c28b8e3b068a4fdc183897712e6291c5248eab1395025613280bf04c600ac9cd809320ae14e41f5928c812714e46c7829b01ba4aac946402b84ca098c2de80bf0bc2281c7bb802a80f300548df8059125e2db427c8071147901d66138c870bc101ce2a085450a72025c7e289b31b59015e10b807d00a71bbc0f18acd207a2d0a028c5870b061182018c20f067d00be1368265005e311c841402f80da001a013c085004d00a6238800080470a0c3be401f99ea0f2c67d4007806200a40038023003e00bc62483e70a36071a018c01f000e00bc0118c4900ad00a60178007003e008c62483e7005215b42168ece8053001c00f802f0046312413f828104ea0aec0f281bb00ea0004291802916aa2d8c5a68b6f0b6e025489887530eda088c19d86e70fb219d45ba4029800e008c00f802f18920f9c15d81e5000209fc668807500f20144014863b03a500a6003801f004600bc62482bb03ca00040188dcf00ea01e413f8cd1050e00bc003801f0046312403a82bb03ca000403c82750376014c014807280a31b8c2159456805300bc00f8023000e312415d81bb03ca000403a807900a600a40038023003e00bc62483e70576079414082750002148c04a85b70062373c028827f03760cec1a7822305f21d74490851b0e0a225ca324029805e001c00f8023189201d415d81e5000201e40188dcf0502148c028827f19a20c440178007003e008c6248075057607940008079037600a43c7877f1c7e1c243e984591922519417c8c1c80f301e469640298052014e6ad81a31ae100a60008029062a326a018c007003e09d4011802f18920aec0f282810002148c13f8cd100ea14cc2b8819902ee01cc03c803100a501e66949461192501ce6609461190900c604a803080a7008c00f8007057606640bb857103ca1d4c3e98675194900c600085b702ee1db43c8822306760cf40148ec71a3100a6a308e31192243544de4023800e00a413d8023000e00a413a80311402005414089f901ce278c28d941e806315840c54023803e00bc01140298052001c137802a8053007c01780290047008c1f34029803e00ac04d802f000e0aec0dd820703e200a45b58b3d16e62d8c5a680370abe09cc598914d05d23f1459a4029800e0aec0f882070056007c0178271005234c465183151aa500a615d820703e209c40148c5918820c546304029857606ec10381f104e600c447f80010ab200a404d8fc500a601cc392914d0576081c13881f11926326415d81f128ae04c421581d31d4a026c80689c280e7026c7e282db182e1f4431b807905d22aac03940798c6e2bbc039cea503a20d2c16b4053805230045f98bfb17da157c8a282e9230900c600a809b1f8a00c400085c10ac2504c202807301ce) (ReplayFast.packedGroup 6 0x5f400b800901160054130808f030e323443e851b205e223459288af06c1023e004801702fa15cc719804b2222414478490411bea022c130806f002a0a8c47e89b480df052409d90511bea3c24025857322224104719840d02fa002403781fd001e168c361885b1bfe18e4454832905c101be0a490511bea012c2b991111c663c2482084af002a01e4037408b8d7a1b0c28d819680df34d48eb89170a3619d46b44017807e005c2b990511c664444784808b208100967708c30802f00fc00b8df50ade3f8c72183e3004a01bc35b880880eb121c4df813708ce09aa037cf0900120254454814d04d61f44013c22527c1005e00b814d028e0c3a00bc01725b2051c7c84017a23600fc0048027002e3e4c85080bf04d5009e01f83e30b6a0ea4286915b0a66374c35688a8802f00fc0048f93002e0ae4a084017828e0f6c01f8f911c8614cc00a801700da0024113826b184e027422e8079004e0b544e8402792e6238c5208a43146e272a012c6b1101100260378009004a09b40138d9f0ae6001c1588ecb21bd009e004806f004a2384136800705620c142848075157a10fc84286c31b3638ac2b8802680eb001c0378009004a09b46f18075002a142404780cf195e3ed403c851b0195033e0378009004a09b40038de305fa03ca047c00900de00941368571001201bc01288e10a121b0c3478dd3000e09b46f180f30002069430d828b1071009607d800900de099400386a3004a07fc7758d0305ea367c1538b57274639cc67280e9092203dc08c8cd2804b001c004806f04ca378c85180750a120094244407580de002428486c10d2a01d474088a480eb00240378512801304c409185c1046e002403a800700de142404786b3019e122c123856d034e21ac0f487b101aa2b4a047c509000e048c098814d028e023c03a806f1a6a15a435a80cf1ac24452098c07500de3dfc35b806f00ea098c2b6800710d6023c4008fb701aa149a091c06f00ea142434a81230ada04c41188a8f1f1e1004a094131800e01bc03a838502461c842b6803d004f009c0d3412380ea01bc09190e5011e4414003801508ee167402c808b00f9048e34a850900ea01bc13185c10246504c2b4851b0d7d048e047807500de441408ac47f05f9023e0378075070a001c28485611bc6091c13185c1022a504c20d808f04620d1c003806f08f6056c8978f7b0fb9023e003807500de378c13182470a12023a08ac07500de001c6f190e5002a11dc02c807500de001c6f182470976022c72e4075800e311c0038039002a01bc284945703b2004c2f1842d0866108c6f18075005a2ecc3e78099037a0ab4670402d9bc612e401691a708ba016408a82a907ee2be208ac4ed09d62b7456f83c515e102e60718262811f033c359910a803f0fc402c808f0172007c5ae40b9878a0f345ad408f87e2023c02c40b1878a0f2c5b6408f99f62d7c1e38cf680df01bc04780b10026515a047c08f00de04c2047c06f011e02e4009408f811e02e64798006811f023c03780b928ae0922047c06f017243ac47f8d6a80df04d415d8113011e49ac0378d35040a001a037c51b00dd023e0378089822611fc02c859b0172245a037c113026a09d404491a105761704139827104de060405c85091ac6166c02c902f01160fc40378e67083e0e640b84089830209c408982bb026a1704139826f04ea023c05c85090bc615ac0538d630b36016408a9243024602248cc86b302d104d605880b901f624644f940fb81363ddc003408f8576023c005800d001202e407d891702270aec104800681f7165c46382fc811f04d407d9457026204d407d811328ae016451180b1251a023a098c0b104d5044e07d81350172515c089847d1159044e23e811281f704d4138813109d213bc07d882b02ee02e42848f430d8605e428d89f282f30bec7154177826204d407d827304ea05dc28d846082ef04d48d0856b0a9e04c4250926b2232142427784e91e8609c44158d9b04e609d413780b9077611541d9894300b2040c5ca8d630b3e06ba098c27304e209bc13a8181026a142423184b907760ecc02c8131234215840b486b321cd05a60b484f4826304c41398275016204d4a2b8463076605dc28d86bc82ef016483b859b25b904d623d813482e307642f1887d117605a64458238826b0fe409880b1002502e605c805908ee0052098c27504e6117a096d121000d048e25c90e2822b504c74187b682270aec0fd81fd1d6102e605c82ba80f311bc23a8079021e298a07dd0b306f903ce67481231791038e6f18006817f09d462540b98116001a058c2bb002307ec0034005800a038c4d186ed21da02fc4a48153021e005400280e313461bb45338475016a1b2402c84cb0b3602c4008838b23362d14085863f1e8a3cec33b4011817e043c00286ed0162141407189a3002a299c23a80b50d92204400880590b361aac8ea80b9021605240938a95148e4a1c3fe8fbd105a01f48398e331df502e68cd8e9f1ce638cc5f2838709b502c605f810f000a1bb407189a3002a299c23a80b50d9201642cd86ab14e2070c8a08ab1071a4b2452391d500fa02b608583b08023299c404914106b9001600a8011129202fc087813302a60f3c46688c90172044c6eb847f270e268c069884b08de04b439e873f006a1f2c3ba871f1ec2294c1b480f30156))))) (q (q (q (ReplayFast.packedGroup 6 0xab497d806d1ea90e760ea8b44873707548cd43998a0e10dc417843c872f07549e84395810200821c9c227018d006600c800d018e0e121c8c22502c90cf60f6833c871f365c0b2422b98ba08aa1c6c48d09d213b480280208713138c82143879166059218cc13906310e062b68fdc86db191c34041eba0ae01620e2c205061d03ee0d18058807700240f586ed03d6001c28d801528ae07ac28380fb057600ec7bb820903de321c04e8099038a13d425c8baf08660d960f4847715f107ae0f59457085a03ec15d8011283d0d860228942855315b4154825686bf0994219826286bb069440580588137026c5d94353a0fe16aa1a8c5c104950d2e4198bc0868f034c441902d27fd0d160f4801700b10cfe052851c82c719240b142f78bfa116a0cbc00700b2070c4d9418d87f20bda0c5c0af032249c20c4c2370001008e438802282df1e246b441238a121bac091882482d70174046416582de062c00a8165032e062444380050ba605ac1de818d01a60cfa0b5c165032e05bc0c58189110e00142e98347002a03a41a5834512f202d408c82f50e7606340aa813306a205ac0869030868b05bc0c580e902ca065c0c48887000a174c1a38015056a18ac3f9878b275a06320c4c165032e05bc0c58189031a0d141de80c901d2047c00283518ba6132c1a380151f4e25e405a811905ea12c21a5c16f0c12062a08fc5090dd6182408f4345831a05940cb834702de062c0c48015068a001428486eb06ea000c08f835b0b9e17d475d87430fce25e415a8626868b00540c680d302ca065c2e9833f8e8625e415a8e9682cb0594052847b077a0cfc0c6416582de062c03d8005002a06340b284cb0b360cfc1de83f902663e9c4bc8155023219dc7ed9002867f11b400a4165831a05bc0c58015067e0ef40b2835b1d761e041a2816f03160cfc1de8015031a05941ad8ebb101a375436d80d308de01ec00281190d4e300c13e848482cb141c0c68133002a05bc0c5833f077a11bc03d800503120d2c1b1897902aa212c28181190e763a7475781650d4e1aa405585cf09b21a0c21e843b0f720fec0de85f50bad0d2e00a816f03160cfc1de846f23f237521a2d30912f10cfe08686091d3505be00a86c7067e0d140c6836b02de0ef40868e9b1c0a17d406886cd1b964ffa1a2c197067e0d1c1a280c9077a063400a81330cfa51ec4bc434788ea00521a2c6c706e60dac6a6433f867e1b1c00a837306d611dc6a6433f802a0cfc1de834528f606321a2c33f077a25e400a88db13b10cfe23d8197067e25e400a946d03190cfe23286c706ca0dcca2a433d80e211dc1b68b6c864f202c262808d03a10c8e15c91dc86431a9c002431b8ade083a18cc1a509890c5619c904114650c4e0d181e886230434230430583aa128a17ec0591e42079a17bc10d08b90bd627f903a85df076445d42ed96660efa175c4c906350ba610e853680bf076402f412f801204ba171c6350cd50b5e2a2900a85ab4d2442842c980123232163c0090d750b160048f58858700242f242c18012251215bc00911d90ac631a88728553002446542a780120e8a152c00920dd0a2e0048cfc850f002480e427f801239e2138c21d1301093600489ba8497002476e42498012389a123c0091b250916004885a83f700242f6403b83f600ea121c60727810906004835e847f002424e4239843a3d5a11bc00928b108c60048c52845f0024429422d80123fca114c0091829088e0048732843b00242f4408d8782023210bc3c10749083e1e083aa83e30f041d341ed878216ba02cc3ef00b107a61f4805883cf0fac02c41e5873601620f1c47900b1077e1f0805883b70f8c02c41d5872a01620e9c39900b107461ed8058839b0f6402c41c987ae01620e1c5a300b106f61cb805883630e7402c41af8b4a01620d6c3df00b1069e1f280588103020402c4087810e01620d2c3b700b1068e1da80588333055c2a64197949a043c4be418d927a27620c5c98314a9062619388b0830f2304087886282f731f44c741798a8205ea0bbc0090ca505c60048a0a82d30c14640413580121dea011c17f004504c61dc93c68247234c08fc0090bca488208dc22506ad046606a811a81d31674074407b801201ea074c45700f90356282810f0df2192403440cf8c7e191c00280cb8012143c2f48520814b11fc02c409598f243f2045c807000101be592801480ab4144719804b0ae644440be801700123c24820806f1dbe195404581f903fa053c82b8aed07de04dc7e4802100aa22a428d870c8117005c025840d20a238cc2b9911100de022c76f86551e1241040be8009012a053c57681371f92008402a80a511c226fc358870d1151029600480a5045e1ac44448881042a163c4ac4095802e05f40258573081a414471991111e1241040378edf011630fc0f380950196238432a80d50b8e4ecc06740d5802e012c2b990511c6644440378edf011630fc01440cb91c2002491080cb0b8e1b5c067c7d71061032e0658350812b433c04a40cb876a19c42ca409582863c2482081e71dbe30fc045817d238234847848021286602747ba86b111120ed48f1858b12b1022e76f817d00123c24820826104ba022a047c6710989022e32a80090d6e216c2ef88811cce119410c801480df01bc1519051023e37d4784804b0ae644448208e33081a) (ReplayFast.packedGroup 6 0x340a180ad9a122ba47f6937680a3005403c84c90b3a0acc375867f0ff638840538f6300a24542053c10f13d23bf45374051802a0acc5678398801b02b402881b1019e02d40538325066e01f408b838b054603dc2ce80bd02461bac0069346817b1324241801500f2142408786810cfe47cc31f87fb0b9e3afc3618dd30d0605940aa836b074e1444a3e8a68814f014405680cf20a2023405a8017014e077c28d884f02c1029e02880cf016a005c28480ad03620e2c053810b210e37d40a940b5819e06c4028838b015a00540878005076202d405e89eb13d22ce426484691039054e08b8015021e221c6e980f702aa01e42648b6d092a1fbc3dd80b501be298c75b8a68814f4144330830f060e15bc721880f001600fc28491990d6e09ac0538a81201a46f2067c051011a141c052833f037a074c06781d10102051c0a681411ee6054c023825d04b6131421e8ab907f60ff443880210dda472417d838882a7033c0a68147061e18fc02882b900fa0e2c05680f70b3a13f495d40cf857201f4028838b015a033c128853d002600142818153064a03dc08c859d0d01054e15c8051019e14f41288013015602340de80ad000a03dc2f7880e819f0ae4046850700a2074c05280cf03c2054c0be804704ba10f41fe8021034a04e40f5d37d00b1033e15c807d011a141c19f80a500a20e2c056832501ee167427e86810c7e033c3768447071209c20a9c2b900fa005404680a5036202b4151810f02a627ac4f4846f06de0eda0a9c08d03c20294056815301ee0a0408581eb209e46f411280128503132427e8f0300a106c604683bd00a202b4828808d021a032415c82ff0756016402281b100920a043aa831085030a04139845b04d6138c274851d0b52227c38842ffa0a24b6418f8c2705fd0c7e08680c908ba0c441ff8275214209aa028c08d021e0c7c1c780c9021a079c0f48209077a22f404383c300a2051c1e043c38412317c2468137023a41fc1e0c14d20b10ef608680c9031a0a0474d43a583c2079c0d28c5c81eb1c7c7b080f5103618aa1c7c08d063e0e9400283b10a0e0cfc08781190dda0ef44f48035071d0ef618f83a5000a0ec404680a5002a11bc0b083b7800a046405681bb0b3a35a47df8916876302b400a810f1336298c2e48079057201f408c84c90b3a0ec43fd93288763043c4f3850313d90e9618f808d002a043c1de82b9024601f41d28a630b9201e4534921f0bf6406a1d2c0a5054a0d36128825b00250c7e05682a3021e0d344f582b900fa0c7c4f4839987ea005423a80b50a021014087836f000a1ce47f287990fd2494a1b7c10f10f6005409189ef099216741978ee4863f005423a82a3011a032408681e7063e07a21a6c2a3011a005405e80c9021a079c0f48475063f01b40a090ef0e461fcc00a859706f611d408680c9080a0a8c31586290b9e17d4188845b184e09cc274937d04d502f61518015069a02d4056810f14d6230415c84c900fa11d42ce80bd000a048c53790150ff63e0a05ec6470ba60bd495640ad8a0a235c04681d507160a8c00a810f1e12513c002863f057201f42ce80ad13ce0e3c08789e71d5600d48a840ad816a11d42e991d3082102360468127011a39cc8cd86590a0a1fb405e8487066e3dcc05640bd811a049c03e808d0996466c1c5801526ea3e92056c19105720cdc05783070a9a452c0da907f263e04dc4a68d2705b1023608780bd011a01f419b82b9032227ac0568005265a279c18f810b04410c7e087887b1e463a4433d82ef92d60592110d04f2326088401440ad821e02f4046807d13d6005417789e7259202b455242ef817a043c43d812313de023403e89eb002a0874459816502aa1a341d883d313d1023600a8477021e02f44f584c710f606ec03882ef000a048c4f78f3d13d20f144f3821d08f61fd44538b6d01860232177c0150566167c0388477021e02f44f584fd265a414c32389e70fd61e74315838b0b9e3ebc18f89e8817b005405e807d031f16840f6816c817b0bbc00280bd021603dc0c883372326063a05ec0f70c8e166c05e418f800a191c0c780ab0ebe0e1a177c153074a0f0410e81d901ee0dbc03e81910732146c11f82390d7a0df427586930d22197417782b92296105c0a0800e8733064400984fd0b36076410e8509099637541cc863f0d6218941c582a5086e0944061895309d20fec4b0907f1d1a10521ccc21d1f720e240858398876313f42cd84cb08f60fe47d783990716042c1d8862486df166c00a8477043a132c0a981bb00e207b41e180d106de11ec7028faf16fe2c4c81284c1097e0c9a1b7c01505661fe4038859b08ee01ec28484cb02a6043c53783b7043a374c31f836f1f110f0e159807108ee3cfc7cf8719096a3fc21e0c015078201f41e183c5956203da1e1c07d0b4200541d28153021e0ef40918a6907860cf40a3830b06de0af47e643c3821e0ef40918a6909960f121e0c3a50996043c1e083bd024629a42cd83c3078b18fc960867687870ae40c88fb90612051c15e918f04190f0600a815301ee4b2405689de876f0edc0b243bd83b222f21dbcf491b121e6c9df43a5866e053400a83a500f90ed6242800087670dc40b241698a5e14cc2f381688757043417e43a9806a05920c4c37105a904be0978188874f1cbc53743a58b3e0cf21d1c0070166)) (q (ReplayFast.packedGroup 6 0x146c153405f802615c402881571da221f428d823880a3004c10e800900be46e4213805080bf0874287808d090e0294009800902ae15c491380b30182109c25181250272018c02f806ba0fe443a031c157024a0874287808d002606cc913405f801a018c24380130ae219540048157014a0874287808d244e02cc06080bb084e128c092807f00be1ac409c80150c7e085403581cf064a0eec41881790bea166c86386790f6a1fac4018abf0f420ad45da898880c7143c0098157043a023491380b301760024060842709460494031837880bf04e410e81570472017c0078e8d039e25642c580648167087400482b911c1029e0d181c3008500ce287821d0026270400481a927ce38f42978ab50c1600ca036c229043a0df411f850f001219a4768856321b22ad46fd825112b101a61128e2c8037055c00d82c104820b4a019c25b0051009e70d8d708037029403d850f043a055c01384870cb600cc00d8e2d2336041c082841905ae3dd4171800f21cd00ce01384870066322c8cd40338012143c10e8427083240340198051846a2382013c93100660024013400d801a0444028816500da01a4283800d021e01ec8e7866701ee00142648fd1090613f46bf8b07101a205c26f87c307e6124c1c5851b1f461d7a028c00d0222029c028810a814f0034088806900f6001403680f7001a087c0288371044a0d540ac91b70ca24f142fa93cb00a20894006821f06e20d542768b1700d201ec002806d01ee199c08791cf002a272c52180d3172611bc3fd8cb1014a0c6406e8c1280db029c028800d00da03540598e731d5218dc08540b380d203e42cd80bd0ece02ca05ec0fd017a03e2085c3711c4d03f607c848713a6443a07cc48700d2141c006806d043e03547c780a702ae0e741cd924101f221c418c812481f301a41cd81d5014a1d9c0a383be81ab01a4053800502ca03541ce883d07350356053800502ca1a1c28180690b36132c06a8a9925dd035600680a702ca001405e910f0a763aa408580d5118502f62cd80b382da0052053c00d00d201ec088406d801a0442034c06900da003405386550cb6044400681570dd6000c22982c2814f01a40068825022101a60368505001a043c00286ab014e174c03491e10002205c8aa923f0e6a45e2053c10f001a290400286490d5601b42828051014e0004353922f2676455491f881710263aa40a887350ede042c5f08daf02ce0bcc18a80ab030a0ae41a040a7801a043c5208111000a1924355806d00a2173c05381651e6a204c3e592d500fa0ae4059810f001a29043248be1057e14ac30d8cd2816714140068ed70be5029e006806d0a0a121c028822506e23c540468e2705aa029c78d81f700ca171425340a780da141404680c704d5023686490b704d501b6006810f022e01b42228a410ba6043c0068a450d46473c26492c905d61a9c1c5881710261f0c3e5849702163d4c5ce807d064a19dc1bd859720ae010a036c06d000a03dc00681111ede1f1439b815702b63e2c0b2406d800a0034088810f148200540368a431156272a036c00d02ae047a028c12f002a002400285d5000e01b40598051055a02cc004800d000a17540008223218a043c1ce91cf19de00ec5e74051855a11dc2cd80f925a24e22006c015001a00240598007000a01b402882ad0baa11dc00083a323ba3e0431f82bb11e6042c0e24051801a04bc0068009000a001c283833f029a051c2ea837b073600041c08710801b0054046800d00a2029405e8005072e08740ec80f71fee13f4053859702320dec0c88337035e070c1368171074a18fc07e411983b2087403d80a50a0e01f493889c50566434c0a98f7b02320c640b4813718ba38bc0104169843a41fc72c8e5702e61b0a0a9c10d1d3623d47d7411995be2b8c3078ae4814f014400a800d011a02d403e82b3014a02f4002859d19f611bc1cb80f7099201ec1978f5319b61fec0a68e2100b2043405340b5866e02d207ec38b03aa4aec07b4087810e0e5205ec6a3011a0144283833f017a1bb2067c4c102820162040d27b1ca6020402c40bd8d4600540468051014a003401a811902ca230c3af810b01560e6c04881691ac23ccc4da887106f6272403e81ad01f902d61bd830280a302d40288465002a01f4159800d23b9014604680cf021a02d405e8141028e01440a990590b0630dc83f4153802a003405a807d01fb0acc2ce8ce8819f003405a807d002a0acc03c8ce6817b005405a807d00a2003405e80b5011a043402c81e70aca16a4046810d00b2014400a80b500fa0acc006858901f902f603c81dc816b01440068019011a0dec0c8886500ae07842c481af016a02f42a6848b2102033c17e81a50042089c13282632876027404c850910fa13d2067c8f90c6e3ec205ec00d015d02d60468051001a06441bd8057035e21942c480190a2e146c0ef88d7031615342a0808d00a200340c8837b00ae03dc4328589003202d400288412876042c7488386816b15044b082c7207d0146006808d002a0cdc028800500fa0c9408c82b30b3a14ac33c816510063d8405a86ed1a22342457489c521a6395c0d18c78816b01f415980b500f2182419540b58c5217d41954051866e01f4192808d1e1203dc05a86eb00a203240868345029a193c4e290d30eaa30dc63c40b5866e01f42ce80150566) (q (ReplayFast.packedGroup 6 0x38f42b9804b129a0dec02a800501fe05f404981fd136e077c3768649043e00541948b6302a637d470c814f05be26fc07880eb0695054e69e80f119bd024e01a8e3d0ae6012c02a8005129a024c6fa80ff0c920ca4699409386f603fc0a780cf08ca0ca48eb4055801e015201ac093049e00d482881270ae6012c4a68055032214140a98e730a3e01f431f81750f5a049c739863f011a146c00a811702d205941a7827d235e0c440c280bd01a62ff20bad0510a0a147c19781788143005403e8169066a0abc66a4093806a4144282851f032201f42b9804b129a1034050911b224a05040494169811a01f408b904b02ea1cf2050c03520a2141428f819100fa049c73985730096253402a817d029e05a40f08021044e063c5a581df2256493c14d80970141063e8af81b922ca033c29c851b0bd62562049c081012506160598469017905e64db859d1a8905c60028e9301fa06820b6c3d109560f5201ac191002a01f40c78034811f167c0f68916806b064403e801502da141c2b98035081a05f40ea81db067e07440d380cf029a27240a3808f02e210244d9854d0df6170c12d8c7e811f0acc0b2808f0b160dac1b9844701ee3a6c6c38cf9001905c60be8171061618e44d9854d07f613d421e80c11d8105c631982fb1f2a221c339416d8a0e15cc02580350322005403e82b302f206140b680a501f601640d284bf032201f42ce81710372064a0b8c19102fa05c44d9854d07f610f412d8ce8832705f40f08b4b18ba008412e8e2e82db01f42b9804b02d906160f6804b030a10340be81d5014a4df44e2813912a604dc0a182d900423e541fe8270830b10340ce4179832201f400a85070ae610340be817904c2096c213817b032606120cec13b26f9064e2b9817d138a22fc1da41898daa0dca0c2c4f301f6016463f886f021a3e5a0bdc4771f4105e60c8807d002a15cc025817902db083c038816d16c60cd408b4179802a029437d825d136905c65d0863c825f0a346c840a191c2028403740358a0e06448e5812f081a3e3c0be804b004201f42b9803502e20534043805d1202083c2cf8f091ea21bb417d896882e306448e5812f081a3e3c0be804b004204e42b98169041e069405281ea82db2e849378ee282d304e47a881270602053a0b3c8710dd9055e1128188825f139434d8695025e1bb419f412f825e055c0c881ec82af064434a869b00fa167c376819100fa2e24038801482a70bec99f4131865a045a097c1910ae6012c107807d0d2a1a6c2728f5103da1bb47758fc0801b0034155411f801a1a1208cc00d1129045e0069340822300340ce410f801a067a07fc00d12e503f600689d481f300343ca40f7801a05ea06ac00d1135032e00687aa817f003442c40bd801a262205dc00d134102ce0068986814f00344c7408d801a24fa03dc56b03f501b60be822f04d5018e49a91031ac5009e00787bd001a006c00780270386160c0318973000a19241da8207002a11dc41f8d3c80c7009c2c1801b03fa0ed2013c08b0036003c01482b88037003403e800f000a25cc00d843b1c7a1ef432483330b3a141c21e84e9004e41fc09d8c28804f009c0a48d428037003c00d802980ee001200dc00d12e614bc06181a90a76003c00d86ed0f7a36d419c86ac8037003c006800512e61ef4701400f801e08740048029057200cc15282710712006c10e800f005200cc00482b9054a38f405f8012806700241a64029801e08740ab8029046205cc019821305d215940454033801e087411880cb0d26022c7bd83b4805300344b9800f043a00cc03e83330116158c71a875516a600a2019c00d12e60ca40194051897e4182019c21d001e143c019843707f20fec02883b500f63dea028c21d011500ce019821d001e022a019c21d0012064c00a800f006608041058013076a0a3448640338ade445400a800f0a1e08740ab80290562160c8878c97034e07343348633098a254c4da4029890a337200dce3503da0752007c0330012003c00d825500c5006e00d80150a36003c03e82b308f608e434884eb00a200cc10e800900da127c55e825119e1006e007801b001a25cc19c87d0801f0034059897300a200cc00d821d0012055c01482390d224fdc05387130b362af400a80c304a2023400786690ac635ca007c37d0cb60b24098860718be256407f800e811b08a411c868308ca023415a91dc814f00a411c869109d60144019815703c601b40ea865b05920dec053402980120ae403d80510166087405d800914ca11ec8cd8ed12156182c05e8563005102f602880b3043a0024052847b017629948cd90ab1da2182c88780288177143c00d80510166087413680090326030420e8149001a1ac44b981570fa24f9427a85f9024a051c5ec40b3802a0024019825500a2093c052859b0166119428d8218816700344b993231dd60ca4696405f97d21312028c00d00a200cc0048015014a07b44b9807d0b360ccc03882b316de33a46968d71049e052c70d4051801a08c434180cb0036002400a80a508f625cc04682b5057202cc6778cd305ca313a019c00d0036143c10e800900260294028805f071227040198195002a083c13f825b12e602ce1188683019611ec2cd808d056a0cc4674820105c10236006898f07a62622019c21d00be0e241188693019611ec01940639c7a) (ReplayFast.packedGroup 6 0x74c03c810d00b1002e001802700160064011803f016e1f52011c0030032002c0dd80b5004e008c29d804f0b26164402f803518f2014a01ac003003231fc01a80b5001606ec011853b004e02bc027805f0b22164c262806106be17aa030c1371b99017e013848d090e3734078404f804e013a01ac21d002d008e001801918fe002c0dd80b5004e02bc01187d5187a00d40a58145064e121c3d4824d012100d605a8339029650242a68385286210a461340238006006463f800b0376008c25f933d22ae28b40374023804e000c00580b5015e05fc2a6848b0376019a00cc00b0376000c05a81ed22ba002c01381a70ef1002e00180b5004e02bc00c80230532174414f8227006a002c43881390bae14ec2c384eb09de0bdc4d8400b800602d401185d10032393403e8035004e02bc14c829f00c2017c04180990016012443280ff05a2309204cce43041e141c0e1833f05d21bb2041c0270106390c107850703860cfc3768177001d020e0018027008a09b404184db0d6e4662041c1d3043a37b4887405f80fa009c05780030046174401a808300be002c404809902ae1bb204cc1c310621bb202fc0350032009c0578003016a008c14c85d1053e020c24c82271012017c01080450742057a041c01900fa009c0578003016a008c14c829f1c9a00d403094370419018601f911b034e44841058b8d00c240a481a80fe80c3121c24f8157192e1ef4041830680bf121c030806520fe21c48a740358006018a011c003016a008c03e8035007e437a01ac02701e20a24001803480470064001802700fa008c02f835f051200d202fc0270046000c04c805f0769026613190d10535017e12c828900dd008e00180b5004e017c01180170681008e013805f04c60894113838504da000c05a80af00c6008c9f78373090e21c440587f70242087a011c20b0a1600fc2438edf06e621c4405802101060c1c0114083820a41fc1c1405f800602d401380af01060d7c2198421044a0a2463f845f03aa10a4243837310e2202c62e813720fe017a041c03f184e0e4c14d4019800602d401380af016e020c141826506be006400b85ea8033009c00180b7010605a400c807c80d7162407d4019851e000c01380b7050602bc0da81b3000602d4013835f129a0c44078848704c605fc00c8099013a141440492ff119e062200cc0b502fe15341af894d062203c413182650042100c00c8a2d098212fc0808107059e01aa083c54d06e621bc228810909ce041c76f930f02a5042643781650a9a121c08484f51eea0b3427b800501fe3d3408f41018206040424f88611dce0dca00cc17f0a9a03c41af826503ea04ec2f58fe910620064047815927dd02de022803f04c60a14037408382d205fc00180b5004e02bc03e81b50366153424580b7025205bc113822504b2008463f81f5010604045568e431606048407f416f86be433c14e4129804e02bc0bf81b50a9a122c0d9800304da098c1138225050a01bc0f9808327de43ec0948b0301fd04a6094899c8107023c1c18083060e03fa05bc0270c7618d405b80ff061207d46718d530c2a353a0b4c169036a01f20b4c35b02fe000c05a8027015e153409c807d03660dac112834f10da0b3c1b08262827321c482340b58ad6159463f40699116091a02bc16504ee0d5200cc487073e4552001c51b003201f400181df03b6009c8c140238fa203fa00cc003019202940ef81db004e0ae47b280af0422015c00c8069016a15ac2f580ff0a9a142443e848b0272098c11282830046146c0a4836b1dfe020a09cc045018e026497f40758272079403a41538d6e48fa09dc4990936023a011c181004503c613283ad04c5023e60b830f01fd01a60138a650275000e013800314ca04ec047802700062994284856b129a085c00580450092098c739935102be03fc03493f68007023c23282a30006173c2b5821d129a085c0248e730c7e03c2001c2a3011e11941c5800302a6005415c807d0b3e01c40b6878d0f421fac4018629099605a40f8847b01aa0cd433f41698572023c0f6807d0b3e00540388169002e2dba0b4cf09001d055e2b7831b129a197c0074153802a00fc2cd82b9067a01f209dc26d04ca011486640f18b36417c753408f800a009c078808f14ca02cc2e980010ad625340228340811f119415c808f00f903c600a8465056a03c4191807d0b3e01c418b911b122d03c62328027084a109c532826b01e201f4038826f062e146c095c14d285503c601382b914c903ae2cd89168127070c07d406b91162182031c063126a187c30b8d6e80ab0984045404b9ae6186c6784035921a0052013c093002a00d402a800501fe15cc025840d0c92009c10784770b3603ac771813b00d62352075c59b08ee15cc02a87bd221e245a013c03500aa001407f86490126141c2b9804b1c7a10340be81d506f6029419f86670dda087c013832901d621c418c80f1111605bc08f40f18a0e012c206817d24d213d455683fd0042037409b806f03f2053a075c507014a17841fd843d04aa17fc9e64027843e141c0258573081a04ac3e3810121ae3b9c27a802707f60662049d0510a0a024c07581491dbd03ae20685730096253401a8e3d01260154664831903f2414428280ff002a31e408681c90a3a03ac03c91dc81d71bb415a8157023d024e8288505006a)))) (q (q (ReplayFast.packedGroup 6 0x141c9348e7d020e26c2025c0330b9e165c151862b0fd23abc025800f000a173c4c9404b8066094c02585e10ac203fc22380610152003c88780951ee6049c7bc409582ce1534245805b00ba3ec418c8094809700a46b540498722098a022c755001500ce014843b004e0e44135400f843a00a40078033054a002400c826b04ea002a007c21d0052022c0ec800f001201142c1804903162582024c21d0a1e076401486c3109a0ba2022c029043a0ed2014c04b00fa012402280290096030c00a825b014a01f428d823d02d604aa025c0a508f600a400a851b0572012a034c06902c9042e08581648237046c0b2407380e6059208ac33b04d104260ad8164820f3e3c0b2410586763b02080c33b023d03ee19d815481ef0d640b240f3867640d2078d02b02c903be16a8164808301040b240eb9c4e059206fcb1702c9037619d836a81b7426c0b240d99a26059206bcdc702c902de09a8164816b1a740b240a99b6a0592051cef102c9027e19d93ee813b39340b240999ba6059204bc24902c902564458164812342fc0b2408990da0592041c24702c901c634a816480d705640b2406784660592032c33b02b9018634d816480bf0d540b2405d86ae059202dc2cb02c9012e02580bd08da0232024c1bb002a02940f6805a808b00a402285e7002a0124136826b014a146c15c807d00e209d402e8563038d01765bb8147029a023a024c029008a065403e8567014a146c024405b8566167c28d8d088093167c6b940458052119400a80450092146c15c82188093029403e8015008a07b428d93bc808b11ec05285070052000c2328015008a173c10e8005009201f42cf82b3028e18ac25187f10fd61e8c8298f690175012628d8045043a00a428380030091012e15a8cf0809300140a3814d0946012407f86671c05012615c81910441011628d804500fa02942cf85070052000c21f84e902820d4c6b940458052012428d80448093080c104826c808b0ae402580008053001c0248de30052173c0448115008901260248028809f002437690ea809310b406b80290b82092c23280eb014900a60048028808b00541568045085a3412022c801055203ca011c43b1c0e079a00cc02705cd005e6788d730c3e35aa009c4e109d210e2005c0170016005415c8023008a09cc02483bd03aa009c0098003071601f4002801908de02ec027826b012e44bc02e80ee809f005c00580150572008c0228273009207541de801908de02ec0c380270026001403e81bd0a0e0cfc1c585e102ce013c02d805d93ee165c27d832506d9016e00582b90046011400a8273002e01240de83bd003211bc0c385e1004e004c283833f02ce013c029c2f100f9013e0d381d10f52272200cc00b057201f400b80150032008c0228273009206f4283833f004e004c027826b0bc2014c0d38147029a05047b981670f520c9a029c017004e002c0228273057201f4027826b0bc2141c00a802304fa012419f81bd03aa004c0018c0f039a49cc4e28663088e059c81586e909d6025410f404f802e141c00580150572008c022827d04e6012419f83bd037a009c009800304be025c89780ef24e649c437681670dd213ac4d8404981a20e2c03e84771e7e1c74038859f0f1a05b200bc00b008a09cc00c8027002e25340f8856b0ade09aca398e72802f002c02282730046006415c80150006009c024807d00f2013c607805b002e309c135936b0a0a455404f80dc809f15947908487101214142d4858500ca037404b80a3013e09ac27a86b322a90126005804504e6006415c8003004e036406d810d08b6138c28e80c704d649349b586b7068a49cc0928e72808b002c15c807d0016011401182b90006009c0248c45009e167463b404f957615942d481ed2126069c5b681cb0286316a024c0450046002c15c8003009215942d481ed039a16140d38b6d0382075c5658c79192901262ce80270046000c0228c0f029a06fa022c0030016005423b831100460ae403e800d021e00fc1128a2b02c900fe087800d00fa11bc150804502ca0dc41b384428047002c15c8015000609e40118477062200fc0b2804580fa0034515810e807f002c13c8003002a008c23b831104de09dc0bf8019217e011429785390b2606dc2c8888b06aa13bc8f1803f026e317403c40458016000c00a802308ee0ae48ab8e5326860162011c00b00320ae4001802304be01140b581a718950116005802304be0ae40018c4b0aca16242d580030016008c12f8c4b057201ac2d440238016006415c8003008a05ac0114045801609e4001817f00320ae4011805d03a20e3402e81b90b22272201fc17f071a222c46780a9081604dc746402384f206ac00a401980160ae400a8003004e011401f801904f209bc135804916da008c03e404988ee074c1888078804739fc2ce8c1101be2f6a00cc00b057201f400180230032002c15c81ed110e074c00a804908ea454405989b90c61012600180230a12006400582b903da14742b285a90b0a07340248045004e013c139826b0d6e023c57c8c78809f0054001803f008a06aa01ac33506ee03da011c03f00160ae400a800300fa008c0bd81d28047009c001800b002a0ae400c803f008a008c927826b04e606aa011c47700f20734188845b04e64934135401980160ae400a8003004e01f401f8c0f08ee) (ReplayFast.packedGroup 6 0x3e00e80290036005c1bd800d019e004400780130101007600b801b06f601f40a6800d13e9003e00d8147029a023c00b8507060a003c0de83dc8037005c0088007001a00a41df800b089e01bc15c827b00a5005e0068029002a11dc2cd8d62802300340088029002e10cc045401780360044003800d005200540118261002e0efc10884770526007a00bc007004609842e7801b0bea00440078005001a00a400a8405002e11dca17859b274a0acc6c68c770fd6414c3014017802e006c01286d300460084003802b1cd2179c30286d70182030c006802906ba0104016801d00c900b600380c10186008401185e7003600943028029001a00ac00b86d706ba01043698e6904c218240078105013e05342dd919b07b90096012801680570034014801509720d92012c00f0dd9008e008800d0052022a010c01b0522004400680210422053401840218022001c006802900a9007e0068029002a007c5b680e505d9005e008800d0052005a00dc00d0052018c008c00704be0044003825b04f60ae403e800d003605344fa401b801a0bc2008c029001a312a003c01100360aec1bd80068023006c15d8011002a11dc00680291ac6006c00a8477005200cc00d8015057600a401080b103de08141c5859908ee06ec006827304ea319464e8c031896359c2408037229a0adc41f4021802a11dc010801b04ea00340148d591896170403d4021805222b44f184331ab1006e014800d0116006c0148015055a0034219801f0072026c00d8029002a0ab40068433003e00e421a822d004643c4239823b21ea441c87c8025021a44e43698020804b003401481e88047006c0148015055a0034219801f0072108c21a822f050e00b42de80219b622eca00dc00d0052022c014801500360a2c0978262803700340148062801b00940118015004201f4159800f00360c942cb802903da0524046839b02e203f41c592b303ce200c08680bd001a034c07a4025829a006a011c00f000a006c0a6800702920054010807d05660c940f6839b004a008c1de80ab06fe3cdc3c3894701761c7c23792ae804b003c0108029003600540a481ed073637543768005029a001c03e82b3064a058c07f8f37128e28ac1d44021801e001400d832500520054103820b03ea0cdc00380ff1baa1bb401082b502c5008610f80ff02020ecc1c8809d01be0a5c07b86090dae26c200dc02b0036001c0148015004211dc0068349031a043414681e7004e0ef41af402180560094014801b16da00fc03e8015056600a467380211a5500fe014808d000e005415c89b5121a00fc1b48d4c807f0ae4147829510ca083482683b48057006c0038029002a0ad401f8ce71a562db40158c6503ae058201fc01b007e0cb45b1403f802a11dc01282b501ce0cb466a8f2b077a043a010c02b03ae319200dc01b0406005402282ad041202bc15a80bf007e11dc02580ff010a01fc010848d026e40a408e907f08960c1a010c22b0041011600d8015007e11dc1048048807f0dec00dc01b0052375200dc01b004a00fc31f80a0807f006c007801500fa0acc0128045035a2b644e485850dda37049388e5d0a0e1b4401f811504cd011600d801500fa0acc0148546803707b40158029034e06b400d801308761584022808f281e04f2022c2bb001e1b2c7df80450f79006e0d382bb0056009400780290182097c01f86cb1f7e006c022c50711ad00fe7cc808701e640a407f40238052271493980230aca0112015c029189207f415d8018804b0094015804f007e015c00a8477001e033202bc01508ee00a4030810b0766060c048805f09da13c4035833f0dae0c640778c5d03a610e201fc029002a009423b8349009e00ac23781870a0e0cfc005805d007e015c150829d0b12019c044805e80cf00a42788ac704be10e202bc00f07661bb201fc00b0052005423b83490bce159c0d78173158e099402b803e80bb00ac027800b005201742f3856702e62b1c132827d00bd017600a802508ee013c23780290692061c015805d00c20ea41d980f10a82036a02ec0d1004a0054087846f001e00144338442809f00ac1c8402f8052009c12b843a805700940158351009e001c6f1802e809f00ec0158351002a11dc014843b03aa04b2015c02b017200a400a847700560174111856100da0aec10481fd009e035c25f819680bb09ac07688e0805700ac01d80e304c900ae089824b000e378c01540258052005401282ad19ce017401482bb03fa019c125803b13e5017615d81fd005200ce01d88ac804b00cc012825b001e012c07f80291ad60ea4376404b801e00a416d8d2b18ca20fc16e85631c6e346a012c3910052012c02e802500660d7c13285cf19ce0b6c00780050186005415a80730216023477980a680e7040c615898a80bb012c16d800f00660014014801504c2009c12a8ff9264605cc02f8b6d00920ad407283b3011a219c053404b8052005407f804b032201f41598ce6809700cc07f800f000a030c2cb8029002a0e4413285cf0ac2108c2f0804905660ad403e80bf05de029c31085f501aa4e2c86583b900e501260148ce6806700cc0258095009203fc0148015080a095c0138ff903360644995805d00fa2a8c17c82b3184633d407c8d00812b012c0198029002a0b6c0248257004e3fe499180132656017c02e806f1706)) (q (ReplayFast.packedGroup 5 0x3600380a7017e0424091810101fd001e003808d01f6244a003c01b002a11d43638007000a1bb42e984ff100a003405e839101d218842fa800b001247447d684cb06b60324048851c801318fc00740078036005423a808d017e1b1c0048119068e37c405e87cb01d2005c01180ff1e120084749801f0992090c33f8677064a045c31f82c5000e0362011c01b011a37c43e5801508ea0ca477786791d2618fc6cc8e72804301c4004805b0cae046c05180b509e2146c028401f80e202fc1228cf30c7e19e41948117016e03fa00bc0090722020c04b888502a20af47e6831d00fa0ca415c80ff208a016c05b400380b2000c021400d8ba600ac15685d900763432000c001000a004400b40018022008400f856b001a0004007800480430014006802b0002002c007cb4501950036006802100fa003c2b08201040e00ba007c001002a003c23a88d5004201f401582b9002a003401282630002008c014828d181603845e74029801e11d48f54025801e11d4010807d001a00042b681ff003e2e048f5851b0c2a36aa011ccef0c2a35ea010c1bb005200042ce8d708037003c00a400d800a00943fe8023005600840008325015e006c2b58b45002a003481c8e92804b3abc2e783208003000400a4017818a005a000c031000a003c2e98337004a0002018c63f064a005400cc07d0566001403e800f0b3a19e42e984751f3900460068014801f005c006c01100fa0cd400c8005001e0034284800f0b3a0ad496b87850f0e1f2c7b093a70c5618fc2e78825006a026200cc07d066a167415a800f001a4b5c3c287870f963d849d3862b0c7e192432385d301fe513c00c40138ad6493400f83428023003c15a801106450036006807d0b3a245a006c00d23ae01f42ce82b5029a050c009800521d2275c056907f008e086a009c0130d4600a4062401386c6004a006d1d700fa003400280290a32052479b87ad000218fc2e98edf00310036939835b06ea004406e927306ea07b407580710722020c2c080df001a01ac18c80871f9601a46798e852362397400582990b0e097c12e813f0099004600480110009001e00380c6805f001c1a0402d800e0442015c007046d00a6003924e804b001c91f4023800e48f2010c0072465007e0039122803b001c6fa401b800e17aa00cc0071335005e00380b28027001c3184011800e08dc03b400f800e11d405982b50c62003c8a88007258602ca007c00708ee11d405982b500f2119400380b30c1247dc188400d89d613b402f40078052003400380110a0e005c067800f02fa009c00c802f1ff210ec21c83bf06260ff401e814706f626cc0438e651e21) (q (ReplayFast.packedGroup 3 0x11243dc40038036001c053806109a20ecc00980df02a201ac00d83f5026602fc2368fef0d9e1ee404384ab0ff617d4001800b0b2e002433b401380c20e441d9805e8003005400d80170a0a0234006800509fe174c00380a7026602fc23a80010996166c00786770ff61ff44018e211d5e0bd47b086a50c56137492840018a0a0014000800f8c7e19247a880fe8003006c07480c908ea141400284ff0ba60004007837b061a079c04981af0716004c43791d51b3a009c00e8075029d005e00d800d000a13fc74980fd265a032400a80e925760e2c00b81e6803319dc3fd87fd1e3a3abc26a86a4802f0dec007c1310031) (ReplayFast.packedGroup 2 0x88001001a001400a801b09fe174c1d7808d0266145400180bd021a132c2cd932d1d26141400780188007006c0468007014e13447f7815101f6004a000c01b011a04cc006800509fe000401680bd07ea0054069800306d203ec343844d0f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34122 : (runProg 6 (evenMask 217) (s34122,get4 s34122 0) p34122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h76 h78 h80 h87 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u112 (R u80 (R u76 Z810 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z821 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z822 76) 80) 112)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u112 (R u107 (R u76 Z2275 76) 107) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s34122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R Z5291 u79 79),Z1030,Z1030⟩,⟨(R u109 Z1936 109),(R (R Z7138 u30 30) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u87 Z2829 87)⟩,⟨⟨(R u76 Z176 76),(R Z4218 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1184 87),Z5986,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z7482 u64 64),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z4777 u72 72) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,(R (R Z6590 u30 30) u94 94),Z1348,Z1348⟩,⟨(R u45 Z2338 45),Z7676,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5146 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2591 49),Z7797,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5382,Z1067,Z1067⟩,⟨Z1976,(R (R Z7229 u30 30) u94 94),Z1976,Z1976⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4274 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1200 87),(R Z6166 u64 64),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2202 u108 108),(R (R Z7535 u30 30) u94 94),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3153⟩,⟨⟨Z495,(R Z4858 u72 72),Z495,Z495⟩,⟨(R (R u27 Z1385 27) u59 59),Z6694,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u49 Z2491 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3397⟩,⟨⟨Z929,(R Z5172 u78 78),Z929,Z929⟩,⟨Z1775,Z6939,Z1775,Z1775⟩,⟨(R u60 Z2648 60),(R Z7845 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R Z5609 u96 96),Z1101,Z1101⟩,⟨Z1995,(R (R Z7402 u30 30) u94 94),Z1995,Z1995⟩,(R u60 Z2947 60)⟩,⟨⟨Z283,(R Z4562 u96 96),Z283,Z283⟩,⟨(R u27 Z1266 27),Z6338,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u107 Z2239 107),(R (R Z7598 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5064 u78 78) u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1490 u30 30),Z6786,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2515 113),Z7760,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨Z992,(R Z5215 u79 79),Z992,Z992⟩,⟨Z1837,(R Z7000 u64 64),Z1837,Z1837⟩,(R u113 Z2714 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4160 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R Z5760 u96 96),Z1140,Z1140⟩,⟨(R Z2047 u111 111),(R (R Z7453 u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2992⟩,⟨⟨Z356,(R (R Z4753 u72 72) u78 78),Z356,Z356⟩,⟨Z1311,Z6474,Z1311,Z1311⟩,⟨(R u109 Z2314 109),(R Z7651 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z693 u16 16),(R Z5091 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1576,(R (R Z6830 u30 30) u94 94),Z1576,Z1576⟩,⟨(R u113 Z2549 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3524⟩,⟨⟨Z1008,(R Z5266 u79 79),Z1008,Z1008⟩,⟨Z1875,Z7025,Z1875,Z1875⟩,Z2770,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R Z5301 u79 79),Z1034,Z1034⟩,⟨Z1956,(R (R Z7142 u30 30) u94 94),Z1956,Z1956⟩,(R u87 Z2833 87)⟩,⟨⟨Z183,(R Z4224 u79 79),Z183,Z183⟩,⟨(R u87 Z1188 87),Z6034,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7503 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z455,(R (R Z4789 u72 72) u96 96),Z455,Z455⟩,⟨(R Z1355 u94 94),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z7681 u64 64),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3359⟩,⟨⟨Z905,(R (R Z5150 u78 78) u96 96),Z905,Z905⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6877 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),Z7805,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u72 72) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1072 87),(R Z5454 u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1983,(R (R Z7248 u30 30) u94 94),Z1983,Z1983⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z244,(R Z4330 u96 96),Z244,Z244⟩,⟨Z1215,Z6194,Z1215,Z1215⟩,⟨Z2206,Z7541,Z2206,Z2206⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z505,(R (R Z4862 u72 72) u96 96),Z505,Z505⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z6722 u30 30) u94 94),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u49 Z2499 49),(R (R Z7734 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3417⟩,⟨⟨Z933,(R Z5193 u79 79),Z933,Z933⟩,⟨Z1780,(R (R Z6962 u30 30) u94 94),Z1780,Z1780⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7851 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4126 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5616 u96 96),Z1108,Z1108⟩,⟨Z2008,Z7408,Z2008,Z2008⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z296 u72 72),(R Z4581 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1286,(R (R Z6366 u30 30) u94 94),Z1286,Z1286⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7602 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5071 u78 78) u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1507,Z6794,Z1507,Z1507⟩,⟨(R u113 Z2519 113),(R Z7765 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩,⟨⟨Z996,(R Z5236 u79 79),Z996,Z996⟩,⟨Z1852,(R (R Z7004 u30 30) u94 94),Z1852,Z1852⟩,(R u113 Z2725 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4168 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u94 94),(R Z5767 u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2053,(R (R Z7457 u30 30) u94 94),Z2053,Z2053⟩,(R Z2996 u124 124)⟩,⟨⟨Z363,(R (R Z4759 u72 72) u78 78),Z363,Z363⟩,⟨Z1321,(R Z6490 u64 64),Z1321,Z1321⟩,⟨(R u109 Z2322 109),(R (R Z7655 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5095 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1584 27),(R (R Z6848 u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2553 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553⟩,⟨⟨Z1018,(R (R Z5270 u79 79) u96 96),Z1018,Z1018⟩,⟨(R Z1884 u108 108),(R Z7035 u64 64),(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2780,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R Z5342 u96 96),Z1038,Z1038⟩,⟨Z1966,Z7158,Z1966,Z1966⟩,(R u56 Z2844 56)⟩,⟨⟨(R u1 Z195 1),(R Z4232 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1192 87),Z6062,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2175,(R (R Z7513 u30 30) u94 94),Z2175,Z2175⟩,(R u109 Z3137 109)⟩,⟨⟨Z478,(R Z4811 u72 72),Z478,Z478⟩,⟨(R u27 Z1361 27),Z6653,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7687 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3382⟩,⟨⟨Z920,(R Z5158 u78 78),Z920,Z920⟩,⟨Z1755,Z6895,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z7822 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3984 u72 72) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1082 87),(R Z5466 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1987,(R (R Z7259 u30 30) u94 94),Z1987,Z1987⟩,(R Z2916 u59 59)⟩,⟨⟨Z258,(R Z4514 u96 96),Z258,Z258⟩,⟨(R u56 Z1219 56),Z6294,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2218 43),(R Z7560 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3185⟩,⟨⟨(R u43 Z530 43),(R Z4869 u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1426 60),(R (R Z6739 u30 30) u94 94),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2507 113),(R (R Z7738 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩,⟨⟨(R Z959 u23 23),(R Z5200 u79 79),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1789 43),Z6977,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2680 u120 120) u124 124),Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4138 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1124,(R Z5711 u96 96),Z1124,Z1124⟩,⟨Z2021,Z7428,Z2021,Z2021⟩,Z2965⟩,⟨⟨Z300,(R Z4586 u96 96),Z300,Z300⟩,⟨(R Z1301 u91 91),(R (R Z6414 u30 30) u94 94),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 Z2301 45),(R Z7631 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3238⟩,⟨⟨Z618,(R (R Z5078 u78 78) u96 96),Z618,Z618⟩,⟨(R Z1514 u94 94),Z6801,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z7772 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨Z1000,(R Z5240 u79 79),Z1000,Z1000⟩,⟨Z1860,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1860,Z1860⟩,(R u56 Z2745 56),Z3735⟩⟩,⟨⟨⟨Z160,(R Z4188 u78 78),Z160,Z160⟩,⟨(R u87 Z1176 87),(R Z5777 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u56 Z2061 56),Z7463,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3042 107)⟩,⟨⟨Z372,(R (R Z4767 u72 72) u78 78),Z372,Z372⟩,⟨(R Z1330 u30 30),Z6554,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨(R Z749 u16 16),(R Z5116 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),(R (R Z6852 u30 30) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2557 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3569⟩,⟨⟨Z1022,(R Z5277 u79 79),Z1022,Z1022⟩,⟨(R Z1889 u108 108),(R Z7081 u64 64),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R Z2784 u120 120),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R Z5375 u96 96),Z1042,Z1042⟩,⟨Z1970,Z7195,Z1970,Z1970⟩,(R u56 Z2852 56)⟩,⟨⟨(R u65 Z225 65),(R Z4248 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1196 87),Z6089,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2198,(R (R Z7531 u30 30) u94 94),Z2198,Z2198⟩,(R u109 Z3145 109)⟩,⟨⟨Z484,(R Z4836 u72 72),Z484,Z484⟩,⟨(R u27 Z1374 27),Z6666,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u112 (R u80 Z2477 80) 112),(R (R Z7698 u30 30) u94 94),(R u112 (R u80 Z2477 80) 112),(R u112 (R u80 Z2477 80) 112)⟩,Z3392⟩,⟨⟨Z924,(R Z5165 u78 78),Z924,Z924⟩,⟨Z1770,Z6910,Z1770,Z1770⟩,⟨(R u56 Z2640 56),Z7835,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4011 u72 72) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5473,Z1095,Z1095⟩,⟨Z1991,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1991,Z1991⟩,(R u113 Z2934 113)⟩,⟨⟨Z267,(R Z4555 u96 96),Z267,Z267⟩,⟨(R u87 Z1228 87),Z6318,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2232 107),(R (R Z7588 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3198⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5058 u78 78) u79 79),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),Z6781,(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u113 Z2511 113),Z7755,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨(R Z986 u91 91),(R Z5211 u79 79),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z1827 107),Z6988,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49),Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4150 u78 78) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,(R Z5753 u96 96),Z1131,Z1131⟩,⟨Z2035,(R (R Z7444 u30 30) u94 94),Z2035,Z2035⟩,Z2982⟩,⟨⟨(R u87 Z342 87),Z4628,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1306 u91 91),(R (R Z6458 u30 30) u94 94),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2309 45),Z7646,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3244⟩,⟨⟨(R u109 Z663 109),(R Z5082 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,(R (R Z6820 u30 30) u94 94),Z1518,Z1518⟩,⟨(R u49 Z2529 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩,⟨⟨Z1004,(R (R Z5258 u79 79) u96 96),Z1004,Z1004⟩,⟨Z1866,(R Z7021 u64 64),Z1866,Z1866⟩,Z2754,Z3769⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4212 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1180 87),Z5822,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2076,Z7475,Z2076,Z2076⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R Z379 u16 16),(R (R Z4773 u72 72) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1341,(R (R Z6578 u30 30) u94 94),Z1341,Z1341⟩,⟨(R u45 Z2334 45),Z7669,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5138 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6856,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩,⟨⟨Z1026,(R Z5284 u79 79),Z1026,Z1026⟩,⟨(R u109 Z1918 109),Z7112,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2793 56),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R Z5292 u79 79),Z1031,Z1031⟩,⟨Z1939,(R (R Z7139 u30 30) u94 94),Z1939,Z1939⟩,Z2830⟩,⟨⟨Z177,(R Z4219 u79 79),Z177,Z177⟩,⟨(R u87 Z1185 87),(R (R Z5994 u30 30) u94 94),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7485 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨(R u65 Z440 65),(R (R Z4778 u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z6593 u30 30) u94 94),Z1349,Z1349⟩,⟨(R u45 Z2339 45),(R Z7677 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5147 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),Z7798,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R Z1068 u23 23),Z5384,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1979,Z7232,Z1979,Z1979⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4275 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z6174,Z1201,Z1201⟩,⟨(R Z2203 u108 108),(R (R Z7536 u30 30) u94 94),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3158⟩,⟨⟨(R u76 Z499 76),(R (R Z4859 u72 72) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z6698 u64 64),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u49 Z2492 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3399⟩,⟨⟨Z930,(R Z5176 u78 78),Z930,Z930⟩,⟨Z1776,(R Z6945 u64 64),Z1776,Z1776⟩,⟨Z2664,(R Z7847 u64 64),Z2664,Z2664⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4048 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R Z5610 u96 96),Z1102,Z1102⟩,⟨Z1996,Z7403,Z1996,Z1996⟩,(R u60 Z2949 60)⟩,⟨⟨Z292,(R Z4564 u96 96),Z292,Z292⟩,⟨(R u27 Z1267 27),(R Z6346 u64 64),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2240 107),(R (R Z7599 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5065 u78 78) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1503,Z6788,Z1503,Z1503⟩,⟨(R u113 Z2516 113),Z7761,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩,⟨⟨Z993,(R Z5216 u79 79),Z993,Z993⟩,⟨Z1841,(R (R Z7001 u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2718 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4162 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u94 94),(R Z5761 u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2048 u111 111),(R (R Z7454 u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2993 u124 124)⟩,⟨⟨Z357,(R (R Z4755 u72 72) u78 78),Z357,Z357⟩,⟨Z1315,Z6478,Z1315,Z1315⟩,⟨(R u109 Z2315 109),(R (R Z7652 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5092 u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u27 Z1578 27),(R (R Z6839 u30 30) u94 94),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2550 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3525⟩,⟨⟨Z1009,(R Z5267 u79 79),Z1009,Z1009⟩,⟨Z1876,(R Z7026 u64 64),Z1876,Z1876⟩,Z2777,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R Z5302 u79 79),Z1035,Z1035⟩,⟨Z1962,(R (R Z7143 u30 30) u94 94),Z1962,Z1962⟩,(R Z2834 u120 120)⟩,⟨⟨(R u76 Z187 76),(R Z4228 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1189 87),Z6046,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7506,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z459,(R Z4792 u72 72),Z459,Z459⟩,⟨(R Z1356 u94 94),Z6606,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2360 109),Z7682,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3373⟩,⟨⟨Z906,(R (R Z5151 u78 78) u96 96),Z906,Z906⟩,⟨Z1731,(R Z6883 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2612 113),(R Z7811 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3979 u72 72) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5463,Z1076,Z1076⟩,⟨Z1984,Z7251,Z1984,Z1984⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z247,(R Z4331 u96 96),Z247,Z247⟩,⟨(R u56 Z1216 56),(R (R Z6198 u30 30) u94 94),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2212 43),Z7552,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4866 u72 72) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1418 27),Z6724,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u49 Z2502 49),(R (R Z7735 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3418⟩,⟨⟨Z934,(R Z5195 u79 79),Z934,Z934⟩,⟨Z1781,Z6972,Z1781,Z1781⟩,⟨(R Z2677 u120 120),(R Z7852 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4128 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z5708 u96 96),Z1111,Z1111⟩,⟨Z2017,(R (R Z7414 u30 30) u94 94),Z2017,Z2017⟩,(R u60 Z2960 60)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4582 u96 96),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1287,Z6378,Z1287,Z1287⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7603 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z605 76),(R (R Z5072 u78 78) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1509,Z6796,Z1509,Z1509⟩,⟨(R u113 Z2520 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3493⟩,⟨⟨Z997,(R (R Z5237 u79 79) u96 96),Z997,Z997⟩,⟨Z1853,(R (R Z7005 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2726 113),Z3719⟩⟩,⟨⟨⟨Z139,(R Z4182 u78 78),Z139,Z139⟩,⟨(R Z1146 u94 94),(R Z5768 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2055 56),(R (R Z7458 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2997⟩,⟨⟨Z365,(R (R Z4761 u72 72) u78 78),Z365,Z365⟩,⟨Z1322,(R (R Z6498 u30 30) u94 94),Z1322,Z1322⟩,⟨(R u109 Z2323 109),(R (R Z7656 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u112 Z3293 112)⟩,⟨⟨(R Z746 u16 16),(R Z5096 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1585 27),(R (R Z6849 u30 30) u94 94),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2554 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3557⟩,⟨⟨Z1019,(R (R Z5271 u79 79) u96 96),Z1019,Z1019⟩,⟨(R Z1885 u108 108),(R Z7036 u64 64),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R Z2781 u120 120),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R Z5363 u96 96),Z1039,Z1039⟩,⟨Z1967,Z7161,Z1967,Z1967⟩,(R u56 Z2846 56)⟩,⟨⟨(R u1 Z200 1),(R Z4245 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1193 87),(R (R Z6066 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2176,(R (R Z7522 u30 30) u94 94),Z2176,Z2176⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z480 u12 12),(R Z4827 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u27 Z1362 27),Z6654,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7688 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3384⟩,⟨⟨Z921,(R Z5159 u78 78),Z921,Z921⟩,⟨Z1756,(R Z6900 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7826 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1083 87),(R Z5467 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1988,(R (R Z7260 u30 30) u94 94),Z1988,Z1988⟩,(R u113 Z2921 113)⟩,⟨⟨Z261,(R Z4516 u96 96),Z261,Z261⟩,⟨(R u56 Z1220 56),Z6306,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2219 43),(R (R Z7569 u30 30) u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3186⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4876 u72 72),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u60 Z1428 60),Z6742,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2508 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩,⟨⟨(R u87 Z968 87),(R Z5202 u79 79),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1815 107),Z6978,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2681,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4140 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1125,(R Z5715 u96 96),Z1125,Z1125⟩,⟨Z2022,Z7429,Z2022,Z2022⟩,Z2971⟩,⟨⟨Z309,(R Z4588 u96 96),Z309,Z309⟩,⟨(R Z1302 u91 91),Z6450,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 Z2306 45),(R (R Z7634 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3239⟩,⟨⟨(R u45 Z622 45),(R Z5079 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1515 u94 94),Z6803,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2526 49),(R (R Z7773 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩,⟨⟨Z1001,(R Z5241 u79 79),Z1001,Z1001⟩,⟨Z1862,Z7010,Z1862,Z1862⟩,(R u56 Z2748 56),Z3756⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4202 u79 79),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1177 87),(R Z5778 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2062,Z7468,Z2062,Z2062⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R Z375 u16 16),(R (R Z4768 u72 72) u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1333 u30 30),(R (R Z6570 u30 30) u94 94),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2327 109),Z7661,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3321⟩,⟨⟨Z750,(R (R Z5117 u78 78) u96 96),Z750,Z750⟩,⟨(R (R (R Z1621 u79 79) u91 91) u96 96),(R (R Z6853 u30 30) u94 94),(R (R (R Z1621 u79 79) u91 91) u96 96),(R (R (R Z1621 u79 79) u91 91) u96 96)⟩,⟨(R u113 Z2558 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩,⟨⟨Z1023,(R Z5278 u79 79),Z1023,Z1023⟩,⟨Z1890,(R (R Z7086 u30 30) u94 94),Z1890,Z1890⟩,(R Z2786 u120 120),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),(R Z5376 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1972,Z7196,Z1972,Z1972⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z226 65),(R Z4250 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1197 87),Z6094,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2199,(R (R Z7532 u30 30) u94 94),Z2199,Z2199⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z485 u12 12),(R Z4837 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R u27 Z1382 27) u59 59),Z6674,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u112 (R u80 Z2481 80) 112),(R (R Z7699 u30 30) u94 94),(R u112 (R u80 Z2481 80) 112),(R u112 (R u80 Z2481 80) 112)⟩,Z3393⟩,⟨⟨Z926,(R Z5166 u78 78),Z926,Z926⟩,⟨Z1772,Z6911,Z1772,Z1772⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7837,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4012 u72 72) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,Z5482,Z1096,Z1096⟩,⟨Z1992,Z7281,Z1992,Z1992⟩,(R u113 Z2937 113)⟩,⟨⟨Z268,(R Z4556 u96 96),Z268,Z268⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z6326,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u107 Z2233 107),Z7591,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3205⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5060 u78 78) u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1466,Z6783,Z1466,Z1466⟩,⟨(R u113 Z2512 113),Z7756,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨Z989,(R (R Z5212 u79 79) u96 96),Z989,Z989⟩,⟨(R u107 Z1828 107),(R (R Z6992 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4152 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R Z5754 u96 96),Z1133,Z1133⟩,⟨(R Z2043 u111 111),Z7447,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2989⟩,⟨⟨(R u87 Z345 87),Z4644,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1307,(R (R Z6459 u30 30) u94 94),Z1307,Z1307⟩,⟨(R u45 Z2310 45),Z7647,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3246⟩,⟨⟨(R u109 Z664 109),(R Z5086 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,Z6822,Z1572,Z1572⟩,⟨(R u49 Z2530 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3519⟩,⟨⟨Z1005,(R Z5259 u79 79),Z1005,Z1005⟩,⟨Z1867,Z7022,Z1867,Z1867⟩,Z2759,Z3771⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4214 u79 79) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1181 87),Z5962,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u112 Z2077 112),(R Z7478 u64 64),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z406,(R (R (R Z4774 u72 72) u79 79) u96 96),Z406,Z406⟩,⟨Z1342,(R (R Z6581 u30 30) u94 94),Z1342,Z1342⟩,⟨(R u45 Z2335 45),Z7673,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5139 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6857,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z7794 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩,⟨⟨Z1027,(R Z5285 u79 79),Z1027,Z1027⟩,⟨(R u109 Z1924 109),(R (R Z7128 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2795 56),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R Z5296 u79 79),Z1032,Z1032⟩,⟨Z1943,(R (R Z7140 u30 30) u94 94),Z1943,Z1943⟩,(R u87 Z2831 87)⟩,⟨⟨(R u76 Z181 76),(R Z4220 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1186 87),Z6014,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7492 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z446 65),(R (R Z4782 u72 72) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z6594 u30 30) u94 94),Z1353,Z1353⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7678,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3353⟩,⟨⟨Z883,(R (R Z5148 u78 78) u96 96),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6874,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),Z7803,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1070 87),Z5388,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1981,(R (R Z7239 u30 30) u94 94),Z1981,Z1981⟩,(R u56 Z2863 56)⟩,⟨⟨(R u65 Z237 65),(R Z4276 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1213,Z6178,Z1213,Z1213⟩,⟨(R Z2204 u108 108),(R (R Z7537 u30 30) u94 94),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z500 76),(R (R Z4860 u72 72) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1413,Z6713,Z1413,Z1413⟩,⟨(R u49 Z2493 49),(R Z7726 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3412⟩,⟨⟨Z931,(R Z5177 u78 78),Z931,Z931⟩,⟨Z1778,(R (R Z6950 u30 30) u94 94),Z1778,Z1778⟩,⟨Z2670,(R Z7848 u64 64),Z2670,Z2670⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4122 u78 78) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5611 u96 96),Z1105,Z1105⟩,⟨Z1999,Z7405,Z1999,Z1999⟩,(R u60 Z2957 60)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4566 u96 96),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1273,Z6354,Z1273,Z1273⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R Z7600 u30 30) u94 94),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u76 Z599 76),(R (R Z5066 u78 78) u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1504,Z6790,Z1504,Z1504⟩,⟨(R u113 Z2517 113),(R Z7762 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩,⟨⟨Z994,(R Z5220 u79 79),Z994,Z994⟩,⟨Z1849,(R (R Z7002 u30 30) u94 94),Z1849,Z1849⟩,(R u113 Z2719 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4164 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u94 94),(R Z5762 u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2049,(R (R Z7455 u30 30) u94 94),Z2049,Z2049⟩,(R Z2994 u124 124)⟩,⟨⟨Z359,(R (R Z4757 u72 72) u78 78),Z359,Z359⟩,⟨Z1316,Z6482,Z1316,Z1316⟩,⟨(R u109 Z2316 109),(R (R Z7653 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5093 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u27 Z1579 27),Z6843,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2551 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3545⟩,⟨⟨Z1016,(R (R Z5268 u79 79) u96 96),Z1016,Z1016⟩,⟨Z1879,(R Z7030 u64 64),Z1879,Z1879⟩,Z2778,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1036,(R Z5312 u79 79),Z1036,Z1036⟩,⟨Z1964,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1964,Z1964⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z190 u72 72),(R Z4230 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1190 87),Z6054,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7507,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z466,(R Z4802 u72 72),Z466,Z466⟩,⟨(R Z1358 u94 94),Z6614,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2361 109),(R Z7684 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3375⟩,⟨⟨Z907,(R (R Z5155 u78 78) u96 96),Z907,Z907⟩,⟨Z1742,Z6889,Z1742,Z1742⟩,⟨(R u113 Z2613 113),Z7818,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3980 u72 72) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5464 u96 96),Z1077,Z1077⟩,⟨Z1985,(R (R Z7257 u30 30) u94 94),Z1985,Z1985⟩,Z2893⟩,⟨⟨Z249,(R Z4332 u96 96),Z249,Z249⟩,⟨(R u56 Z1217 56),Z6202,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2214 43),Z7557,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3183 u30 30)⟩,⟨⟨Z512,(R (R Z4867 u72 72) u96 96),Z512,Z512⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z6730 u64 64),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u49 Z2505 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩,⟨⟨Z936,(R Z5197 u79 79),Z936,Z936⟩,⟨Z1782,(R (R Z6973 u30 30) u94 94),Z1782,Z1782⟩,(R Z2678 u124 124),Z3677⟩⟩,⟨⟨⟨Z87,(R Z4130 u78 78),Z87,Z87⟩,⟨Z1114,(R Z5709 u96 96),Z1114,Z1114⟩,⟨Z2018,Z7424,Z2018,Z2018⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z298 u78 78),(R Z4583 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1290,Z6382,Z1290,Z1290⟩,⟨(R u45 Z2299 45),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5073 u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1510,(R (R Z6797 u30 30) u94 94),Z1510,Z1510⟩,⟨(R u113 Z2521 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩,⟨⟨Z998,(R Z5238 u79 79),Z998,Z998⟩,⟨Z1856,(R (R Z7006 u30 30) u94 94),Z1856,Z1856⟩,Z2731,Z3722⟩⟩,⟨⟨⟨Z141,(R Z4184 u78 78),Z141,Z141⟩,⟨(R Z1147 u94 94),(R Z5772 u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2056,(R (R Z7459 u30 30) u94 94),Z2056,Z2056⟩,(R Z2998 u124 124)⟩,⟨⟨Z366,(R (R Z4762 u72 72) u78 78),Z366,Z366⟩,⟨Z1323,Z6522,Z1323,Z1323⟩,⟨(R u109 Z2324 109),(R (R Z7657 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z747 u16 16),(R Z5100 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,(R (R Z6850 u30 30) u94 94),Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3559⟩,⟨⟨Z1020,(R (R Z5275 u79 79) u96 96),Z1020,Z1020⟩,⟨(R Z1887 u108 108),(R (R Z7044 u30 30) u94 94),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R Z2782 u120 120),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,(R Z5373 u96 96),Z1040,Z1040⟩,⟨Z1968,(R Z7172 u64 64),Z1968,Z1968⟩,(R u56 Z2847 56)⟩,⟨⟨(R u1 Z206 1),(R Z4246 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),Z6078,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2177,Z7525,Z2177,Z2177⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z481 u12 12),(R (R Z4828 u72 72) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u27 Z1365 27),Z6658,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7691,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3385⟩,⟨⟨Z922,(R Z5163 u78 78),Z922,Z922⟩,⟨Z1768,Z6902,Z1768,Z1768⟩,⟨Z2626,Z7833,Z2626,Z2626⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4000 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1084 87),(R Z5471 u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1989,(R (R Z7261 u30 30) u94 94),Z1989,Z1989⟩,(R u113 Z2924 113)⟩,⟨⟨Z262,(R Z4553 u96 96),Z262,Z262⟩,⟨(R u56 Z1221 56),Z6310,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2223 43),(R Z7577 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3189⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4903 u72 72),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 Z1431 60),(R (R Z6755 u30 30) u94 94),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2509 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩,⟨⟨(R u87 Z969 87),(R Z5206 u79 79),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1818 107),(R Z6981 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2682 49),Z3683⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4146 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R Z5716 u96 96),Z1127,Z1127⟩,⟨Z2023,(R (R Z7435 u30 30) u94 94),Z2023,Z2023⟩,Z2978⟩,⟨⟨(R Z321 u23 23),Z4600,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1304 u91 91),Z6454,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2307 45),(R (R Z7643 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3241⟩,⟨⟨(R u45 Z628 45),(R Z5080 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1516 u94 94),(R (R Z6809 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2527 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3501⟩,⟨⟨Z1002,(R Z5245 u79 79),Z1002,Z1002⟩,⟨Z1863,Z7012,Z1863,Z1863⟩,(R u56 Z2749 56),Z3763⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4203 u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1178 87),(R Z5788 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u56 Z2065 56),(R Z7473 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z377 u16 16),(R (R Z4769 u72 72) u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,(R (R Z6574 u30 30) u94 94),Z1335,Z1335⟩,⟨(R (R u109 Z2328 109) u111 111),Z7667,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,(R (R Z6854 u30 30) u94 94),Z1630,Z1630⟩,⟨Z2574,(R (R Z7791 u30 30) u94 94),Z2574,Z2574⟩,Z3575⟩,⟨⟨Z1024,(R Z5279 u79 79),Z1024,Z1024⟩,⟨(R u45 Z1892 45),(R (R Z7098 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1064 u23 23),(R Z5380 u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1973,(R (R Z7206 u30 30) u94 94),Z1973,Z1973⟩,(R u56 Z2856 56)⟩,⟨⟨(R u65 Z227 65),(R Z4252 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1198 87),Z6110,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2200,(R (R Z7533 u30 30) u94 94),Z2200,Z2200⟩,(R u109 Z3150 109)⟩,⟨⟨(R u76 Z488 76),(R (R Z4849 u72 72) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u27 Z1383 27) u59 59),Z6682,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),(R (R Z7700 u30 30) u94 94),(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,Z3394⟩,⟨⟨Z927,(R Z5170 u78 78),Z927,Z927⟩,⟨Z1773,(R Z6916 u64 64),Z1773,Z1773⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7838,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R Z5598 u96 96),Z1098,Z1098⟩,⟨Z1993,Z7399,Z1993,Z1993⟩,Z2942⟩,⟨⟨Z269,(R Z4558 u96 96),Z269,Z269⟩,⟨Z1254,Z6330,Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R Z7596 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u76 Z593 76),(R (R Z5062 u78 78) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1477,(R (R Z6784 u30 30) u94 94),Z1477,Z1477⟩,⟨(R u113 Z2513 113),Z7757,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩,⟨⟨Z990,(R Z5213 u79 79),Z990,Z990⟩,⟨(R u107 Z1830 107),Z6995,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2712 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4154 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R Z5755 u96 96),Z1134,Z1134⟩,⟨(R Z2044 u111 111),Z7448,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2990⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (R Z4751 u72 72) u78 78) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1309,Z6466,Z1309,Z1309⟩,⟨(R u45 Z2311 45),Z7648,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3248⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z5087 u78 78),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R u27 Z1573 27),Z6823,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2531 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3521⟩,⟨⟨Z1006,(R Z5260 u79 79),Z1006,Z1006⟩,⟨Z1870,Z7023,Z1870,Z1870⟩,Z2768,Z3773⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4216 u79 79) u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1182 87),Z5974,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u112 Z2080 112),Z7479,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u60 (R Z3076 u59 59) 60)⟩,⟨⟨(R u1 Z414 1),(R (R Z4775 u72 72) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R (R Z6582 u30 30) u94 94),Z1343,Z1343⟩,⟨(R u45 Z2336 45),Z7674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5140 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6858,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3595⟩,⟨⟨Z1028,(R Z5286 u79 79),Z1028,Z1028⟩,⟨(R u109 Z1925 109),Z7131,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2827,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,(R Z5297 u79 79),Z1033,Z1033⟩,⟨Z1955,(R (R Z7141 u30 30) u94 94),Z1955,Z1955⟩,(R u87 Z2832 87)⟩,⟨⟨(R u76 Z182 76),(R Z4222 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1187 87),(R Z6026 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7502,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z449 65),(R (R Z4783 u72 72) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u94 94),(R (R Z6595 u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7679,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3357⟩,⟨⟨Z904,(R (R Z5149 u78 78) u96 96),Z904,Z904⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6875,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),Z7804,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1071 87),(R Z5433 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1982,Z7242,Z1982,Z1982⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z4329 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 Z1214 56),Z6186,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2205 u108 108),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z4861 u72 72) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u27 Z1414 27),Z6719,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u49 Z2495 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3415⟩,⟨⟨Z932,(R Z5192 u78 78),Z932,Z932⟩,⟨Z1779,(R Z6958 u64 64),Z1779,Z1779⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7850 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4124 u78 78) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R Z5615 u96 96),Z1107,Z1107⟩,⟨Z2006,Z7406,Z2006,Z2006⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4568 u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1279,Z6358,Z1279,Z1279⟩,⟨(R u43 Z2244 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3211⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5067 u78 78) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1506,(R Z6792 u64 64),Z1506,Z1506⟩,⟨(R u113 Z2518 113),Z7763,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩,⟨⟨Z995,(R Z5221 u79 79),Z995,Z995⟩,⟨Z1850,(R (R Z7003 u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2720 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4166 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1144,(R Z5766 u96 96),Z1144,Z1144⟩,⟨(R u56 Z2052 56),(R (R Z7456 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2995 u124 124)⟩,⟨⟨Z360,(R (R (R Z4758 u72 72) u78 78) u96 96),Z360,Z360⟩,⟨Z1317,Z6486,Z1317,Z1317⟩,⟨(R u109 Z2317 109),(R (R Z7654 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3262 u111 111)⟩,⟨⟨(R Z696 u30 30),(R Z5094 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1582,(R Z6847 u64 64),Z1582,Z1582⟩,⟨(R u113 Z2552 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3546⟩,⟨⟨Z1017,(R (R Z5269 u79 79) u96 96),Z1017,Z1017⟩,⟨Z1882,(R Z7033 u64 64),Z1882,Z1882⟩,Z2779,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,(R Z5317 u96 96),Z1037,Z1037⟩,⟨Z1965,Z7152,Z1965,Z1965⟩,(R u56 Z2843 56)⟩,⟨⟨Z194,(R Z4231 u79 79),Z194,Z194⟩,⟨(R u87 Z1191 87),Z6058,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2155,Z7508,Z2155,Z2155⟩,(R u109 Z3134 109)⟩,⟨⟨Z477,(R (R Z4803 u72 72) u96 96),Z477,Z477⟩,⟨(R Z1359 u94 94),Z6618,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2363 109),(R Z7686 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3378⟩,⟨⟨Z908,(R (R Z5156 u78 78) u96 96),Z908,Z908⟩,⟨Z1754,(R (R Z6892 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7819,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3982 u72 72) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1078,(R Z5465 u96 96),Z1078,Z1078⟩,⟨Z1986,(R (R Z7258 u30 30) u94 94),Z1986,Z1986⟩,(R u49 Z2902 49)⟩,⟨⟨Z250,(R Z4430 u96 96),Z250,Z250⟩,⟨Z1218,Z6218,Z1218,Z1218⟩,⟨(R u43 Z2216 43),Z7558,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u43 Z525 43),(R Z4868 u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z6736,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u113 Z2506 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩,⟨⟨(R u27 Z944 27),(R (R Z5198 u79 79) u96 96),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1784,Z6976,Z1784,Z1784⟩,(R (R Z2679 u120 120) u124 124),Z3679⟩⟩,⟨⟨⟨Z88,(R Z4132 u78 78),Z88,Z88⟩,⟨Z1122,(R Z5710 u96 96),Z1122,Z1122⟩,⟨Z2020,(R (R Z7425 u30 30) u94 94),Z2020,Z2020⟩,Z2963⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4584 u96 96),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1299,(R Z6398 u64 64),Z1299,Z1299⟩,⟨(R u45 Z2300 45),(R Z7622 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3237 u59 59)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5077 u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1513 u94 94),Z6798,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2522,(R (R Z7771 u30 30) u94 94),Z2522,Z2522⟩,Z3496⟩,⟨⟨Z999,(R Z5239 u79 79),Z999,Z999⟩,⟨Z1858,(R (R Z7007 u30 30) u94 94),Z1858,Z1858⟩,Z2734,Z3733⟩⟩,⟨⟨⟨Z151,(R Z4186 u78 78),Z151,Z151⟩,⟨(R u87 Z1175 87),(R Z5773 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u56 Z2059 56),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3037 107)⟩,⟨⟨Z369,(R (R Z4766 u72 72) u78 78),Z369,Z369⟩,⟨Z1327,(R (R Z6534 u30 30) u94 94),Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R (R Z7658 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩,⟨⟨(R Z748 u16 16),(R Z5101 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z6851 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2556 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩,⟨⟨Z1021,(R (R Z5276 u79 79) u96 96),Z1021,Z1021⟩,⟨(R Z1888 u108 108),(R (R Z7073 u30 30) u94 94),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R Z2783 u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R Z5374 u96 96),Z1041,Z1041⟩,⟨Z1969,(R (R Z7193 u30 30) u94 94),Z1969,Z1969⟩,(R u56 Z2850 56)⟩,⟨⟨(R u65 Z221 65),(R Z4247 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1195 87),Z6082,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2178,Z7526,Z2178,Z2178⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z483 u12 12),(R Z4830 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u27 Z1371 27),Z6662,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R (R Z7697 u30 30) u94 94),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,Z3388⟩,⟨⟨Z923,(R Z5164 u78 78),Z923,Z923⟩,⟨Z1769,(R (R Z6908 u30 30) u94 94),Z1769,Z1769⟩,⟨Z2628,Z7834,Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4010 u72 72) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R Z5472 u96 96),Z1093,Z1093⟩,⟨Z1990,(R (R Z7263 u30 30) u94 94),Z1990,Z1990⟩,(R u113 Z2928 113)⟩,⟨⟨Z263,(R Z4554 u96 96),Z263,Z263⟩,⟨(R Z1222 u23 23),(R (R Z6314 u30 30) u94 94),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7579 u30 30) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3195⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5057 u78 78) u79 79),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u76 Z1453 76),Z6779,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2510 113),Z7754,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩,⟨⟨(R u87 Z981 87),(R Z5207 u79 79),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1819 107),(R (R Z6983 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4148 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z5741,Z1128,Z1128⟩,⟨Z2034,Z7438,Z2034,Z2034⟩,Z2979⟩,⟨⟨(R Z323 u23 23),Z4616,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1305,(R (R Z6457 u30 30) u94 94),Z1305,Z1305⟩,⟨(R u45 Z2308 45),Z7644,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3242⟩,⟨⟨(R u45 Z634 45),(R Z5081 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z6819,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2528 49),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨Z1003,(R Z5246 u79 79),Z1003,Z1003⟩,⟨Z1864,Z7016,Z1864,Z1864⟩,(R u56 Z2750 56),Z3767⟩⟩,⟨⟨⟨Z164,(R Z4204 u79 79),Z164,Z164⟩,⟨(R u87 Z1179 87),Z5789,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u56 Z2068 56),Z7474,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R Z378 u16 16),(R (R Z4771 u72 72) u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1337,(R (R Z6577 u30 30) u94 94),Z1337,Z1337⟩,⟨Z2329,Z7668,Z2329,Z2329⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z6855 u30 30) u64 64) u94 94),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2575,(R (R Z7792 u30 30) u94 94),Z2575,Z2575⟩,Z3578⟩,⟨⟨Z1025,(R Z5283 u79 79),Z1025,Z1025⟩,⟨(R u45 Z1905 45),(R (R Z7109 u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u56 Z2790 56),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u23 23),(R Z5381 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1975,(R (R Z7218 u30 30) u94 94),Z1975,Z1975⟩,(R u56 Z2859 56)⟩,⟨⟨(R u65 Z231 65),(R Z4273 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1199 87),(R (R Z6134 u30 30) u94 94),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2201,(R (R Z7534 u30 30) u94 94),Z2201,Z2201⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z489 76),(R Z4851 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u27 Z1384 27) u59 59),Z6690,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u49 Z2490 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3395⟩,⟨⟨Z928,(R Z5171 u78 78),Z928,Z928⟩,⟨Z1774,(R (R Z6937 u30 30) u94 94),Z1774,Z1774⟩,⟨(R u56 Z2647 56),Z7843,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,(R Z5608 u96 96),Z1099,Z1099⟩,⟨Z1994,Z7401,Z1994,Z1994⟩,Z2946⟩,⟨⟨Z270,(R Z4560 u96 96),Z270,Z270⟩,⟨(R u27 Z1255 27),Z6334,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2238 107),(R (R Z7597 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5063 u78 78) u79 79) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1489 u30 30),Z6785,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2514 113),Z7759,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩,⟨⟨Z991,(R Z5214 u79 79),Z991,Z991⟩,⟨Z1833,Z6996,Z1833,Z1833⟩,(R u113 Z2713 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4156 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R Z5759 u96 96),Z1137,Z1137⟩,⟨(R Z2046 u111 111),(R Z7452 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2991⟩,⟨⟨Z354,(R (R Z4752 u72 72) u78 78),Z354,Z354⟩,⟨Z1310,Z6470,Z1310,Z1310⟩,⟨(R u45 Z2312 45),Z7650,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3252⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5089 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1575,Z6824,Z1575,Z1575⟩,⟨(R u49 Z2532 49),(R (R Z7779 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3522⟩,⟨⟨Z1007,(R Z5262 u79 79),Z1007,Z1007⟩,⟨Z1873,Z7024,Z1873,Z1873⟩,Z2769,Z3774⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4217 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1183 87),Z5982,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u112 Z2086 112),Z7480,(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4776 u72 72) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z6586 u30 30) u94 94),Z1347,Z1347⟩,⟨(R u45 Z2337 45),Z7675,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5141 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6869,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2588 49),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨Z1029,(R Z5290 u79 79),Z1029,Z1029⟩,⟨(R u109 Z1931 109),(R (R Z7137 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2828 87),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34122 ok34122)
