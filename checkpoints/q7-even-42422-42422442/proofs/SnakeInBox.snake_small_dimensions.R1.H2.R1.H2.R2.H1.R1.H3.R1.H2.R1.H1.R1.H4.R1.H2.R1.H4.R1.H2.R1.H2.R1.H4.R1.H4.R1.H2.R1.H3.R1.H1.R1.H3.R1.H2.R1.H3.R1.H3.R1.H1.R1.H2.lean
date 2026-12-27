import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s23696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 92363272028188) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 87970862792724) (lf 62128917192783) (lf 62128917192783)) (lf 69826572574827)) (node (node (lf 110512261177481) (lf 15033172035) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550824083) (lf 9372026945722454507560) (lf 12550824083) (lf 12550824083)) (node (lf 581655) (lf 1098976176351641650) (lf 581655) (lf 581655)) (lf 16443416757)) (node (node (lf 9731956877) (lf 116557896908816) (lf 9731956877) (lf 9731956877)) (node (lf 69823350956063) (lf 1004400584444756004) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 1098971775351849002) (lf 2089183) (lf 2089183)) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 113261241024556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906181) (lf 720654015100207116) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959) (lf 3277107))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 954873077803057180) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595533) (lf 801722101290909716) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946281)) (node (node (lf 13624500363) (lf 139651063988252) (lf 13624500363) (lf 13624500363)) (node (lf 16443154611) (lf 9298113878533520130106) (lf 16443154611) (lf 16443154611)) (node (lf 1777877) (lf 1098986071956291652) (lf 1777877) (lf 1777877)) (lf 8389615723)) (node (node (lf 10403094675) (lf 918813493921579024) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 134155384815672) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1099008059235991608) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 417827) (lf 12482773050) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1062937482385784844) (lf 1679437) (lf 1679437)) (lf 15638241449) (lf 3178821))) (node (node (node (lf 9463472261) (lf 107212047613968) (lf 9463472261) (lf 9463472261)) (node (lf 1564843) (lf 9297969747952281223198) (lf 1564843) (lf 1564843)) (node (lf 132505178546321) (lf 765702107344224292) (lf 132505178546321) (lf 132505178546321)) (lf 17248952557)) (node (node (lf 112711552835717) (lf 1135014320561684532) (lf 112711552835717) (lf 112711552835717)) (node (lf 171528109367348) (lf 1144052852273938496) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827019) (lf 6567806592340562624548) (lf 1827019) (lf 1827019)) (lf 1711436585663037532)) (node (node (lf 116560313360516) (lf 16107044892) (lf 116560313360516) (lf 116560313360516)) (node (lf 125908377247941) (lf 801728703729385480) (lf 125908377247941) (lf 125908377247941)) (lf 1990891) (lf 3391773)) (node (node (lf 8412526040113757855906) (lf 17046683712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306960629957) (lf 882782497342423052) (lf 130306960629957) (lf 130306960629957)) (lf 16040943819) (lf 3457359))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (node (lf 1974445) (lf 9298239963929923944478) (lf 1974445) (lf 1974445)) (node (lf 102762974726246480931749908) (lf 1062940782262845478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727329300565)) (node (node (lf 113810124972175) (lf 1144026468625399884) (lf 113810124972175) (lf 113810124972175)) (node (lf 16845856939) (lf 1062972117002059788) (lf 16845856939) (lf 16845856939)) (node (lf 6241820701) (lf 140748494667812) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718)) (node (node (lf 12550660251) (lf 94569274638376) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874309) (lf 7674647250169005228040) (lf 57729796874309) (lf 57729796874309)) (lf 16443580645) (lf 3162407)) (node (node (lf 22542605918217) (lf 139651802185806) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644899552838074382) (lf 1062937482520002574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104127639725) (lf 3473761)))) (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 10994736873683535806474) (lf 918828887084204060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843418185) (lf 1044923084413141012) (lf 62127843418185) (lf 62127843418185)) (lf 13503521126143666995278)) (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638579237) (lf 8855392013067104190508) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 114359947362360) (lf 1728711) (lf 1728711)) (lf 8523800691)) (node (node (lf 88520417976457) (lf 139647641436176) (lf 88520417976457) (lf 88520417976457)) (node (lf 17114325179) (lf 1004417077119418404) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 140749434191922) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 138550008840236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 720657313635139596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129453998121) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417387) (lf 1080976068271767580) (lf 1417387) (lf 1417387)) (node (lf 114912858284177) (lf 936830091722686484) (lf 114912858284177) (lf 114912858284177)) (lf 1657386792662171752)) (node (node (lf 42332338626571) (lf 900827138461597726) (lf 42332338626571) (lf 42332338626571)) (node (lf 16443154597) (lf 1008916274136809536) (lf 16443154597) (lf 16443154597)) (node (lf 761931) (lf 1098992669026058320) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 1220629) (lf 9372080975723843518480) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 720652915320127496) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1153051259730493502) (lf 942183) (lf 942183)) (lf 3211535)) (node (node (lf 1466531) (lf 116560715481146) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 738667308461096972) (lf 59928820162573) (lf 59928820162573)) (lf 8855486620552901755048) (lf 3293509))) (node (node (node (lf 10000375941) (lf 107212047908880) (lf 10000375941) (lf 10000375941)) (node (lf 1368207) (lf 954849988058808350) (lf 1368207) (lf 1368207)) (node (lf 8855446076609906933904) (lf 882795697656070180) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175145169)) (node (node (lf 918828891648401546) (lf 1135014320964337722) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11585104751532957909018) (lf 9298167936022699835476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 7231925407792333471780) (lf 2056403) (lf 2056403)) (lf 17249050869)) (node (node (lf 10671546515) (lf 94568603549726) (lf 10671546515) (lf 10671546515)) (node (lf 8412634141899923931268) (lf 1044923083607834632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876069) (lf 3522845)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1098955282677432332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613) (lf 3375445))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (node (lf 11611218065) (lf 7600869298665473605672) (lf 11611218065) (lf 11611218065)) (node (lf 134704470204565) (lf 882798996190953514) (lf 134704470204565) (lf 134704470204565)) (lf 112434676543674628493180980)) (node (node (lf 13892706439) (lf 1135039060579942512) (lf 13892706439) (lf 13892706439)) (node (lf 16980074677) (lf 122606553661476) (lf 16980074677) (lf 16980074677)) (node (lf 15101305045) (lf 1153055656032239652) (lf 15101305045) (lf 15101305045)) (lf 1153061708313116862)) (node (node (lf 15944730714125) (lf 112161460944936) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 140746615619592) (lf 57729796874249) (lf 57729796874249)) (lf 15906676933) (lf 3309863)) (node (node (lf 57727112241161) (lf 139652204838996) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 765690005736996878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104396091565) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 1144016568389681180) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418129) (lf 6272631656766815633428) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735759)) (node (node (lf 1006739467) (lf 17047249022) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 9371864822732938641460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 17181179960) (lf 1630359) (lf 1630359)) (lf 17248887001)) (node (node (lf 10805715081) (lf 918813493921284112) (lf 10805715081) (lf 10805715081)) (node (lf 1564831) (lf 1099000915631702052) (lf 1564831) (lf 1564831)) (node (lf 141302345441489) (lf 9003083062545895768114) (lf 141302345441489) (lf 141302345441489)) (lf 3326211)) (node (node (lf 123156108132496) (lf 109963242962996) (lf 123156108132496) (lf 123156108132496)) (node (lf 8560262142083443753096) (lf 738678309214519308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13282128667113555558440) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 1135023662652096540) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 1153025968144105492) (lf 123709085556937) (lf 123709085556937)) (lf 16175194349)) (node (node (lf 42334217707533) (lf 1134996726899245086) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819259559) (lf 1144026463994478656) (lf 12819259559) (lf 12819259559)) (node (lf 614427) (lf 1099008062188847212) (lf 614427) (lf 614427)) (lf 17114816747)) (node (node (lf 46732801187861) (lf 12080021532) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 720654014831771656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1153051260938453072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 88255274414894044227608610) (lf 139650460008506) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100344827939109294114947084) (lf 1153012773467504652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742763) (lf 3490121))) (node (node (node (lf 13221666949) (lf 1144021517400522768) (lf 13221666949) (lf 13221666949)) (node (lf 1958031) (lf 8265069173412979130398) (lf 1958031) (lf 1958031)) (node (lf 1728707) (lf 1071946882005975076) (lf 1728707) (lf 1728707)) (lf 7852679219)) (node (node (lf 43432789811215) (lf 138551552344128) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325107) (lf 9372081013107238862932) (lf 12819325107) (lf 12819325107)) (node (lf 2056347) (lf 8781451909986754379812) (lf 2056347) (lf 2056347)) (lf 16980549853)) (node (node (lf 1237127) (lf 109961766567966) (lf 1237127) (lf 1237127)) (node (lf 5302198343) (lf 6567779555349635563528) (lf 5302198343) (lf 5302198343)) (lf 7047258149) (lf 3490079)) (node (node (lf 10847144904496058220550) (lf 116561923440716) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 9003074034455920082956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722466349) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 1597504) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289668610479358230546) (lf 918826688061112360) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9002984002601856041108) (lf 1071950180540858410) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662517)) (node (node (lf 9346855575561) (lf 92368640737296) (lf 9346855575561) (lf 9346855575561)) (node (lf 138550948823212) (lf 14966587448) (lf 138550948823212) (lf 138550948823212)) (node (lf 16980353237) (lf 140748628885542) (lf 16980353237) (lf 16980353237)) (lf 17249067249)) (node (node (lf 1279072873654468620) (lf 131952670539816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485861384) (lf 9002893888271801679880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15369543845) (lf 3244331)) (node (node (lf 11342766245) (lf 138554572243056) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 8707800029585975410702) (lf 1712209) (lf 1712209)) (lf 139104127393965) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 123151745286172) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8707601874500905631764) (lf 62128917192721) (lf 62128917192721)) (lf 17114718439)) (node (node (lf 9597722763) (lf 116561319460892) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 1135009369000771642) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 140750240350270) (lf 5973385289) (lf 5973385289)) (lf 16376463576)) (node (node (lf 7674566190327676371080) (lf 711647910256951312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 175926223028280) (lf 122607492333618) (lf 175926223028280) (lf 175926223028280)) (node (lf 8302034753247350751392) (lf 1098992666072973368) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211529)) (node (node (lf 15033704592) (lf 123157382692916) (lf 15033704592) (lf 15033704592)) (node (lf 13893214411) (lf 87970325921804) (lf 13893214411) (lf 13893214411)) (lf 15638257865) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 1417357) (lf 1135039055815114780) (lf 1417357) (lf 1417357)) (node (lf 123709085556881) (lf 9003074038853966594068) (lf 123709085556881) (lf 123709085556881)) (lf 16175194321)) (node (node (lf 112709673787531) (lf 1135014319756378152) (lf 112709673787531) (lf 112709673787531)) (node (lf 11946737814) (lf 1144027563506122816) (lf 11946737814) (lf 11946737814)) (node (lf 1810643) (lf 140753864228980) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 98966046916740) (lf 13690830876) (lf 98966046916740) (lf 98966046916740)) (node (lf 125907840344261) (lf 1153002877594271752) (lf 125907840344261) (lf 125907840344261)) (lf 1876163) (lf 3178773)) (node (node (lf 99517413531813) (lf 14227767360) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 1153014972490792972) (lf 112713566560397) (lf 112713566560397)) (lf 16846266603) (lf 3457357))) (node (node (node (lf 1006706695) (lf 10940039198) (lf 1006706695) (lf 1006706695)) (node (lf 16040583311) (lf 9298113863140357341214) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 801732003874881574) (lf 64327135043605) (lf 64327135043605)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 927853686511222860) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824107) (lf 950373879711924232) (lf 12550824107) (lf 12550824107)) (node (lf 6510321741) (lf 936838887815708708) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 3959660571) (lf 123155906297886) (lf 3959660571) (lf 3959660571)) (node (lf 13490512007) (lf 7674593206973476683784) (lf 13490512007) (lf 13490512007)) (lf 7852564549) (lf 3227941)) (node (node (lf 1368199) (lf 116562057658446) (lf 1368199) (lf 1368199)) (node (lf 100949364644900102929465414) (lf 747685508603494414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110016824868412175078228012) (lf 3318163))) (node (node (node (lf 9740205152083120300038) (lf 14228414548) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12550840499) (lf 1080956277062369320) (lf 12550840499) (lf 12550840499)) (node (lf 974937) (lf 882803394237464626) (lf 974937) (lf 974937)) (lf 16980549845)) (node (node (lf 10035389073414974177288) (lf 9664200720) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16912908460) (lf 134155385176180) (lf 16912908460) (lf 16912908460)) (node (lf 1040479) (lf 9002812842170206535722) (lf 1040479) (lf 1040479)) (lf 141304224686305)) (node (node (lf 10551960965571011592206) (lf 102266124582956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614601) (lf 8781587002582412951560) (lf 114912455614601) (lf 114912455614601)) (lf 16040927463) (lf 3457325)) (node (node (lf 15637749925) (lf 86865713807388) (lf 15637749925) (lf 15637749925)) (node (lf 44535523155985) (lf 738678309751390228) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368015970476) (lf 3195245))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 32438613270539) (lf 927833887449874460) (lf 32438613270539) (lf 32438613270539)) (node (lf 53331750412305) (lf 855771900063236116) (lf 53331750412305) (lf 53331750412305)) (lf 69826572574823)) (node (node (lf 756683911430455428) (lf 15033983072) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16308986035) (lf 9372080988917983051816) (lf 16308986035) (lf 16308986035)) (node (lf 974871) (lf 140749435043890) (lf 974871) (lf 974871)) (lf 139104664461525)) (node (node (lf 9731956873) (lf 123154966773776) (lf 9731956873) (lf 9731956873)) (node (lf 69823216705567) (lf 116009483042852) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 9003074050948594499626) (lf 1826975) (lf 1826975)) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 116559775957036) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595131529) (lf 639588116658765836) (lf 128106595131529) (lf 128106595131529)) (lf 1908841) (lf 3309875))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 1351139264859291684) (lf 1008916274136809500) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114912858316945) (lf 8707664924895688933396) (lf 114912858316945) (lf 114912858316945)) (lf 62129856946257)) (node (node (lf 7453250302387237781643) (lf 878296495940796446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 9371900854828492554298) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 140750643003460) (lf 15101272265) (lf 15101272265)) (lf 8389615675)) (node (node (lf 12013707411) (lf 1008885487811166224) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 140751649882174) (lf 614467) (lf 614467)) (node (lf 942181) (lf 140753863868472) (lf 942181) (lf 942181)) (lf 3244301)) (node (node (lf 1351843) (lf 109963645616186) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 1071944681640542220) (lf 44535388921869) (lf 44535388921869)) (lf 16175145161) (lf 3195205))) (node (node (node (lf 10000343173) (lf 878288798419763216) (lf 10000343173) (lf 10000343173)) (node (lf 1400975) (lf 7600896314765679738910) (lf 1400975) (lf 1400975)) (node (lf 132506252353681) (lf 801730904363253796) (lf 132506252353681) (lf 132506252353681)) (lf 16175177937)) (node (node (lf 774698310208405636) (lf 918841538850160698) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 171527639564328) (lf 9298167931624653324364) (lf 171527639564328) (lf 171527639564328)) (node (lf 2056415) (lf 765702100364902436) (lf 2056415) (lf 2056415)) (lf 17249050875)) (node (node (lf 1237015) (lf 16912449564) (lf 1237015) (lf 1237015)) (node (lf 117111747289221) (lf 87970057486344) (lf 117111747289221) (lf 117111747289221)) (lf 1925315) (lf 3440925)) (node (node (lf 8412490009117514285188) (lf 112163608428616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121509793800333) (lf 1044912086343680012) (lf 121509793800333) (lf 121509793800333)) (lf 16040943787) (lf 3490127))) (node (node (node (lf 11208302727) (lf 12482723875) (lf 11208302727) (lf 11208302727)) (node (lf 1384593) (lf 6862963506918730334248) (lf 1384593) (lf 1384593)) (node (lf 134704738771141) (lf 1098969579281874982) (lf 134704738771141) (lf 134704738771141)) (lf 68727329169461)) (node (node (lf 13892722831) (lf 1008922877850550356) (lf 13892722831) (lf 13892722831)) (node (lf 105015911276715) (lf 140751649472524) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 9002947946860493013028) (lf 8389369933) (lf 8389369933)) (lf 141304358985967)) (node (node (lf 12550627475) (lf 98967321215016) (lf 12550627475) (lf 12550627475)) (node (lf 44535120437257) (lf 9002812823478508863496) (lf 44535120437257) (lf 44535120437257)) (lf 15638241477) (lf 3211559)) (node (node (lf 57727112241189) (lf 123159530176596) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967695) (lf 1098966279539032078) (lf 131405666967695) (lf 131405666967695)) (lf 130307900154029) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 90068884532266470469812234) (lf 1080958476085461020) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388905489) (lf 1062937482922655764) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735787)) (node (node (lf 900812294115631238) (lf 17046683683) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 31339638579221) (lf 9371900847131911159852) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 127554087092280) (lf 1728663) (lf 1728663)) (lf 8523800679)) (node (node (lf 9731940489) (lf 711647907975233552) (lf 9731940489) (lf 9731940489)) (node (lf 12819325087) (lf 1062972118612672548) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 9002893911361545863218) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 139649520484396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560226109437932765320) (lf 6051198665889813790732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13282160193960349040712) (lf 3359035))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 1135019264605519900) (lf 15906218155) (lf 15906218155)) (node (lf 132506252353743) (lf 1062930883168108564) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792662171728)) (node (node (lf 15944059559941) (lf 918841536971112478) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443154581) (lf 1080973869248479296) (lf 16443154581) (lf 16443154581)) (node (lf 1007709) (lf 1062977066146562152) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 46731190509587) (lf 10603446300) (lf 46731190509587) (lf 46731190509587)) (node (lf 1613893) (lf 630578718380752904) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1153051260133146692) (lf 942187) (lf 942187)) (lf 3293455)) (node (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 9002749775282748817420) (lf 59928551661581) (lf 59928551661581)) (lf 1925227) (lf 3342661))) (node (node (node (lf 11074117765) (lf 918841536031588368) (lf 11074117765) (lf 11074117765)) (node (lf 1958055) (lf 7600959365160463040542) (lf 1958055) (lf 1958055)) (node (lf 8855446076609772716176) (lf 936838893184614436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17248952529)) (node (node (lf 918828891447050372) (lf 1144021520219095098) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11585104751532957843482) (lf 9371954912317672259668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728667) (lf 7674647265562168016932) (lf 1728667) (lf 1728667)) (lf 17249050861)) (node (node (lf 1237139) (lf 98966650126366) (lf 1237139) (lf 1237139)) (node (lf 8412670170696942895236) (lf 1062937482117349384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315726437) (lf 3359007)) (node (node (lf 1324080283297005574) (lf 131954818023496) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8117504253868195217548) (lf 7674728317161321299980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727060930661) (lf 3391829))) (node (node (node (lf 22541129293831) (lf 524323) (lf 22541129293831) (lf 22541129293831)) (node (lf 16174653585) (lf 9371756729744811786280) (lf 16174653585) (lf 16174653585)) (node (lf 9003002018649834406084) (lf 936842191719497770) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936101521842143284)) (node (node (lf 13892837519) (lf 1144052856904466556) (lf 13892837519) (lf 13892837519)) (node (lf 16980074669) (lf 116009886548010) (lf 16980074669) (lf 16980074669)) (node (lf 15101305037) (lf 765703199876530214) (lf 15101305037) (lf 15101305037)) (lf 1148555359906676926)) (node (node (lf 1279038238836817932) (lf 113260972589096) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676901) (lf 3326247)) (node (node (lf 31338833158153) (lf 131956428636256) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 1153014972625010702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104127590605) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 112155286831132) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 6567779561946705330196) (lf 62128917192777) (lf 62128917192777)) (lf 17114734831)) (node (node (lf 2885787659) (lf 107212987154460) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 8265096207105371308084) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917878626533526) (lf 882809991307231294) (lf 999917878626533526) (lf 999917878626533526)) (lf 140753864818904)) (node (node (lf 114909770817673) (lf 927820693310242832) (lf 114909770817673) (lf 114909770817673)) (node (lf 2089151) (lf 1062972119015325738) (lf 2089151) (lf 2089151)) (node (lf 123709622460577) (lf 1153055656971763762) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 15033704606) (lf 112162266251316) (lf 15033704606) (lf 15033704606)) (node (lf 1663051) (lf 747685508469276684) (lf 1663051) (lf 1663051)) (lf 13282160193960348811304) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 1144030862041055260) (lf 15906218155) (lf 15906218155)) (node (lf 132505178579145) (lf 1153029266679037972) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363561)) (node (node (lf 42334217805837) (lf 1135014319085289502) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013854871) (lf 1008919572671742016) (lf 12013854871) (lf 12013854871)) (node (lf 1007643) (lf 140753327358060) (lf 1007643) (lf 1007643)) (lf 17114816699)) (node (node (lf 10182981059645083369476) (lf 12482723868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681115941660810297348) (lf 7674485120582419595272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1153052360450097232) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 88255274378863047984037892) (lf 13422362688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939107644646129676) (lf 6567806579146423091212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449960523) (lf 3244363))) (node (node (node (lf 13221798021) (lf 1335324) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 8855364983772758523934) (lf 16040419495) (lf 16040419495)) (node (lf 1990867) (lf 1098968479770247204) (lf 1990867) (lf 1990867)) (lf 7986896947)) (node (node (lf 43432789794823) (lf 918844288233209928) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819325099) (lf 9298240000213807661152) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956932425629850) (lf 9002812838871671652388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980484317)) (node (node (lf 1269787) (lf 112160789856286) (lf 1269787) (lf 1269787)) (node (lf 6912811079) (lf 738665109437841416) (lf 6912811079) (lf 6912811079)) (lf 7852630117) (lf 3522847)) (node (node (lf 1324114368157466630) (lf 123158993305676) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898083468) (lf 1153051256375050252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68726792233005) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 13423370312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11289920815357093109794) (lf 927833887450071080) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 9003002017000365523092) (lf 1098971778305130538) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213)) (node (node (lf 44531361898509) (lf 94567664025616) (lf 44531361898509) (lf 44531361898509)) (node (lf 16912957620) (lf 116011631378500) (lf 16912957620) (lf 16912957620)) (node (lf 16980353229) (lf 1153035864956862502) (lf 16980353229) (lf 16980353229)) (lf 17249067233)) (node (node (lf 10478164980977407000588) (lf 138549740404776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455614661) (lf 1153029265873731592) (lf 114912455614661) (lf 114912455614661)) (lf 7449944167) (lf 3260715)) (node (node (lf 11342766217) (lf 139654083887216) (lf 11342766217) (lf 11342766217)) (node (lf 44535523156041) (lf 8781587005880947834894) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007368016167116) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 138546787123228) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 9002749779680795328532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114718415)) (node (node (lf 10403029131) (lf 123158389325852) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 1144016568389730362) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 936856485370658884) (lf 6510288969) (lf 6510288969)) (lf 17181769944)) (node (node (lf 1204243) (lf 8264852992934283558928) (lf 1204243) (lf 1204243)) (node (lf 21475369022) (lf 1098994319501459506) (lf 21475369022) (lf 21475369022)) (node (lf 9445746397716005191840) (lf 140751447654456) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227913)) (node (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 882793497290637324) (lf 15772262603) (lf 15772262603)) (lf 15638257833) (lf 3506497))) (node (node (node (lf 2483200005) (lf 1597475) (lf 2483200005) (lf 2483200005)) (node (lf 1941677) (lf 756691603112132638) (lf 1941677) (lf 1941677)) (node (lf 132505178579089) (lf 1153051256911921172) (lf 132505178579089) (lf 132505178579089)) (lf 141303419347177)) (node (node (lf 112711552835723) (lf 927848737165393964) (lf 112711552835723) (lf 112711552835723)) (node (lf 12752044182) (lf 1144030862041055296) (lf 12752044182) (lf 12752044182)) (node (lf 1810635) (lf 6567788577942053109796) (lf 1810635) (lf 1810635)) (lf 1711436586065756268)) (node (node (lf 116558232961156) (lf 13825064988) (lf 116558232961156) (lf 116558232961156)) (node (lf 112713432342661) (lf 738678308946083848) (lf 112713432342661) (lf 112713432342661)) (lf 1925351) (lf 3277077)) (node (node (lf 99517413499013) (lf 15033172032) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871693) (lf 801717703244398604) (lf 130305886871693) (lf 130305886871693)) (lf 15906726091) (lf 3490125))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176328683662) (lf 9371900839435329765406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632900) (lf 91270202982438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1126034063570387122)) (node (node (lf 9731956875) (lf 954875284275494988) (lf 9731956875) (lf 9731956875)) (node (lf 12550824091) (lf 1004417075240370184) (lf 12550824091) (lf 12550824091)) (node (lf 8389402717) (lf 1044925280483213348) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902398014)) (node (node (lf 3959676955) (lf 131951999451166) (lf 3959676955) (lf 3959676955)) (node (lf 13893165191) (lf 1153012773199069192) (lf 13893165191) (lf 13893165191)) (lf 7852564517) (lf 3260709)) (node (node (lf 1892519) (lf 123159127523406) (lf 1892519) (lf 1892519)) (node (lf 100948774286038799349235726) (lf 765699907113009166) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091627) (lf 3375457))) (node (node (node (lf 9740205152083120300036) (lf 14228676692) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12148170899) (lf 1134999473396121640) (lf 12148170899) (lf 12148170899)) (node (lf 729111) (lf 936846589766008882) (lf 729111) (lf 729111)) (lf 16980549813)) (node (node (lf 1225023080250851340) (lf 109960827043856) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564735) (lf 17181179999) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 882798990016839722) (lf 778271) (lf 778271)) (lf 17248952545)) (node (node (lf 10551960982613777399830) (lf 11543248940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147913) (lf 9002947931467330224136) (lf 128106595147913) (lf 128106595147913)) (lf 15638257863) (lf 3162419)) (node (node (lf 128104447385737) (lf 918821190502694940) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 747685509006147604) (lf 53331750412361) (lf 53331750412361)) (lf 9298226494919463764140) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 10994520700901422022666) (lf 1008898681950502940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434513) (lf 882793497827508244) (lf 62127843434513) (lf 62127843434513)) (lf 69826572574799)) (node (node (lf 900799099506311300) (lf 16107724912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061900174174208146) (lf 7527082324569524437036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777863) (lf 104464342564920) (lf 1777863) (lf 1777863)) (lf 139104664330421)) (node (node (lf 10805715087) (lf 131951059927056) (lf 10805715087) (lf 10805715087)) (node (lf 1564859) (lf 122606552809508) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 1062947375842525234) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 123156845821996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668971721) (lf 8707502790911056789516) (lf 128107668971721) (lf 128107668971721)) (lf 62129454243881) (lf 3178809))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1351139264859291660) (lf 1135017065582231580) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 123709085573321) (lf 9002812830075578630164) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695761)) (node (node (lf 1155085) (lf 837759151492251678) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 9372026955618059157562) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843417) (lf 1062963872007028816) (lf 1843417) (lf 1843417)) (lf 8523833403)) (node (node (lf 12013723795) (lf 1143993478645547024) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 1062965524495695952) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 1153029269497610302) (lf 827459) (lf 827459)) (lf 3326221)) (node (node (lf 1368227) (lf 112162668904506) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 1098966279404814348) (lf 42336231399437) (lf 42336231399437)) (lf 16175145129) (lf 3227973))) (node (node (node (lf 11074084997) (lf 878296495001272336) (lf 11074084997) (lf 11074084997)) (node (lf 1958059) (lf 7822257243650597011486) (lf 1958059) (lf 1958059)) (node (lf 8265082710607389065360) (lf 90170691354660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419314385)) (node (node (lf 918813498284261508) (lf 1008913531397734458) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 9298167932724164952142) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 9002776810074652622884) (lf 1826971) (lf 1826971)) (lf 16980599029)) (node (node (lf 2080563219) (lf 17046683676) (lf 2080563219) (lf 2080563219)) (node (lf 8412670172896167502018) (lf 882793497022201864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925283) (lf 3473693)) (node (node (lf 8412526037914533249156) (lf 113263120072776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886822541) (lf 1062926485121597452) (lf 130305886822541) (lf 130305886822541)) (lf 15772246187) (lf 3539279))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 1974441) (lf 774711499179786280) (lf 1974441) (lf 1974441)) (node (lf 121510330671253) (lf 801734202898137130) (lf 121510330671253) (lf 121510330671253)) (lf 13724936101522781798452)) (node (node (lf 10671480971) (lf 1135030262339436640) (lf 10671480971) (lf 10671480971)) (node (lf 9224227823600260169882) (lf 140751649538068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 1153035864822644772) (lf 6241755165) (lf 6241755165)) (lf 1153061709118554334)) (node (node (lf 12550627467) (lf 102265856147496) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745221) (lf 936823494652919816) (lf 57730333745221) (lf 57730333745221)) (lf 15638241445) (lf 3227943)) (node (node (lf 31338833174537) (lf 131955623329876) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 6567779558648170446862) (lf 131405532684431) (lf 131405532684431)) (lf 139104396091621) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 102258876825628) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192781) (lf 1098966279941685268) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090831)) (node (node (lf 900812294115631236) (lf 17046986878) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325255864371) (lf 9371783757939645825076) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 129753110380600) (lf 1827015) (lf 1827015)) (lf 17248985321)) (node (node (lf 10805715085) (lf 837748699420655632) (lf 10805715085) (lf 10805715085)) (node (lf 17114325179) (lf 1071979317867429924) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348688) (lf 9002947954557074407474) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443)) (node (node (lf 123705863954577) (lf 102266661453876) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262138234951729288) (lf 666609714423037964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282160193960349040680) (lf 3391803))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 954876376337989660) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573265) (lf 1098959680723943444) (lf 123709085573265) (lf 123709085573265)) (lf 1657386792662138960)) (node (node (lf 24740957921293) (lf 954870333990141982) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 1080976068271767616) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1099005863165591656) (lf 761883) (lf 761883)) (lf 16980598971)) (node (node (lf 46732801122323) (lf 11274616860) (lf 46732801122323) (lf 46732801122323)) (node (lf 46734412161093) (lf 7674476113383164837896) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 1153049061915164752) (lf 876611) (lf 876611)) (lf 3326223)) (node (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947140) (lf 1153011673955860492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976939) (lf 3408201))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 13221601413) (lf 13221601413)) (node (lf 1564815) (lf 8265042151815214858270) (lf 1564815) (lf 1564815)) (node (lf 696403) (lf 1044925284241702948) (lf 696403) (lf 696403)) (lf 9445818464107210014928)) (node (node (lf 918828891648401540) (lf 109964249595968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104749883086422042) (lf 9298239993616737894484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056395) (lf 8560090981101837107236) (lf 2056395) (lf 2056395)) (lf 17249050845)) (node (node (lf 10671546503) (lf 102265185058846) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172895966150788) (lf 1098966279136378888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852597349) (lf 3408159)) (node (node (lf 1324114368224616482) (lf 138551887888456) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8707800064226900869260) (lf 1153029266142167052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727060930637) (lf 3424597))) (node (node (node (lf 40133315338247) (lf 1335360) (lf 40133315338247) (lf 40133315338247)) (node (lf 131952939434128) (lf 9371783751342576058408) (lf 131952939434128) (lf 131952939434128)) (node (lf 8117540287063797563540) (lf 1044928582776586282) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549875)) (node (node (lf 7600770206283894702214) (lf 9663905808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980025517) (lf 122606956314666) (lf 16980025517) (lf 16980025517)) (node (lf 16980386013) (lf 9002812839971183280166) (lf 16980386013) (lf 16980386013)) (lf 17249067261)) (node (node (lf 10478164980977407000588) (lf 116559507521576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 1153025967338799112) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443547845) (lf 3162411)) (node (node (lf 57728185999397) (lf 138553498501216) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125265038) (lf 9002812826777043746830) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104127590573) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 15772115115) (lf 113254932676636) (lf 15772115115) (lf 15772115115)) (node (lf 53331750363153) (lf 738671706507608084) (lf 53331750363153) (lf 53331750363153)) (lf 16175194319)) (node (node (lf 5033271307) (lf 109964249595932) (lf 5033271307) (lf 5033271307)) (node (lf 31339638464533) (lf 8855392017465150701620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1062953976402378814) (lf 1777753) (lf 1777753)) (lf 17181868264)) (node (node (lf 14026940553) (lf 1008885487810871312) (lf 14026940553) (lf 14026940553)) (node (lf 17114325151) (lf 1099000916034355242) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 1098982770468175928) (lf 141302345375905) (lf 141302345375905)) (lf 3514795)) (node (node (lf 123156108132496) (lf 113261777895476) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302231115) (lf 765699906978791436) (lf 5302231115) (lf 5302231115)) (lf 13282160193960214593576) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 1417381) (lf 1080987063388209180) (lf 1417381) (lf 1417381)) (node (lf 114912724066449) (lf 9002947938064399990804) (lf 114912724066449) (lf 114912724066449)) (lf 16175194345)) (node (node (lf 81000833945388945089052676) (lf 1144021518340046878) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12752142502) (lf 1080977167783411776) (lf 12752142502) (lf 12752142502)) (node (lf 104576584825608356753915930) (lf 1099009161700474990) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846315707)) (node (node (lf 117110136283283) (lf 524316) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115943859833552900) (lf 720657313366704136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925349) (lf 3457297)) (node (node (lf 88255274414891845003001860) (lf 13690830912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 765688906225369100) (lf 114912724082829) (lf 114912724082829)) (lf 7449960491) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 1597468) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040419471) (lf 8265096195010743402526) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 140748495519780) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 9961376916589078724614) (lf 927851487487967304) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819325083) (lf 9372081019704308629600) (lf 12819325083) (lf 12819325083)) (node (lf 1810525) (lf 1153019372147982372) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 2080612379) (lf 113260301500446) (lf 2080612379) (lf 2080612379)) (node (lf 13893181639) (lf 7674584199774221926408) (lf 13893181639) (lf 13893181639)) (lf 7315693637) (lf 3178789)) (node (node (lf 1384615) (lf 138552156323916) (lf 1384615) (lf 1384615)) (node (lf 1695823) (lf 720657313769357326) (lf 1695823) (lf 1695823)) (lf 110016824881924623630630988) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 13691805772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11289920812058490978322) (lf 954855485616947240) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729171) (lf 140748898172970) (lf 729171) (lf 729171)) (lf 139104664576181)) (node (node (lf 44531361898505) (lf 98965710602256) (lf 44531361898505) (lf 44531361898505)) (node (lf 16912957612) (lf 122608701145156) (lf 16912957612) (lf 16912957612)) (node (lf 794719) (lf 801734195918815274) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 1279072873654419468) (lf 139649252048936) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128106595147973) (lf 8560226073697495678984) (lf 128106595147973) (lf 128106595147973)) (lf 7047274535) (lf 3309867)) (node (node (lf 15637749927) (lf 139654889193596) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 1153035863346249742) (lf 53331750412365) (lf 53331750412365)) (lf 9298240007368016167084) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 139646432968732) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858317001) (lf 1153011674492731412) (lf 114912858317001) (lf 114912858317001)) (lf 9372026984762366017742)) (node (node (lf 11476770955) (lf 131954482479132) (lf 11476770955) (lf 11476770955)) (node (lf 12148170917) (lf 8265096210403906191418) (lf 12148170917) (lf 12148170917)) (node (lf 15101272277) (lf 1044942876427747396) (lf 15101272277) (lf 15101272277)) (lf 2056315)) (node (node (lf 3422724115) (lf 9297870661063897497616) (lf 3422724115) (lf 3422724115)) (node (lf 21475369016) (lf 1099000916571226162) (lf 21475369016) (lf 21475369016)) (node (lf 9445746397715736690848) (lf 1062977062656868408) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293449)) (node (node (lf 319523) (lf 138550545711156) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 936836692819181580) (lf 13758980235) (lf 13758980235)) (lf 16175145189) (lf 3522881))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 11611185293) (lf 9297915704756752678942) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353737) (lf 1153055654958497812) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856721)) (node (node (lf 112709673787525) (lf 1080971124496269356) (lf 112709673787525) (lf 112709673787525)) (node (lf 104465551376534) (lf 1080987063388209216) (lf 104465551376534) (lf 104465551376534)) (node (lf 2056413) (lf 747687701855387684) (lf 2056413) (lf 2056413)) (lf 1711436586065756252)) (node (node (lf 116560313360530) (lf 14227767324) (lf 116560313360530) (lf 116560313360530)) (node (lf 125908377215173) (lf 747685508200841224) (lf 125908377215173) (lf 125908377215173)) (lf 1990887) (lf 3293461)) (node (node (lf 125906229436549) (lf 16107044928) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 8707664920497642422284) (lf 114912724033677) (lf 114912724033677)) (lf 15906726059) (lf 3359055))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (node (lf 1417385) (lf 9298167906335885885470) (lf 1417385) (lf 1417385)) (node (lf 102762089264516544363790356) (lf 882796797167697958) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 9731956871) (lf 1080976073842098252) (lf 9731956871) (lf 9731956871)) (node (lf 16845856947) (lf 1004392886252634124) (lf 16845856947) (lf 16845856947)) (node (lf 6510321693) (lf 1062939679261130788) (lf 6510321693) (lf 6510321693)) (lf 14093884496544365527102)) (node (node (lf 10671579283) (lf 138549069316126) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 765686707202113544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 6778560549) (lf 3309861)) (node (node (lf 1384489) (lf 131955220676686) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 882793497424855054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057873069) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 15033172003) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308936883) (lf 1144006672785080360) (lf 16308936883) (lf 16308936883)) (node (lf 778263) (lf 1044932980823097394) (lf 778263) (lf 778263)) (lf 16443547861)) (node (node (lf 1225023080250851336) (lf 112159850332176) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35738356244511) (lf 1004396186398179364) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 1044928579018096682) (lf 1843423) (lf 1843423)) (lf 1157564759124345056)) (node (node (lf 10551960982613777399822) (lf 109962706092076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 1153035862943596552) (lf 128107132035269) (lf 128107132035269)) (lf 15638257831) (lf 3195187)) (node (node (lf 15637749897) (lf 927828389891653660) (lf 15637749897) (lf 15637749897)) (node (lf 62127843434569) (lf 765699907515662356) (lf 62127843434569) (lf 62127843434569)) (lf 9298240007367613317292) (lf 3342701))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 10994736881380184383522) (lf 1080956277062172700) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750395977) (lf 936836693356052500) (lf 53331750395977) (lf 53331750395977)) (lf 69826438324303)) (node (node (lf 7379454313395251101828) (lf 16912769148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482805) (lf 7822257251347178405932) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 107762877497400) (lf 1777815) (lf 1777815)) (lf 9298262528114529304756)) (node (node (lf 14026940559) (lf 138548129792016) (lf 14026940559) (lf 14026940559)) (node (lf 12819325087) (lf 950373881590972452) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1098976173398360114) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 131952938975276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769540) (lf 1152999579327774732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129454227497) (lf 3211577))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 1351139264859242508) (lf 954875276826345500) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 132505178595529) (lf 855765297222058004) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992464)) (node (node (lf 15944059559947) (lf 878304192522305566) (lf 15944059559947) (lf 15944059559947)) (node (lf 12148056213) (lf 927851479636181056) (lf 12148056213) (lf 12148056213)) (node (lf 1777865) (lf 1071971071261786192) (lf 1777865) (lf 1777865)) (lf 17114833147)) (node (node (lf 12013756563) (lf 8855355968876922372112) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 1099008066416705644) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1153035866567475262) (lf 876647) (lf 876647)) (lf 3162383)) (node (node (lf 1400995) (lf 113262180548666) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 6567779557548658819084) (lf 59928820162629) (lf 59928820162629)) (lf 15638012073) (lf 3260741))) (node (node (node (lf 13221568645) (lf 878304191582781456) (lf 13221568645) (lf 13221568645)) (node (lf 1564839) (lf 9371783745845017919518) (lf 1564839) (lf 1564839)) (node (lf 8855446076609906966672) (lf 855774099891798052) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17248952553)) (node (node (lf 7527046280383705464964) (lf 1080971125435793466) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576115755) (lf 8855446078252865290324) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 801730897383931940) (lf 1728715) (lf 1728715)) (lf 16980599021)) (node (node (lf 2080563207) (lf 92369580261406) (lf 2080563207) (lf 2080563207)) (node (lf 7822338331541218279556) (lf 936836692550746120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8929278100447367282850) (lf 3490077)) (node (node (lf 8412526040113556504708) (lf 116561655005256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306960629901) (lf 1071933684510556172) (lf 130306960629901) (lf 130306960629901)) (lf 9224444023324234301610) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974417) (lf 9371720700947792756776) (lf 1974417) (lf 1974417)) (node (lf 134705007206549) (lf 93469226237994) (lf 134705007206549) (lf 134705007206549)) (lf 13724904574675183108148)) (node (node (lf 10671480967) (lf 1135030264486920288) (lf 10671480967) (lf 10671480967)) (node (lf 12550840493) (lf 116009483894820) (lf 12550840493) (lf 12550840493)) (node (lf 8389369885) (lf 9003074047650059616292) (lf 8389369885) (lf 8389369885)) (lf 1153061709118423230)) (node (node (lf 837756402512576650) (lf 11274813480) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259970569) (lf 1062924286098341896) (lf 57729259970569) (lf 57729259970569)) (lf 16443613413) (lf 3260711)) (node (node (lf 57728185999399) (lf 138552693194836) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 1153011674090078222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104396091597) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 1008908577555300380) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 140748226986004) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735783)) (node (node (lf 1138699) (lf 17046683715) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 8855355988668131672116) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826967) (lf 134151156957240) (lf 1826967) (lf 1826967)) (lf 16443580633)) (node (node (lf 14026940557) (lf 79169132396560) (lf 14026940557) (lf 14026940557)) (node (lf 140200551866527) (lf 1098994318561935396) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 9003074055346641010738) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163)) (node (node (lf 10805821584) (lf 12080119860) (lf 10805821584) (lf 10805821584)) (node (lf 8560262142083443769480) (lf 1153002877862707212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 108807456308923179341512744) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1008919572671741980) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595473) (lf 140747420925972) (lf 132505178595473) (lf 132505178595473)) (lf 1657386792527921232)) (node (node (lf 42333143965709) (lf 1080971123556745246) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098977826827436180) (lf 1135019264605519936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007691) (lf 1071986464424575084) (lf 1007691) (lf 1007691)) (lf 17114816755)) (node (node (lf 46731190509573) (lf 11543085084) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042054213) (lf 1152998479547695112) (lf 55531042054213) (lf 55531042054213)) (node (lf 942147) (lf 8781713142954398154832) (lf 942147) (lf 942147)) (lf 3375377)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344237589254090412032012) (lf 747674507715854348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315742795) (lf 3424585))) (node (node (node (lf 11074183301) (lf 1135014318145765392) (lf 11074183301) (lf 11074183301)) (node (lf 1958079) (lf 8855337962174994251806) (lf 1958079) (lf 1958079)) (node (lf 1745107) (lf 1062939682751217700) (lf 1745107) (lf 1745107)) (lf 1990771)) (node (node (lf 1171471) (lf 112163272884288) (lf 1171471) (lf 1171471)) (node (lf 94905178124557991190806554) (lf 9372026969911710318676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 8707664933691781955620) (lf 1663131) (lf 1663131)) (lf 16980549869)) (node (node (lf 1302679) (lf 10603724830) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 140748226887688) (lf 1630279) (lf 1630279)) (lf 7047258181) (lf 3473695)) (node (node (lf 10847144904496058220550) (lf 139651399532616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132620) (lf 1153049057351761932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727060930605) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 548928) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 900812289283194920) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1062942981286101034) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662549)) (node (node (lf 1187857) (lf 86871082516496) (lf 1187857) (lf 1187857)) (node (lf 12483723436) (lf 122607493185586) (lf 12483723436) (lf 12483723436)) (node (lf 14832804045) (lf 1062940778772758566) (lf 14832804045) (lf 14832804045)) (lf 141304359002353)) (node (node (lf 1279072873654468628) (lf 123156577386536) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527527676485877768) (lf 7674728314962298044424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547813) (lf 3195179)) (node (node (lf 57728185999369) (lf 139653010145376) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1062927584633225230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 130307497500845) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 116553870213148) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 7674584206371291693076) (lf 62127843385361) (lf 62127843385361)) (lf 17114718443)) (node (node (lf 2885804043) (lf 116559171977244) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 9371900851529957670964) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 1098982773421408318) (lf 6510288981) (lf 6510288981)) (lf 17181868248)) (node (node (lf 14027071633) (lf 1080943082922541072) (lf 14027071633) (lf 14027071633)) (node (lf 17114325151) (lf 116010422566962) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005191888) (lf 1062957271447273528) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178761)) (node (node (lf 123156108132496) (lf 116560312827956) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291179273090748661770) (lf 801728703997820940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175145191) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 1144037459110920220) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353741) (lf 1153035863748902932) (lf 132506252353741) (lf 132506252353741)) (lf 17248952559)) (node (node (lf 81000834017446539126980612) (lf 810740296400142376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12752142486) (lf 1135020364117164096) (lf 12752142486) (lf 12752142486)) (node (lf 1827037) (lf 140753461575790) (lf 1827037) (lf 1827037)) (lf 16846250171)) (node (node (lf 117110136283269) (lf 13422362652) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747322053) (lf 7674512142180183867400) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 13825065024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130305886871749) (lf 9002776796880513089548) (lf 130305886871749) (lf 130305886871749)) (lf 16040960235) (lf 3391821))) (node (node (node (lf 1105927) (lf 10603487262) (lf 1105927) (lf 1105927)) (node (lf 16040386703) (lf 8855392005370522796062) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 765703206855852070) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 9961593089371192508422) (lf 1135017070347386952) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16845889723) (lf 116009215262728) (lf 16845889723) (lf 16845889723)) (node (lf 6510321749) (lf 855774093315080228) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 1946378259) (lf 116558836432926) (lf 1946378259) (lf 1946378259)) (node (lf 15503794375) (lf 1153011673687425032) (lf 15503794375) (lf 15503794375)) (lf 7315693605) (lf 3195173)) (node (node (lf 11342766215) (lf 139651667968076) (lf 11342766215) (lf 11342766215)) (node (lf 61028331806735) (lf 738678309348737038) (lf 61028331806735) (lf 61028331806735)) (lf 110016382146554406048989228) (lf 3490139))) (node (node (node (lf 9740205152082650513412) (lf 13826023502) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92487031319405306755432466) (lf 1008898681950699560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729159) (lf 97867272749106) (lf 729159) (lf 729159)) (lf 16980549861)) (node (node (lf 44531361882121) (lf 102264245534736) (lf 44531361882121) (lf 44531361882121)) (node (lf 138550948823212) (lf 129756533358700) (lf 138550948823212) (lf 138550948823212)) (node (lf 778319) (lf 8707664936990316838954) (lf 778319) (lf 778319)) (lf 17249050849)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 8707800026287440527368) (lf 128107132035271) (lf 128107132035271)) (lf 7449927719) (lf 3326251)) (node (node (lf 11342749833) (lf 756691601501437980) (lf 11342749833) (lf 11342749833)) (node (lf 62127843434573) (lf 1153051256509267982) (lf 62127843434573) (lf 62127843434573)) (lf 8855504637150434525356) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 927851479636181020) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 1153014973027663892) (lf 123709085573325) (lf 123709085573325)) (lf 1974385)) (node (node (lf 13624254603) (lf 138551552344092) (lf 13624254603) (lf 13624254603)) (node (lf 12148170901) (lf 8855392020763685584954) (lf 12148170901) (lf 12148170901)) (node (lf 14564368585) (lf 1062957274937262148) (lf 14564368585) (lf 14564368585)) (lf 8523849851)) (node (node (lf 10134659219) (lf 837748699823554576) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 134154579509304) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1071986461069115448) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 352291) (lf 139650057355316) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 1044923083876270092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15638241481) (lf 3547567))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 1400999) (lf 7822194193255813709854) (lf 1400999) (lf 1400999)) (node (lf 123709085524113) (lf 747687708834709540) (lf 123709085524113) (lf 123709085524113)) (lf 16175177961)) (node (node (lf 112711552868493) (lf 1144021519279570988) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737953542185) (lf 1135039055815114816) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 1153012775078117412) (lf 1810587) (lf 1810587)) (lf 1711436586065690716)) (node (node (lf 954862087049461892) (lf 15033171996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111478853765) (lf 765699906710355976) (lf 117111478853765) (lf 117111478853765)) (lf 1892547) (lf 3375389)) (node (node (lf 6641602578041397330052) (lf 16912449600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 9002812825677532119052) (lf 121510062301325) (lf 121510062301325)) (lf 16846282987) (lf 3408207))) (node (node (node (lf 9597689991) (lf 13087604776) (lf 9597689991) (lf 9597689991)) (node (lf 1417361) (lf 9371954882630858309662) (lf 1417361) (lf 1417361)) (node (lf 102762974726248130400632852) (lf 1044926383753330726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415253)) (node (node (lf 10671497359) (lf 1135019269370642508) (lf 10671497359) (lf 10671497359)) (node (lf 12550758555) (lf 1004396184787566604) (lf 12550758555) (lf 12550758555)) (node (lf 6241820749) (lf 1098968476816965668) (lf 6241820749) (lf 6241820749)) (lf 14093884494345342271550)) (node (node (lf 10671579275) (lf 139648580960286) (lf 10671579275) (lf 10671579275)) (node (lf 1646665) (lf 7674611221371986198536) (lf 1646665) (lf 1646665)) (lf 15906709733) (lf 3326245)) (node (node (lf 31338833174565) (lf 138552290541646) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 936836692953399310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127639757) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 15033720928) (lf 110510650499205) (lf 110510650499205)) (node (lf 133603213615283) (lf 9371864816135868874792) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 1062947379332612146) (lf 974919) (lf 974919)) (lf 16443547829)) (node (node (lf 1225023080250834952) (lf 113259361976336) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 69823350956091) (lf 950357388916310052) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827023) (lf 1062942977796014122) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 10551960982613777367054) (lf 112161729380396) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455598217) (lf 1153051256106614792) (lf 114912455598217) (lf 114912455598217)) (lf 16040911047) (lf 3227955)) (node (node (lf 1044928033423917192) (lf 1080950779503951900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523123217) (lf 801728704534691860) (lf 44535523123217) (lf 44535523123217)) (lf 1957999) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p23696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f45aa819b15b22b6c0db81af0a92155c2ad855d03ba2ddc5bd8b6f0cae0c942a385dd0b520acc1ba45238eaa06f45aa803703360b1c6de81b70a4609ca6dec1bd16aa36ee1448b649b731d540de8b55006e154469a881783da2d92389c713102d36de0b28163005136d604985b1041136ce0cf87610eda073c00482089b631dc41f28d5e9b5f16d45bc46ff8dfe00326d6c19d04e536ae381800c8da706740e681cb0aee01745bc825516651b1e36986c7013535ee408881f0fe10d361e2834c902b0c842ac845906690f060d1804f1af50ede1e083b709a51dee40e877a8e1f1c3c40a4da98efe20643b84da7864a0d326d2c5790b51368e3d388139002204a380c11d0ca206843d087010ef609d26d0c09304121dc4384877f04e908f60d1804b047a06fa6cfc5b1033e024c1d58d9e8e0b1c145bb4d9f8bae1fdc6cec7010eda08223fec7130ff9366e40e87609b33068c02985710389365e2a9832100720eac19a86630bb10f4e1e98b749b2b1fdc2eb4d938ec21c042bfc7ef0b190f96384876480cb0c9c03283e50afe0d726b4c2d916bd359e2d882069acb16e42dd84d28e0b1b2c5be43d38d1a2df20dec1a3046a2d941e98b370e0a0a1c1458d67053206f45b08b5f16f607740f881f9033e15bc5ac8b75038e15d4009804b0ff62cb416281cd1b1e1d8c407c81f0edd1c163828d650e0a364c0f881bd1ad2203a6c9c19f150935a60f881bd150a0b1c6b441bd846a35c45b781a3038206f40df4d69853a2d82407c3d3046a1c140f88d7116de35a414e8b3716f611642ac8b610ca236443bd8701101e199a6b4c70503e2358e11a8a8f834615bc15481c0950b08fc5af470587a62cdc11a81a316b206746b18b7b0ade2a145b582a90382071c0ee81f90022004c025805316ea2cb42ba8a8f039a1d8c382876f0efa363c5af8d911ad22d826c8c11d04e1363e049820d0b5616d42d88b7916ee18c46c6c6cf0be92a3e5b78b2d058a1fec5b082c716be085c2de85c304ca2ddc1e68b79075618845474d7d96fa16f432085f48e171c2c3c04a859ac62dec6c68b770ade08d40d182a9038e012c0298b2d16de0f341d58a85043e35f26c6cd6316f615bc5ac819d07a62cdc11a81a305521b3c0e082f103ba07e416282d116ea2d842ba811d04e21df438287630399362e3bd881d0f0936266bf87209b070c9402985710691360619280530ae20d2a6bec24116bd358e5ac819d07a62cdc6c081dd03f22dd42a685751afa115c22c8b6f064a014c2b8834b06be16446b187ee9afb2d6411a8d7d16c2068c6c18b6f00a615c414e81c69b0736040fc8b750aea08d42a681dd1afa2d846c1861f0b1a1fc438288110cd61ae414e82f89b070f4c59b803d1b0207e45ba8575046a07740ce8d631b05361e25084709b070c842a687a10fde203c19a858d0cd60e842e686b91b1136061e98b37046a2d946b88b6f0642156401e84591b022dd42ba81e71b0619ac35c8d870ec21c043d087ef066a16341d0861f0b9a36262fc8b769b0f2d940f38d858aea06740e6473d82661c3e387873c9b07079c2ba819d1ac6203a6c0c2351afa2d840d18565053a07026bfc81d0ed935f60ce83d3166e08d408e865104ea1dec380880f1afa35c45b7855908b2199a6bec19d0ca20f4c59b811d04ea1df4382876303ba07e45ba857503990f4e11a81a3009e0f4c5bb856b1af70a9c0e34d798ec635de40f877c87a70a9c1e94d65848e2daa1e9c3d3165a013c11a81a3038e06fc2b88d649aeb04345a34d658b92098c06180cd0042027c09f84ef07910f4e027823503460f4c5af82a7038e06fc29b85650ade07c46b282b9090e1a621e9c21f054e02942e4804f046a2d940d181c7037e14dc2b285710ade07c45b78b7b07560f34542828d16c2048c14282d10d32121c15d43cd87a612ec1e647a590321e923fdc657050906f60278b3700962cb401583210a9215942b5856f037a2dd45bb8b7b0756116419a87a10f4a1c0438487610eda1fec6ba8b5f033e16c4049821f0416176416286b905ed35d61228243047e2de45998b590ae601746b9c19d03a535c60d180530ae2070a6b7c8190eb135b62ab803b036d35ae2e280a1042d35a632b82d90509359e6b38b3716ca0a2c14c8b6116f60b642b78657050a004c0e34d67809e071c29b856f16ca2dec1468b611acb0b6409182849ac71c043b081cc8fdb1c243f685309ac31db440e87f68bfb13a424e85188bf317e429a85fc9abf067c02e81ce9abb20c43a5439180b60e425b8c321007e0cd41988b7106c2116459b4b7196f60d845b84d5b89fa113c24e84929a8f13f420f839907d10e0627f8d4686eb0e041ba84929ab316fc30e46b78d6e1ad42a34d578bd6062c6aac15f00510e462ba81d087170e44242838a8b830c94234856d069916fe2e085bf09a5354e3ee8595904a1f2a2c9c5950a3e164a6a8c7cd10361d0a6a7c7411a9b20943ee47c3872a0eba38ac7150f8511f6241847d0db5352e27f8355073210741f44d4989fa10946a3c35507d935161aa84fd084a0fa26a1c4fd086213ac28b4d418db61d443f288369a7f05641644d3d8b8a134a2f6c5730b6a18222f5c14902ba062a2efc5df0bd6151a2f0c5e10bda151a69dc161030934e627a849709ae142a69bc4d9081e0eba04dc09b013e134a69ac19b0365) (q (ReplayFast.packedGroup 6 0x1a345ba41cd8fe200fc5bb8621037a2d5440b858c807f000c5b580cd16c206f45aa819b069a159c01f8b7504761b3c6be8b5f058e07345ac82491666025c106877110321d6440b81bd16aa066c0da81cf850e0be20e6c00316d603345b08567007e2dd41a6823b0d9e35f45af82c7037a2d540cd81e3039a1d843b1881d103e1d543b781b51b1e08341478b2d011e025c59b8b330092072608080c2807f18fc2b3834d00062dac0668b61037a2d540cd823b0d9e17d42de8b5f058e00fc596821b1b1e1dc440c87591b7606da01fc23b0c7e159c36785f50b6e16e42de853b0bf2000c0668ad915b60f141e3809b007e2d640fa868f0b520e240d9c491056d00fe0018b6b019a2d845af82c7037a2d540cd81c904b604040618049166e0a3c6c8878110021d9c3b9800983a6002410640078ee220643b281d28007193c1dd81bd16aa066c1208b5f000e2ddc2ab85b1043a00fc40c87710412000c00481b31b7a072a01fc19b0eb21d940d980010395001e1208b5f037a2d540cd8007058a09341278b3316f2025c2da85771b620832003c0cd16c206f45aa80071b7609045af81bd16aa00fc0e787551666207412c855c800f09045af80cd16c206f45aa819b043209341278b3316f216d42bb8d5f0ec21d8c40e881f0eaa1fac11982b316f6156c32881b5000e14c2159c6cf05e908ce0668b61037a2d54143829105e21b3c5bd41af84661b3c178403f837a2d540cd81af036200ac01f803b006e155c2ad8b6f166e2cb45bb8b7b078a1702103c4a70d2d0336066820705a21772103c1bd16aa1b4c59680370d8e03340cd82b3058a0b8c6b48b5f040e06ba159c2b31baa06f45aa86d3165a066c59b8b7d0f522ddc1108d6d0eaa20743b0876d14c91ea61598dd88da71b1c06682b3037a2d5436985dd04822d7c45b821d16ee0bbc1508ddd053e2dec3ae8b370fb200ec3d48b47021a03241d083c5102a2dba45bc0cd0da609045af85dd0d8e06f45aa8247049a2d640e78b328da70b4406646c7819a193e5b281bd16aa077c1ddc24716b1033632786c71ad22cb415981bd16aa2b6456d82d905ba0b6c5af821d16ee0eec6ba80c98192004406646c78c9e0acc13c89770c9e09e41598b6516fa06f45aa829716f61b2417c464f837a2d5432786d316ea15440ff81dd0bba22dc3aa881d0eda1b1c5318b77037a2d540cd823f04922d7c59985b11ba129960de8b550336374c6da8b5e94c70acc6ed46c78bba193c0ee81bd16aa1b4c5ba8551116e1d743ec87a903fe0acc5428b77047e2d7c10d8b2d16fa190436586c70bf20a8414f83a1078a2dc245bc1bd16aa066c6ee81b5005600ec59b8705824604e2369c1dd03ea2d642ee82b30da61d8440e87551bba0bba369c1bd16aa066c0e681cb0aee01746ce464f8c9e2d940de8b5503be2d640f68b750afa0acc6eb8b770c7e157c2d484a70da60a846ec86968da71b1c17b86cf0d2d1b1e36582f08c9f2dac15981bd16aa2b6456d864f16be1b4c10e821b16ee2cb45a3810d04da0bd42f386c701911b4e1598a6314ca0bfc5be8a670dda0bd2327cb650da606a41598d6b0bba06f45aa87610ec6207440f87550fd637743828123054a0a145bd864f0cb2156c45b81bd16aa066c56d823f048609145ac8b7907d615dc53486eb0a62181c5354705837a2d540cd8b37007606d417885570e0937760de8b5503360a8414f8b7b166e156c01d81b49bb72df46ecc6cb05e9375e0de8b550bba0acc5b2819b03be2d641248b33150a08fc5af85b1012e08243b888190eb235b459b8dd5853e0bba542c1bd16aa08745424dd38da62d922eecb65037a2d5414a8297166e2dec152c1a9054914862da8dd0856714845ac822916be091c159452184522d7c10c8b65037a2d540ef82b3049a2ccc04b805d039e0a1c14a8297166e2dec32b85dc839f01740cd8521039e147c29381b11b8a3742290c19b0ec21d8c40e881f0eaa1dbc0d885211ba10ace10c81bd16aa066c11d823916ee0acc59642a582460a943fd4dd1812e08226e7c4e908dd373625385a70d311b4e0de8b55047e2d640ef86d29b97149c0e94dc986420eac19a4dc789a6026c1dc80ca96e32dc45b74dc59afe1d526e1c7d90f5135a60de8b55043635a26decd9b0ea9081e3aa881d0eda06f45aa819b049e36bc10343bb87760f1c2694db98d9e0be26cecb7904a22cca159c5b1012636741594db38246367e0248138901f16c42ec470986b200a22f0c32108b20cca2eec123035206f45aa819b050a0b1416c81cb16be1d8c4078204869b159c0de8b55005600fc01d803716de2cdc596832508d20d322aecb790aee16d46d942b3812606f45aa819b056608242d8823b16ed0ace3b887090efe0acc5ac8755037a2d5401b823b16ee155c69a852383be2d92159c7a10eaa06f45aa803716d606946dc8b750afa148c5b082b3050e157469a85dd16de367c5bb8dbd16de077432b863f0abe0c842d4868f06be0e24199832708ae17843434d9f864206f45aa8755006e34d40ee87f70f4216c46cf83ab1b2e187c1988b7b06be37062b085a88bbb0a1c0de8b550bba2dec5b28295166e048c6dfc05108d204fa2eec1bd0bba2d526decb7b0bbb0a5c5b2455d850e06f45aa85490aae156c2ae8b7716f62dbc32b83250bc21a1c2348b65052a2cda159c57d034a) (ReplayFast.packedGroup 6 0x37cc0bb8e0305e313f427686f705e212940c781170a2d0cf62358b33067a17da707c4fd0a36145c706c443031d382e324869a9c13124c2bd85a89c0f0d343cb436f86a20dba701ce03130911be250846e9c0737cc4bd89611c060ba44bb4e039c0637744c5452389c2148a702c57b0925380e26e815509f60c043a58dfc9c0304c40b74dff8262148a386c00d0fb21c326fec2bf06310eee27d83ba9bf70c0418c43bb89060eec15b41af8a0206ba6fcc7dd104a1d040b84df7869a1cc26a2c0e31a8937a62728de88fa31f943e847378f3e1cda3dec8310f7937d602080c28df31be46da4df39bde25226f8c4b3095605ba6f7c307029e372c12482ba9bdb0a4c0b7446f889e11ba599c44f166537ae05783f901f5073e22781ce9013202c4044de9815e05d26f3c4870d2d379627985e70da9378e2cb86929bc3124c34985a306b9377e27986d49bbb1ab41848ddb8a021bb43734dd9860e053c69d4dd78cf61a5a237c67908dd34ee0b085031a7637563e5818a9ba71f8c3f2879b0639373e2ee87968ecf13e43b34135826e04d40144dcb8a06053c0b0818a9b7b0e6426946738ce6151a6ddc23f056935063a387e510551d9e6a0817a835f0c240d742e385c60c6a25bc4bf096e1d9a3c6c8250f1936e6226832d08b536d627e843d0946145a6d7c79f0f39367641a87c190161f026c7cd371b1b12c40b845078936104c2834d8781c2352a6bec57d0b5110de27584370a2d35e62ce85471aeb176c35586d48a5715940e0423382aa1a7c181816f046614aa6b5c49b082a1422237c4f108dd35a60718d4a916f22dc2954d6784de0ada3e5c0df03311d2e3ca879b10621f943a587e30f9605ea6a9c4a5089e373a3a9c79f0ea5353613c8b7d860a0ada5bcc7db10621e2c164826f0bf92dde27584390a312dd641288230d7d2dc63ca879b10621f943a587e302f612b428542e385c620ba5b7c6b10d5e151a5b5c049027200840654b6188a61abc32d4b5f889e361a5acc44f09de11ba59bc44f08dd2cce19b846a965b108c1cc83ca8abf157c2fa4adb8d322b662c1862c950b113c2354a6b8fca1f8a534c15902dd023628083170c261ba2045c08b001e0232533c501062e1b9a532c5c114c71d2c45bc831104f1e5418d48178dda1a5a3e6c5ff0c591f2e23d850a8f5b092c15d47a98b061a6a3c0c66f0cfa185e30b86190a8d19de338867f0a8d182e37885010cda19dc353860a8a471134291477d8d461af23b7c6bd0edb208c412860f8f2e0c6a305c6e50c16183c2a3476589f21d92295c4f90a551d9e0a781848ecb142c3ed88310a571d2c417852a8a5b139c29647618fc61f943cd4759894e168c34d4751906220ba381c307029e1b4e13c82b68b0304c42c046c7860e140c0a78d3a8a5b0c04296468f83b60af22a2c30109f6136c1598545104611e441287dd0a15193e27e82f08bfb0c4415b45dd904a208a2e0c4fb05fa056c0bd445f904e16dc22f45bd8fa21f9441586bc8b731f2c41287ac8b6f206c3e645ab85420ada2c0c4e10abb113424b845f1aa634e22a2c4f90d3e0acc36d8823104a20ca296c4f90d3e0acc41188250e9a20cc295c17b09061b6a178c4a505e1149e35c82f48a47117c1e9c7cd10361d0c0b743c79a9a208a1e2c7e50ea10eee17d817a869b20943a042f189da1bdc28d42e390621e52159c69f0d79096e3a5823390621cfa115c4fd0bf9081634081d389421a5a0e7c4ef066e11b20e6c581092506be35986e6807f15042a281270509002602480ca800f1dec3aa400380062dac0668b61037a2d540cd800716f60a442ad865100120b1c5af8243047e09145998b5916f201742bb81d30ec21d8c40e881f0eaa1df413a80050a4606d2004c0cd16c2001c5bd8651037a2d54148819b007e2d7c0048b59049207345998097041a1dc440c877f04e5002601f8b5f019a2d840038b7b0ca206f45aa8291033609cc3c088010ece1dcc0d78b3304a22de42da8577001106be04b805d1b96083201fc0cd16c2001c5bd8651037a2d54148819b048608fc1228b3316b22de402e857704e635e40e94007837a2d54003803f0aa20f4a003c00316d603345b081bd16aa066c2d58527039a2d640d78b79048a09440038b5f16662ddc163805d012e159c31881d30ec6207c3b78205043236320d7c0cd16c207345ac85270a5a16ac0de8b55033616d42d68b5f16ee069c121822b069a2ccc02e81d30ec6207c38181cf058a085c047800d023a2cdc15581ae839f06f45aa819b039a2d6429380cd16c216d45af8243166601740e98763103e1df42d68b77045614ac13982871b71073611f824b1b5e2d7a01fc03f00062dac0668b61037a2d540cd81cd16f20914125825116be2d6459982c700ba025c106877110321d9429181ca839b14a40018b6b019a2d840de8b55033615dc5ac823f04922d7c59982c7012e08343b888190efe36ec139403f807e2ddc00381cd16f1001e0018b6b019a2d840de8b5503360914125825116be2d64599823300ba001a0e6c03f16ee000c5b580cd16c206f45aa81cd103e1d5c3b7877d04662d7c5be81cf058a1b2411482f4839f03345b081bd16aa066c12d82190d92073c6c88b3705560be212dc0cd16c206f45aa825b050e1b2411482f884b7066c1388005036d08ce0cd82c7043a359a0e6cb7d039a))) (q (ReplayFast.packedGroup 6 0x3b0637986969d7f29ac2854ebd81a22f7a75dc05900193ae62f385e506913ade04c80c29d6b1acc3754eb386aa0f9a727c34d0bba393a758c5a70d353abe25783b09d5b20ac535850c9d570e543c94ea9809a0d1a753c3511c69395e26b8497080e0cb472b45a58b4a1a52752c34b0ad20f3a751c18b01cf039407380289d4310841cc8e589d3f169434d4d958a62365274ec69f0ca516be2d787928dcb1bb43724e9b8506196a5e5c0af17953a662d085469d2f15c46d34e958dea1d62749c7c10fc13a4624083da9d1f0fd471a4e8d8c0a0f7c1ee84811d1712c40bc4e898ea21ef434f86050db211fc1ef4e87809a0d22742c67915093a0e26683d09d030c543754e7f876239f63db87449cf7169c2d083489cf31f043a74e778d56134a73ac69f0db139ce2c1838c9ce312c41d74e6f8092030a736c39b0a8d38f61888e3c9cd709f432d4e69895e1b62733c4b30db5206624e88189ccb05840c545b9804204e21b8c37108b716e422d4e63803202123cec65d0f391f4e3e987f09cc30e6c2694e5f894a1bec28e4e5d89da3972408c1511021397625286f70a2d396e07183ea9cb318541f547cf8f6e1f3a72bc45d0b2a39563ee85089047137c196882308b91c5638a880c9ca705240144e518d3e1b6a727cdf10d7939362e6862a9c970c5c6ed4e498ada0d22723c39907cd391625883da9c87158c1a44e4189ce1df271fc2c505e938f60ea82ba9c7717343134e3980a615c40e34e3786a60daa372c6a70dc938d61ca83d89c6709e415a4e31950a2cdc09b83489c5f1a64195858306d537fe1d684af0d7d37465428dc980a20d226d5c4a10d31355e6ab80b69b23037c6e54d798de606ba6b6c60507b135ae2d3838a9aaf1c1c3914b7186aa0e1a418c0af0fce1cdc07f48258086011c236481f86822a1240ec12908e1206627485169023052c014480b8b2e35e219ec44f0679200e2708dfe8467139c119480189ea2dc23a5c4f50e951c0614687008fff140c6ab455d89ae15723fcc4f51ad51fd60ce8dd08fcb15546e4479f834236421c8c1e90721066e0cd8d6c82fb13ec0be41cb833a072a287c4f50a1d09d60d0827484e706841394277834209da138c1a104e108260cf82088417067c105420d833e0832198c32106610cce1908332866b0c8419a41b1833606c20dbc19b036d0f6e27b83da88b7113422d4461889a1182286c4f50a191b6e27c86da830313ec0c0417989f605e20bfc4fb02fd1b7627c86dc8db313e436c46e189f21b821f0c4f707c10f7e27b83de87b313dc1ec43dd89ee0f720dac19b03691e463cf8790896b1f9425a47478fca1d1a3d8c7e50f611c1e40c87068e37206438d47d3903e1f4a3f5c81f1b551fa640f88108f47207c3d14757903e1d5a3dcc81f0ff11ede40587b88ef3202c3bc473590161cd23d9c8250f651ed641287b68f2720c43da478b90621e2a388c7930e211f663c988028faf1e4c3fa47ab8f261eaa395c7d90e551c763ec871c8f1320043c4473b90021cea298c81d0a611bfe40e86fe8fab20743ff4727903a1c9a298c7e90a611f4e3f58530896b1f5c25a47b58fa612d23d9c7d509690e5e3d983968e231ed41cb400d8e220032383c707001938b62ba81d1833a0742283c4f50a0d05ee27d817a8a1313d42844b33893e13bc59946df89f21b7a5bbc4fd16ed205601e88148a43067c29047fb83521fea0e3c1a3038d07160d181c4868b0c941a2434b864a0d2a32dc4530cb507060d181c08387068c0e141bf834606fa28dc4fd0a35146627e85188a2f13f428b4473889e11ca236c44f08d911c62278470873f0ca41cf4347864a0d1a1a4c32506910fa627f83e88a3b13f428e435d864e0d7210bc1a7042d0fae27f83ea87cf13fc1f343ed89fe0fb21f7c4ff07dd1bae28086ea8dcb14043724b55837a2d52142c1a90509062628181888307140c0c141858a0606120c3c503030d1b9e28086e68dd314043744e178946385a6e5c3071b95376e3538dda9a87128c6a145eb8a0617aa715c0e31a8d38a625385a30d31389e0a783110317140c0c54d31881a17346984e2587320f3a711c4a70dea38862d186929c3f01040414e1d89fe0d54249437b86f6124a70dc307029e0ada22fc66308bd386637d87589c2f13f427584310a3116f634f84e70b7938562738a689037198c40d4e1390561eee3f287ba88bf1134273845e886f13f421b4dfd88b20daa6eac15502dd368637881ae930b1a7c27386bc88bf1af4098845e92c3197434b48238b720daa40dc4e71bfd142e27a850a8ca7209441186bc8a57068c295446b9c2225ec23589610ca612542528da11309194e4bd896108d6194c40d437986f2022a40dc9850dee375c177465392f2194c4c5479d82522cda329c4f50d4a0bfc329831b08f21e7436d879f10711aae35586a90a8d1ebe40d87ae9b4325e4329898a8bb717942ed482f8fce29a43a4c79f0e911be627686f88fc70c440a78503097e375425b45db8bb6151a3a0c83109f220bc36d465382b2137427a86a505fe142c3ed87dd0fc620c441287e50f1620bc3a0879b05920b2c36d86dd14d205c46fe81a1023a194c2da8da08eff20643bf4e118d4e0c4c6ed4e0389ba1a940ac83030ecb1d943b3c47b08f21d9a308c5010c221b926f9c503062e06122fbc0bd00511176226845c88d7) (q (ReplayFast.packedGroup 6 0x24127dbc61b1f4d37fe2718dfe9f6b35040b84fb3901220a2748c0d1072a3a440b84fb186020c1464c4e7f815e39fc78643db872a0f6a75ac3091d693c162718f048e470f9439145c58ba22e821cfc5c5073d3ebe1fc87c29f5b17fc75a43db87f20f6a384c3270e113eae2ee86ba9f5307547c54fa786261baa7d2c3130dd12a6e34f86a3153510a61288bde870310a41c047918f221df27d1c96d00de240274bc0531d2d3e8619689a89f3f01bc5b942cf809e07120d0c19f03420b3a7cec1230509390e1be8e429f37076415e4f9982460ada7cbc487056d3e5606883da962727a419689ce846f15bc11b8b12954b1a8c34f8aa49d8b13ec7624f9387ea3c8a72dc42f0c2a396a7c8c3c70ef93e3e2e980b107610cf624f833c9b9f373c18e4eaf8d7e12ac7574f8d8b9a1aea7c5c3051c6514d610b8535038d3e2619384510925225e2e8862a81bb092c12386ea80cf03740ec80668f673c9c0e0856f0da90d660d481a50571019e1ac806688b7113426f87b280f7225c44c802880f3116c1b5400180f2000403d4ec582b63b12458c8b1116600a278bc30b1e2d3e1e0a7831103113e162168519090a121c1f484cf03053bee26f8efa9e17138c7854f838086020a6d6c28d1b591c4619187108a5b05542964e998ada3a6270fc1f31c3d3cb62758f2c977b01145de4ec1894a3b026f9c14f1be51f9601c87e49ed312747b44f03855a3c0a7c0c27f16c13b660988ed88ecb1a7c18087649ee70b243c7878d078a20cc7b94f7f94c605f27bec50708261f84404862e9ef70fec1a883d89ef3206c259845e9eef058428186ad09e6134a616c49d09d22a1245ec329064e10b407183e8917722ec45f86051179306e6098c2d0512306a7bac1f703853dce0ad8f7186063dbe36d88d9890605ea0a0c43b02812356210814091a70fc4773814111a60fd420388d491a723641fd88d282830c9419481409dcf0c941938ee69bf3135c6fc86b09edb07e47b04f6b894211b2726c14f05752dc62088e4c884f109c5b84f6989d211b27b3c1d51ecb0c1415d4e9988d20d2a360c59b1d311abe25286f31d821ba435786e68d771aec25586c09ec7173c315439183aa0ae20cec19d0721387e0858e1e9ec31594589c04b03852bf66e98d3895c30bf44d84adf95fa2b7c10e8ae095fb086c1108b1295bb2b7457e821f16153d7e3288276800f001c0da41fb8aca07ec02281c29ebb0a7c15b4f5b8c8e1a62749c3950d3e3a4a6d4cda904e93d662d8820886df1ebc1b74eed8b6a3bb27abc5ad0bad17b61eb85ec9eab135c7674f538e960c6a7a4c05b1e9109ce16382729ea3016c0e84f4f8b6a08227a6c05d1e91075e0eb81349e9701740e84f498aee07422f1c5e30a8d3d1e34d86970b2e19da358c4970d613d166fc850c9e871f5c3b54f4180be03b26e2cdc5041134d601b8d349e7f01d43d5871e9e6703ac6e54d1b981e315414a8c90986f30dc67282951a3501860308f329d0b12842788e849cef13cc73b4f3d894e1a62765c3f91d953cee24d83fb0a113ce624d850e9e6f26cc59989b49d2710043028f370db211e423f85091d260f6279bc835106e1f0453583d908ee14222d0c5a10d3136b63288dac8213042408983ca9e6b20243f04da789e213cc6d34f3380860222798c7370fcd3cbe05780fe9e5b107c28b4f2b8ade0702794c04b037d39560ac88029a0f0d3472a4cf785123152612c21d18152ef60fb81be97672ecc612821d04362ef2612cccf043e2e9a5d9ccf7198208845d94c21804204fa609cc21184a334c14c8c12984b0a5c14a8c249843341c610829b198d3c9e2b581c08d07012409f417589d2127428d416b82d612b40ba45e589e2179434186d49e4b0f7425485089e4713642844f2189b210342844d8f8fba1ed41a684dd1b1d3c7e027805308d93c76404862a9e332a1478c8b369e372cdc54281231e33014409c4d5587da0fac24884cf0315073e24f81ce8b7716ec1cf418780920134236414d9e2a06240c3814d1aa93b5676a858e9e2f05840c34f1582ba05240c24f138cc61572788c3e3088d3c3e0988c0e9b1b36341d84e53829a394a6b6c409072a0d446b64f0b8b9a3c2a786c0af09ca05c2785c6a30d7d3c261cf84d29e0f12d44154d6f9ade1c8a782c5d30d7d3c0e0278f018ade071a77fc605134d0e16255850a86ef0e141bb84929dfb125c24c89c88e831d042844efb865a117277cc2110a8d3bde251851a9deb056427381709de710642864dd589ba3752778c08b165d3bbe0ac81709ddb35fc10447418e821f6a775c5970d29050627985e7079104f60a0801302793ba60758d4a9dcf129c2d183869db3138476c8d389dcb0a0c13c8686810b00440424ee3872a1e4c39f4ee18f56003276fc04b01850e5e3f683969dbb1ddc1044edb8d3e117a3e9c7d30b213b663ee834d1ba93b5e25d85169c3f018c70f4ed58fae0032769c06f01f93b463f3873701f91ac626b85088d5f1a6c35886af0af215842a34ecf82b60c0c35287649d9b012c0e34e8b81a23a2c1ee4ecb81a203e2504c0d102f115a62e68a08869315a41a448238262208a764c6050d3e1d4474486dd019e0bec0c44ec782aa05ea1aec35d09253b1635187929d231cfc6ae87bd1a8f3a440bc435b8136030a074c35b01d2351a761c56d06891e4616487911059) (ReplayFast.packedGroup 6 0x363223fc7bd0ea238d423f86d89513174c2e68a889f8313ac7e04f2389ce3fc23a5cfbd0e961f721e3c3c71e453dce352815b06063dca69fc6a31a7d3afe75f831a9fff19744c24e678fb635740ad82fd0b82050c6b346138c26399a7fcc6052099398673085469f4b107c7fc4e678de23e923c8c6a30f211d2e2ee8ffe870b1e541c2874b0ea211e473347678ece3dc43ed505189161154263818b07920f3c02680e6a09f0d347e7504d860240344134db184f20b926d1c0bb018200a23e5c14f030b06143e5818a8feb36c43fa45598ab2368a825cb6f0dd53e8e7d189c6a093158c1a55047874e0d8c1984da388b217846d1866aa08b11642f08da30ccd106e31183d70835410e08780c8841716c4105504197121c3c5cb503f803200440434083803200440414f578c463d5a81ec11d026540ee32882748eeb025c290872b81ae1cac3ba45518aa206d2251c1df036910fe21f84a30a2d35b607581991f0d2dd62e684e70d3e35b45ba87be9e4b1ef46ae81551e4939f62728d53185a04a41958e7d02d536762168d9c901f0874407470f823a116432881330e1e19a27fac1331fea0cd2743c023002e031a2b6c56d1d0d40e60908166a06f181480b4a2789ae136426e8a26958713942738ac2a06b0d343ee850ca067103c0588f851e6203ea818cd9b0ef63d4429482749a0f353c70a4c85990a319c1638c768ce71154227813e8bcb138c0578d071de90b3e27885e50ce61b52156c2ad059d40be02c802d01e201d2816c54b0aea0da4312858ea057153c0ce83310f461d8a24fc4031cf10cfe24f833e9acf1f6c3c58d67059122de34f830102aa22da80bc7bd0ea20f727cdc4e7069a177470a8f9b0ef93fee39f88211c2a39047cdc1291f351a1e69c83c71c8114d67b58686845b0a7411682d920560a140108534982b30541498cde86bb314c5fc8459189107360e6835c9f0b1364207850c87b3201440687bd14d6143428784a908ee0f62589cb1313ad30f661e8d23052a33a2734c121027110ce219833b07920f2c31d804107150f761ef83dd08fe39a26cec0e11f0a063425d84bf07d212440c147c58c2a3fea370c4031fd61f6c80b87c487c305fc0be8481090612c425983e11b3a1b82054c3210ec61da43d187eb0e3a0cc40548074a057004c00882d9045a085c2a08284a05300b42a583ab204f0d9c198502582aa3f32811c4431cbd374e6e98ef2a043126422f4d4b81922e8220ec15b05fa05f212ccd4b083a095c12c82ba96df167c2cc8b6e8ecf056c35287670a1d3b763888edca03f10cc2d185e70c993fae3de8d5d1fd52d863a78b610f8211dc1ef47c58a1a143c25487c49cf3136c2864e459c8a1f6c73c481f8cfa128440f4f85831a3e1277dc4991df537866f18de090171bd4405476589b61d92411c49910450dc624c8370a03b17fc370501b8736171a7c8c4db1f223ef280cc6791665403e26d8ff69ee3056c3a88d5d0d4a3dc27cac3010c0a403273cc0d10806403c28784ad095211dc0be8e791f291f1623d87c4a02f12b428647c581a21f141ee4e8b81a2100c807850d05f61f6c3758d5d0f7a17fc74547838f061f9a80ac59d0d31404e2018e44a0230afc18e500f8806143472287da86af0d5c1c346538ca61e5a806cd5d0ea21b7436f84b311b120062ff8ffa870b0c043ca879b10021d44535838508f93df62c48f7ca0170ca419283d095571a7c35f4aa78c363fea109cddb13cd028e10980a28ddf2a9c3778aaa954f104c55350038b9e400a5acc4a116b140262cf86989c8b1ef46ae80d102fe05f42408e44a00f10643b0850ea00b0e740515003880218aa800c4190a1d3ffe26d82b29ffb07647c54ffb81c6108c7fcc39907d53fde1e386be9feb1cec3d34489873212241f74ff38d463fc62e786be9b7b13fc6de4fef880603446a3c7bd1aba12cc2578d4686870d0c2364e8d81a23a327f4c3b509a53a2e7f48e8a9fdb1e8c3f84e8b88063a2a7f5c0d11fd53f6e1958fda9fd73a2c7f4c48107bd3ace2e7862e883b0e6420e8eb29e4b0e540688d4696c31d3c6ae87c10fb63c92377c4130ddd1f3640487cc81bb0c4c06e82ba954f1004553468f835a3382012c3050d1d005600a802502712ad678d8b608ddf0fec55a46118dde1a9c3084fe78062155c0da4e9980a23a6279cc4130a1d3a3e1a88f390fb61ef47474ebf9d7e1e6a508c2fd060228427d0cfa113493f960d481a505793f8e1288fa6992f1b2464b4f9b8cba354a0a8c1511f353f866ae85c080fb2ccc4d2406780fa05440334fdf8cba2d640948dd49fbb097c4bd47c58f8a1d4c0bc4fdb8b920f227ecc221043a2eda7ebc4e70ba63f3c7eacd410d7d28c618d8e0702e128965188a25065a28aa752cea507953f4e0b78e0706353f4621c822a9f9f139405981708e7b047439e478f896a1e3a7d5cfab0fb91e0e6d7831a8e7b1cf43c14f1f815a05c2412c5cf0d750cfe19f8825030e3c7c02a4fcd94c605ea7e5c5cd09ce02bc20881711d5f1d143a487b7105a3aba753c3f31d4d3f2630b8fa69f8f075418982ba9cfb0e5473e83ae9f8b1dec3cf44898912134a3b7c6a30edd3f0e0688f7e9f83107c28c4341868230b27dfc39b042a171a7dec4db0a153eee3098fa68e2b18b438a83de9f733ee4202841713893ee647d83fd11fd272e4e589dd07fe)))) (q (q (ReplayFast.packedGroup 6 0x31a40038b95053a0a9c3f24007821640fc0614001843a08845ca8001167e042c0208219000e015c01d8bfd0556032406180211cc62ccc09d4057800e0a1c0d58cab043a000459f8221172a155c2e4821903fe1d543ae875f1b36370c3eb8083212207b402b835f18e20d7c10e8001167e155c2e485d10c4a0cc4635837f2125015e02b81f318ae15d40858041018602647a58bda80af042c020808700ae018c7168c568107155c10e8221172a000459f81ab1956001c14381ff0eba370c08585c903fa010410c808b01060d7c1c180c71ea20bde1d0833083ff128c70f8c56836b1b14368835a800f06ac65585c90aae08741108b9500022cfc0da8007021601045768aeb0432032406181ff0786026c17c86c318e907fe10e8221172a08640008b3f0216032402080c3073a17241e484f305f1001e612810b00822bb457581ab0432001c57b80c901860e841de83bf0042026c7a888150e02319416e8658800f042c0208c25052a00ec5768aeb0432032406183bd077e026c32a86c505ee14d416282dd0ac2319484881ed000e1e7a0dac21d04422e540008b3f0216010410c9048806301740e84001843a08845ca85570b9206ac10c803103fe3d4465581eb1fce00045fe8049210a31ac82383631b863aa43ae80c9018606d4010839d052e04fc1e4846718e54216024810f209316e40614fe7835632ac0f585c903fe3d44018821d04422e542ab8219050e3f9c3aa875d1b36370c8238c6b021e41241988d9306be31b4324908517fa012475b8bdb00b209b40fa81cb18ad4216143881518e615841508c65023a40c462b8d7d83ea35f2824c2191e7f0e840644ea981de04040878bdb18d6016479f904698e3163c2ba857318ae092c63841ff843a41240ff456d823a3d7a0ffc21d04422e5402680310aae172410c8ea917fa15b484281b50eba1c740ff8070a10b0a1c8428af7052e319a842c46902793aa610e8221172a155c754828700013aa6026803104323aa40da504983d6319a754c75d0e3a07fc038856d81de01340648eb7077a2f6c07a8c6a83ff01645ed81c981320722000c1ab195607ac14a8fe70eba1c746e1803b043a08845ca85570b9208640ff8af70ada424c0268ea900ee000402c80ef1d6e2f6a754c21d04422e542e482190aae00ec14a81eb1fce1d6c3ae8dc315ee15b4849804d12c61c74409812906be3aa41de8c6b06d231b40fa904918ae354c02d8999082a01c2754c21d04422e542ab89931d52174c22b866a8adb411c40a8c6b08c70e8482141ff99560a540f589631fce1d7438e8dc3007608741108b950aae17240ff8c6d0ac207d462b805b00ee01c42318f51208e31ac324899b0b9e26743648c7488c70d7c2b6804d06960f0c1de84630a3231ac20a899883ff01a44b1803b0b0607fc842835f06ce0da48498c6b077a15b2842c07700b209245ed4f51a1263122655cc45043a319a630c2191e5615bc7808ecd03ba00ac02980452132422482981f1213a42146558c610aea016c03b87171b363d4284ec21f18d231b462b83672052016c84dc7ab0e3e01da84cc1dd04322e845cd8b2920a607c42aa8b9f17260d9c2ba909780b601dc38c871f212b1e8c3eb83310ba2163a57bcc73043a32c2575caeb043a2bda849cc9f043a31a2612cc2517f94246636821d1955199e22b86668fcb2ff46328c6708b21c043f250899696087c59f4f75808a3dd2493c9270166245a01fc2db007d152610c83c1054e15242b59088a11f3d0c2c8508d9b360672845d08b016202cc476508b91fa02b449c50898432414c016804f037e07740f88e35043e32ac64f908518c215d402d85910fe21fcc3d1871d066202c403a4e3598de31b46348c5720520d9c2ba8e34a10f190434a508599560d9c64f50838432032232cc659050935861548f00901f155c6b0880e839b07640e64fa5831a209a7a2c0e70ffd20e626e8f528ea70634363474f89ba05640568f4487bb1d4c41c874f0f82034430283dc8dbf3e942ff86de88fb20cc3a686a508fa17026b3c1591acd3ac62538eb0a1030bfc1888c98a0f741ec77d4e819be61344740482781be3e1a1ffc3011ee2209a1efc35107fe0f7a7c7c3951f1d41fe0aa8fcd0636120c3ca87970ea20d346f886daa0fb1aa473543b789e2113c23786791d0a1b5402883b7069141ee3e487bd1d4d384e70986be9e4b3f3c2598f049d9702bc792872f1d9541e63408b589f5f13940578fae826b04d459b507789e2134a83ac1550ec941ce6a08984a0e311ec2854ec79aba3b1a837c73f069a1d443ee86db08f2142a748c155015e0fe4748506d8ac61a4a835c4a71c3902f626784bf086a0cec05e83caa0d30cec03f8388855b15bc15650278352069415a4d938a9e409a0e8cd9303a1419e1878dda8a3b129428e5065862e03ac37584cd09a20fbc248818a9b170a346c550638cf61692830c65d03a5417e2238b33089141761448d0e9b8b16c469a80931b89114e2298284875b0eb4310836aa0b7138c7c750598f561c7c03950578d4a0b2282ace0506ea12841a5505383f214aa1b8c40b065a0dc27f0c1551036380423d8fe10e7d38062708e009fe310147f5427f84fe196a6c5c2c31b1640ea7f6c02f0a9a0d9c22c83331c6b3fb42c84d8d846a2ef269ac557044234d23ddc4e7015e2aac41587470f76) (q (ReplayFast.packedGroup 6 0x1de10c8f6c80c7047438780578ba63fd201ec0070076087c10c803d00ae2ca47b68b4880af08640fd8045173e322c6b08d8d021632b4153829d1812018c63e403d80022cec0008007189a086401d821f172207f4085826d000e0004626802b8c8e3152003c03b043e000410c802b06be0d9c1b08007007a2e4459d80570092398c061403d854e013c6c68b2900ae4122003c02b06ce0d7c01d821f0002001c5fc8b35171207dc085808a800f00ac1b0836706be0c8401d821f000200f40038b911676015c03b824718860a84629808b043e2e4459d8041043207740f980c70aea155402e8d5f03a21d8c2e887a31029091e10c811d167601040cf80c31d6e023c81f8bd703ba07cc02e85750e1a1da46af413f9b3607746c281f280ef000401d821f000e00ac1b3836119560d94195807704322b9c574821f17220d841b38057167601040da82f880ef2e4402b8c4b0b06314c1ae8299027e1a62003c02b06ca0d841b3803b043e172410c800718c201dc22c80770b0636345948b43168e08f402b8ecd053204fc2d0423788e613bc064413f8d2a1284252864b12022a4c54a80ff1e62400204ccb5f132d01de6c68b4c800f00ac1b3835f0076087c10c82a900ee2d340038ba480ef00ac1b3835f0076087c10c807716862e64003c1f7008a001a03bc29d00560d841b3835f0076087c03b8b29173a07dc08a808a80ef015c0318b4103ee022a031c459007a155410c87011e7e0cd202bc10b021e2d1a015c099007616c40cf821900560d2c11e8237050e0a9c14e80570546018c70f813f0aea017403b8c0d191e00f40f384671ae501de2aa832100ee2ffc60086510aea079c3e94057805602641a5823d053a0a9c1438237048e2d0c02b8b4c848f00ac04c834b047a0a9c1438237048e021c09f4247813200ac1a58237047a0a1c153829d048e303402b8c00848f0264015834b046e08f414382a70492018c02c803b012e092c1238033053a1554190819f0a5232046478cb5023a07bc31085731da914a60158099069608f414e82a7050e155402b8083190a31dc7e287a0869700ec04c802b0aaa087c2e48219069631840df8d8d174a013c5948b8901061e846e18d9b0fe606745c9824b174618842b9858a86970a1c15382a9171201dc5d2405780ee2cd45ff865100ad04fe5fd807718c5018e5f1807717a900ae01d821f000208645c8802b187e04fc1a5824b18a2018c1d390431895018e2aa806306610d2e0198b3b0216032209fc0010076087c5c8802b187e15541d0824b18a2018c19880331c3e2cea031c5730c42370c031402b800200ac59d808783d2021a015c02b0aea000401d821f1722155410c810b05462f5c06483a100ba0cc43d08d9b1ae5031e75b8bd6805715d4000803b043e2e442aa8219005600cc59d810b1d6e2f5c65581e7018d02662aa803b043e000410c81dd013200ac01981f30aea04fc5c88b3b02163adc0638bd685ef0aac629413f83e615d40ee8555043e07dc09f80c7a11e357a04cc0990aea14a401d821f000208640f980c703e2316c5c9804b1ac2318c02b828705320a345fd870518b1031e00080990aea15cc2a440998aae0d2c0ee85550076087c10c855903e22e4c5ec85910096026408087f1018e1e8c17b45598002155c1a58bd7049230fa2abc1dd08ce155401d821f000208646af85570fe21fcc3d1871d06620e840f9805900ea03bc2ac81f101922e422acc0c91725155e0ee85550b21152661f84a3849631420f9c1f3167a07c459d41f383e607dc61f44678aaa1d8c84a876a86970774043803b043e000410c813f03ee2e445eb82a38082042c75b413f84322cec5948b3100960722043c57506ce00cc2aa909680ef00f42aa80830ab241146e185cf0a52018e3f9858a80af155401981ef00ae0cc42e985d10cca35ec2c940578f4e370c40987f30cca173c2c9403b98ce018c634855500760d7c0008c410b92086402b808718e601dc0df81c1009e01142b28bfd167e31b414c81ef12c5021e03b8c6080af07740318c690aaa00ec1af80011882172410c807718c2414c6c681f118e631b459f8c570aea38d42c88fed172a1fc45fe804b00ad020e01e85e080ef020c153803d17f9018e0008c41043215c40318f75167d018e0008c41043235c403181f118ad018e0008c4100a608642b881c7050e35c40ee803b06be016c0318bfd005e01dc38b8087053a3192043c11d2061018e0008c41043215c41e0403b8002310410c803b167e018c0ee81f118ae021c63485710782014c10c8571038e04fc1a58b591b0507fe08e8d8a827f0a1c02985710696115c74c82a317fa3194017811d207a40c439c40878002310403181f918da07c462b85750076152c0ee85c9167e0d9c019832b0432020c6308c73027e013c2a48591172a1fc402bc7a300ad020e15382a901062ff2031c001188208646b88c69010e31b42b290531ec2070c5ca804f05520eac5fe8c7300c62052043c0011882086404381ab809e0a9c0df408780762cfc0008c41043235c4634836700662ff40438b952052018c7958c73027f2ff463382991321018e154806318e5021e6b88c690aaa012c11b81bf010731cc2f08063853a31943808c6680af00cc1b383331b26115c1d0813f0042002201dc001188208640228bbd1eea07dc2b7857118e6) (ReplayFast.packedGroup 6 0x38f2080c3150dd101e624c832d07e60d4403c40d782aa375412d817a81ab353c78640c39a7a0b9204fcc5f03da30fa047c5970d3501de10a82e480e319e40e940638066364a026c1790fb611ec284403b886a0f3a017c065031500ae7218692800f01bc26f8370800b05d470688188003086400282f9000a000401d821f00ee2e440038c49195608640268ae915ce16c40e4802b05de2f5c077810b021e0b143568b3b1896016409f8c5100c600bc02b86cd18a9015e0268dc6805f2f5c1628059027e314404b8163041a1dc41f2871b039630fc08d8075005e04e45fc4005800200ec10f80771722001c6248cab0432027c625808f0216040459d8bd7000a31342a583690c4a015c61f81b50fde1f542f684a2800b16c404f8c4b01de042c59d810117ae025c0268005058a0bd40998ae915ce158c6d38071019607ec04d4071809a158c6d3810b167604045eb8059058a025c0778ae915ce0e841dc80b901861c7c39680d701aa0f541eb817718a218d42bc807081871ae4162809700b22ba457385b10186314431a857902ce1c6439480d701aa0f540bb8071838e40e45fc802f00e1071e26986a71ab1059e2d886b90186314438982c5012e01645748ae7033e071c62a86c30d92134c0b3802f17f20a7c62182c7049e311a0b3cc53050e059c5fc829f0242310c328866908ae04ea0b3c05902520abc03881270e2e059c393817701a9071e292855318a60a841558c4317f2047401787ea81871f643fe862307ae030a099c6b900b201341928ae915ce07bc0f28063189a30fc62885630afa069431183d71b4e1aac06b809b0e521cb406587b90fb20e84061c6090a3e1752002c09700b216c40618c53026604fc6288063000a1c5c6bf820c80c70794031400580e20a1c002802f17f20a7c7af8c42836b18941b481ef0b2504fe04b83d70e560832099c0970b621c2c3b9820c82370d7c1b48c4d0ac618d46be40c3812e0164143819f05420aac6218bf9023a00bc06180c78ee20832061c77f0e0e14bc13b408f800200ec10f80771722001c624804d15d22b9c2d882190192030c1e1808f0136091c14382c505ba0b5c6218c47041a1dc43bf82730f3e194417b8bf8806315d40f3803080ef001c01d821f0432031c5cd8c870096358465080771936043c08d8c0502660a7463c811d1946192c13681dd1b1504ce643821900963584650810f0236301414c8f6d15ea2bcc34a864b133617442e78993133a0efc361835a8237012c153904880ef086410f8b9b1eda32740258d611942154c3128077054e072411e8d8d17ba07c45a28c5d06d2015a03bc219043e2e6c7b68c9d0c4a012c6b08ca1190e154c602829900ee08f414e8c790ca2047408d8b451c3e31742ba81e70265046e0f7811a80ef086410f8b9b1eda32740ee81f703e22d1403b8c5c818f00ec00080c68267163413a8d770fe1046e32883690b261fbc3f8877b0fd215b433282c50a4d031e02982190ae2071c14e8d7103ba35841e0821f018e046c04f8b99174a2e240ff8b968237322463d8ca903fe301a063c2191ae207e42b88053038e0a740ee8d610782031c6048cad18fa07fc64540c7843235c40f8857100a6071c14e81dd1ac20f040638bfb18c631640ff8c5a818f18942a581dd0aea01dc09f857e80ef01dc816409f821e0ef40644077a11a1fba031c24b187d015e2ba81e90b1e3d0c6af403d8c4615dc1eb80d70c121f64396402b809a032417782f901860f0c356809a800f00f4003803b043e000410c8057172232ac6268063005630fc0fa824917ae01dc6258649021e09b203bc059006615541b1904701ea4162015c02b043e2e44019855506560c8402d81e500ee312c1b1909b208d01de5fc8ae915ce086408780771886027c629835d046e0a644cb409f8ac2032432b83b5077e14d436281b509a6004c16d87fa80ef079408e828b013d00ae5fc821f172200cc2aa832104320a1c01582a10ac2310c08e80770f42411c6258649021e03241d0833106be35f461f81e5013f067c02d81cb0ec635dc3f5820304e101de04c8bd7049230fc0f290308057087c5c8832b04320d74063832b06ba314c1438bf9043e2e44019855504321e9c3d5873b0e3e04cc005802b023608da015c07713ce173c01589e480ef1e9c40982870d7219aa031c0070002015c6268cab0076087c5c8803d0432018c14f82ab18a60a1c10c821f172201240e48bd700b201dc5748ae7188619440e880c90186027c0f98649077e026c13681dd03ea30fc0e587631aee36b4162824785ea07ee3618c5483e70cac2e483c909de04ea0e8c049006615540878c4b208e1e9c40986670275018e2aa8062823703bc087807306c6312a063c0330aaa411c19a8463189502660cf809700b21bfa03bc0330aaa0c840cf80210236030c080810f17ae312c04b80591dc2411a031c04900660c840cf813d16d604e422b83a10042046c19a80c30f5604045eb80971d75015e01e8033000e155401d821f0432015c5cf8c8b009635846568063054e08f40ee81f118be1c1463e828d027a2dac09c84570742046c19a90310f41018e10c804b1ac232b464580330656302414c845900c631f414e809880c711642aa806280af00f401985550076087c10c8565078201dc5c49053050e0aa414e8ba5172e1164820811d00ad))) (q (ReplayFast.packedGroup 6 0xe3403480f901a21ae429788ab0806224c41886b081f31ae42018191115614bc26c84971126142405787e70e6e03e20c8c3251d0a1ae4201819108c607fc46d41919da21ac2062c4031dce0314068819117bd031635c8325002e008c455852f11520cb40628bcb11250e1e43b813b0806141418f8325064e111c21d86b908a2034445588a7115e14bc6ee83ad0d6222d445487e10c0a129c1c3880915b1114621d8505088e007c01180ed10ee04ec20185430a7e155c5fa86ed0c3a2fcc30288b508a223822abc505115e2374228c1950aed10ee2828447003e008c07688770276100c18f85430a7217cc2ab843b0d6611445f8858b115e237426c8e8a8b17100c2bf8e450dc20bec7d6457f9156173445944518806034445588af11663ad42ff83d916e110ee29c85430be61414223801f004603b443b84030876114437e8d3117ea034445745578a72150c2f988c31192229c46380d10b9a2fc2292c1991e2d114647586fd0aae23a2197c32f028110ee46e86fd0aae238209dc84b0876213443b831f108e212422888430276213c42090751b42214209dc3f5064a3a1448086b10fba0d3442081551f9e04ea228c31f065e211a21dc87710960fd428285430a72187c223843b109e17cc2e681991949110626c8e92887721dc425831f108e0c9474289011bba21441fa86b10c0a1f84404889702770bac422407b827601ec41f41918a0a065209dc141065211441f0885510f6125c09d8f7711123de43818860827721dc20183e110f61ac43ed8d5d002e009c09d8855028201ec2828023003e03b442e819101a2404c0aa8bd505f6282409881430da62182197c505061b0664363407b80f6050618f886880f736442828193061a1414292832f10ee01ec1f8843b0a1a1f6c44888851f2a21c203dc30d0a4a21dc2a1853f00f618744428401194e1814448407b802e009c1f0813b0a0a0cbc1928023003e05042bf8441114201ec44f850d180e326c3ee84591d3915fe448888920ea21c2292cd9110b90c366c8885d035e1bc43768505065e1acc43b830d1d6a0f84444857f113214946a7858a8aff222469c87dd069a1414197858b10a90f861928017004e12842778a8507c215fa2c5c155064a150c29c8dd502e204a4052857f0b1609e41738e330bea094c80584bf05c9162e43d84971ef221822bfc4ef1ed5013626e8155080603445b08feb009915f678581f5105611d45358f2084af3a0412b81888abf04a432e857288db13c41928017004e157c236457787f23af22b9c4e71c2a1d24416877c836b1a9417f86050369157e2af8a84875b100435887df0f5e1f743da84d709360d441ca832d075a3a3a2b6c325002e009c7b48c2d0abf1a1409c41f58d4613dc1ca81f48ab306347e843df8f7a0f7a2abc8770a8614fc30f86050c3a111c699444187f6100444a844111390efe1df8c13051a0a4460a454d8fb63e4a2a5c5a90d31152614a8c768a5f0c9400b80270046007c4568e8511610cbe197889b09ce1384233432f89b60cba293c18d16ed0c7e438831f0a4e217417e83bd02862992294c6a309ce3bd470a86bf006a024c05b8d891eb10c7e18f88828a4f0c7c1e488828a3f0bfc23f431f863e21dc42e815b0a3e1a8c26d87651122149c292cf3b0a4a1432293c3131ccd147e18f885d05fa222428f87671c22224218fc877063e149c72588888a4f140c35184db029e0ee41e08495094e21ec439852706a20fec3ee87df069a17743d786bd011a3f1c442885f0b1221541b5845914d1149e79d86b10a4b21cc1f884011dce221218fc31f112221540ac82ff0d46053c1dc849516f23ef218fc31f11110cbe26e84d708c50c7e43b8325063e3a1441d889110f61a9417f849709ae147c35887410fb61a2c3448751077211fc36e84a7110a181c43986f506223494196832f10ea14c42f387f70baa34a228fc8770802221443b83fb07e2234c77388d6898710f477344a389da12947074437894a1bec21b444188823b9a23fc6a50c0a1b72233c32508cd11ce0c98c0e88cf239c74288e288c70c9400b80270046007c03d8e85113d0236378808c87e70c9400b80271ed230b41f0c68102710f2625283b8878312847c443bf9826306c145828f19bd0ef627e84a51f110ee6281814f1f110e3e26484c309250dc60ea826c86d32ea45da821d17890d962788a8486c313ac28b435ba09e1f7201ec5ad00790d4e6b2855e810715341b38082869710643a7433586a20d4c1cb432194d639e217bc7dd069a3bd2171cfbd08f2394216ec38f07160cec38442af855e262216bc6f7094a375a163c0eb1d410abe497846b055e23cc49786f71cba12946eb8eb107e210e4216897700e21a6c4be897f1302260c2c1835110450abe497846b01de193c08d818e855319d483e42a38932395213bc6a5036909566e581611d6a1acc12a8db105f1035606a8f8484eb02bc7c28d4f02d509ce0288e4284e3056c17e883884b7142c23d85c0849f129437d8e9e83f310140fc42478d02354a11bceb504963e2a101c0cf1b9507fe1fc8eca83f7181417d81b483f30c040f941f787ee173434f8aab0c0a11fc41041f59e0e3c2a0f9c60507ba03441f041d18b9a10443dd41cb9be63e1c2688fe2838f101430290170f2906d617186dc82cf11743e78fae82670634811411b829e) (q (ReplayFast.packedGroup 6 0xc6414c8c968bef02e42fb44918922399239ccf1f09663c8a197c0ad02d5013649e8957009a27620f9c2fd065d00d60ac8d3f09ce390470a8ef51bda00d2062c0c503e511fe181847e81430284269473789d636f2396c2bf125915fe2bf89348e57087c5b3461d944e142a1b4c61d19fe0da410d8cdc8043008434146278c4e342466a82971a2501a603489d88c4f189c67082911a450d262f38e8500a2388c1a4442f865210ba1f3c32706520f9c00b4729934a26a420d89a28b0316044a544df89be106a393cfa1134504fe2da813e885f0c9c2178016872b0e540ac86a50f2502264eb808913c1032e33d8eea8043008400980ca859f04f400a82ce8e330a646294717889e41da217c42f07d10b3e35582ce8e272ccc4a8470f800232320a6c0e702990126024804b077d1c2e00890388e13000463747079c9a09247c34701826227a2008c0111841002604e80088dcf0a3457f4043808604e2368cc3d0d8b1b1414b829918391b16617829b19c11ad668a8c270536335a0f1c045037d027e0f1809f18b5078e0f18c8b03be31320f1c1e303ce3112353ca7f1502173454146a190561d1c0b54685899e058c6df83d08ceb155c373415184f20542339c4ef09422a12336c4350be20f3228cc4a50a3119ae2a98d948cd3136c785840d1d590ec620885cd0761199e2068e3a8c17063432746098c1618222d7c6a10b5e1afa332c40f0d6204c43ee834d1bd1196635982e48cab0afc4a5465386361e543cd875114d60b8a328c4dd105e34e2313c289051a33a201bc221006d18761b4821f0442330a304c4a70de23882303c4e71c9d17ee6168dc91aa517d62158e5e8be704c470085559aa23bea198c55500720cc22f6c93f081a25022f2c66d0cb5178627983ce8bab00045d08c6f0436313a2e0c4a109250e2625383888b7b137481a816a876312c42598e13076116e60ac8fca8b5b3c6409e45a182b2139c7da8e408b27127478c458f8e7e11ec763458d883216321e3c40d078e3c2a2c6c4e70a1a14fc3ee45358cba126c7c842ad855a14d22c5c497103515fe09889b88aef00442dc456f8942047433e86928ab741542d44549890e15246f3411d8ac615845424035823a00d439e903a8aaf1acc35382f28a9b045c0c745498ac21a6a2a1c653063914fe273869d097a0d342ee816f0f3a1af229cc43f031d14d66cc856f0a6914be3c587948a53053c06f818a88a711542294527839a0aea263c8d91ca112e624582b6836f156c0db445b86ce116a1d3c0490ce50d1e263844f09723a941a3436381ea0d8a01ec0f300790d8e1d383628a1f0a5c82e44ff8b7a106a261c64b0895110616883be883712646dc405d80de033201ec05d00790d8e22083630f4a1f1c20d403d812200f2244d00f0a1d118e1a28ec320d90cce1b3833288bf18e4788438586020e1222dc0332055114620785e4888f0bf43b341f389c607ca222c4e7155501e626f807888831554823443b8dea407a201c4dd15850e7e45e8016814302841cf43f589de207a1eec8d5002d0f2600b8de0877b101474643af89fe12221d6cfb913950e3624d8f38854f0a9c0278138870f13941c384b1095e3f54786438789ca02bc1d88e7f0f6e12cc41486be86b7055478f43439f9a0c6c23d9006865f056c26d8f52863f1ad474d4037806e35bc69a4037806e0ea407980b6824f0a8416d81270ff500fe01f85be851f06b45a98cdb03d232f20ffc4ef068507865b481e119c107ce1fc8f8e83230f3c224833b07a105fe147854882db3c2c29441698c364192069c09101a6355a0a0c49708bd03b630d86ea81571384055812f02d902261ad8f92804702b407d401f9d4e1efc3da84e5072a13dc196907b08b605a41d7401781da2174438831f10d2005c0a08890802f0c7c4348191004605fc1808305064a005c00f88850df6130c12784431a4a02246938b6d06c621ca0bfc30100460ef40a18877107e0344531817e83233fe443b417d880a07ca0a0cd79004504ee0aa817c822710141ee40238046220a076c02301da0f2418f830d118903e627181f680f712942934023804601ec076cd91028101ee03d8875063e21a403d802301da221407c88771bba3ad42ff81130b9a04ea089ceb50bfe0fd426c88d10a1a0f643f388971b5e262417382631182404445c40f9910a150c29f861d10ee03e40c881ff07ea136428683d90fb6044c7ca889704be22fa089c3f51d1e0c9419388cd094e044c2e88fdc83ff172409dc3f50275064643b83f509b214343ee87b50c0a0e5412f88bb0ba20ec405988a0822734bc1ec8caf0c4e044c73940f98a8614fc457887711560fd418f88a701f217fc30e8ddd0afe04ee1ec862a81f30fd475a88b50882181429786b10fc2202444b825f114503b6133802280d3126c75387bd0a99008e03d831f10ee008c00f813b065e03b41c3806901f222cc46f84d91d22227a07cc0f903fe136c2018e790fba1ed40c841ff9186368447041919f1e064430988ca8323368413088be81f3136c07c84030322391473c83010fba1ed40ff82611f1e25ea0ffc4031c8a0c0446741918a8614e445582611d0e228c2fd85d301622e1207cc40301a222ac45388b31b42136445a869f04c2228c7c780c58f6e20a47824069870e007c01180ed0276141443b8325064e031422284a70b46) (ReplayFast.packedGroup 6 0x3bea063c089073e031c0a388b70ea6256a0a3c8b70ea61384131894703ee051c4a541f7860a1a7c3a984a504f20b9c36981b31292173c791882b10521d1c3bc880907ee254c0fb80b31f9e25541128153085a038c1f48201099a0b921fbc75310b210e40518e2b10222554834860512a2162431440c7801a27cc00680890ea6257c0aa8263018e267c4ba8e0102af381c80840c78ea6257c0aa84fb060a0b14270827905ce1b4c0d981430bde223c445898b13ae25d42e781571f9e02cc3a680c71d5e05e42ff83f107ee033c1f689e08bdf0c148138155073e12942708439014620444c589750b9e41a44e784990b1238ac4f083fd06a218bc403880d069a17743d8816f1bfa1aea2f1cdcf1e45022600686fd011204c4143845708e7364409e84728113178c6c886fd01120c140c98c990602267a044c5e302aa1bf41828fa904f20b9c7cb90270da638cc0a8869b028615240ed8fcd0b520c0444889ef131608fc12582490d6e125c172838100ca02222f1cd911296064c37e830504f21b4c7d482b51f2e1a6c2a481db0b52092c1248381196e256c4af860512a9161e0b0830b030916162ab8a668aa31f4c177452f8cc6181a257c52f06350ece2f785e282af02cc2e784e1069a1ed42ee81731e461aec25784590765026627084b302ae1afc41588290e8e1de40b58225044e04bc04c87550aa1088e24b8ebe818f173c226873f0e8a0d343a4877910121e5c4168629063a1aec2d7858703da161432f8223044e1fb404980c682030c540804189869a17740c4458f883e38922c5c3151c990c3e187816105c90036309800c8a7326644d589c913a614460ac85f287ab125c4ac436d82aa38042c788028697186c00b861683370bf40b6c6a302b20c6c3ca87970f160d342ee82cb1fe605b20a3c1310cc640443038796828b04c4789400d8dd20032055c4a5029e0c541dc8fe50d5d00363db81910626376c2708145092e142c3ee834d001a256c4f889051ef20d6c138899b130e0b9c4d6400d892e138428583131bb6051c0cd834b092e138428587dd069a055405584190fbe1ebc2ee87db09ea0c4c6ed844d04e237540b88f0d10c6219c4328869135e04ac05280a7134a16bc2888fa7097a1a7426686bd0f261afc32e86610cbe11642e4858b079e268c224833507aa0db4388806d001914462ff861b0dc2269a1a5c419092e138428587e110121f7c3d787dd0bba0d343ed84f50626376c226894d10ae216c42c885d12ba14e40ac834b0d463bbc534877d0b5e25243c980a70cba198432f84590a2218b42ff858b12a20cd41b5458b894e412c34c45118b06097434c8947094e16244a8419b91de241c3d388f6828f125c270850b0fba17741a68eb50bfe186c0a3819b02aa1b8478f89df13020b9c2c58994833725747bc818912960b9c4a44147892e138428587e1101223fc4778907200605542c588f305ce23d20a2c7b703220c4c6ed819909c2240c4ac887d110227b40aa87d513560bf47f08a650f1a14442198145028e04bc05382f5047608d43868c95188e1d740cd47d582aa27ac75a82370bfe186c4cc89db1c023fc439f41918f6e072a073c0170332061407384bf0321072e0cc81ca8fa717c46ef40dd862a037429447b79c221eda3e3ced913351ee613889ac8f6f1dec11b879e8f4f1a8c733479f84be0bd23c6c2fd02aa3f4a374c6f30dd10d8621c83608ef7097c17c440988120daa374c3130dd2186c00b90270d5d1ce6700899c8a732574334895a8a2703846e5451182aa0bf4518438f8ef625ea12ac5391ded02f60a7852901be019c05e87fe8313139c39c40358f1a00d2080c2e704a9019605e8db6805f0c540a78501086200bc6f98e810312132c268806514ce1444249402f862a053c21885150a26299c08084d1005e0e3a1ebc3d70c5101de35b80770a8d1e767d18ef08f072a242e88acc8b8b17e406485c5055d1dfe0aa815914891dee0678022870f173420883868ee717741a68f248ed705647e743df819e0f7a3b4c11b01151d9e7918fb31ec51d960b58df701fd1d7e2738f231a823c7a3acc15b068514be29782c881cf3c5407381888e9f13747794433815a28c21ecc2fd1ea5096e39f834d1aba1f7412d42c79c062aea109cd4f0a0d0376268814f01b907ce35282ff1acd013602689d1058e2794219831309ba141410981f3023605a43e5896d13b2134420086eb0a1a17fc3ee83d90c5a17742c185890efa271c32e8f3c83e726e40f98956886726e443d887909ba14144f486a51c060bfc4ab8311029e1f2c15d8d6702ba057c0ec85071de600a44e380bd12010b1e02689d10c2626e443d887909ba14144f486a51c060bfc4ab8311058e053c3e589d90576359c25f84cf02ba057c0ec8f3b0052271c21987588e831f6c3ee878b069a00d62ee8034890f1a943518ad087bb13cc1ee86f51bae0aa433d848706b206ba39ec3010e770e1418d41658f063bca06dcfbf0a8d028e05c839d02ca036c05143ef87de005a190c32110550136026893c835f1bd44058694809b14144d4873b13ce37644dc895720ea27a475a81af0bfe1bc44f2861b13b2013420089011cf20f643f390031b5e260c17389972022098c4b6473b8a0a376435c89b90a0a064c4ab83050e76084c4f4473b860a13741c2830105d2326409e89971806))))) (q (q (q (ReplayFast.packedGroup 6 0x8e22b813d07e213b427e80ef0d721ab40b082eb055e02b41008131133e372c79980cf132a008c30290170e5d08065c78ae51fd20322044c01f00ba00341e7827b040202241cb82228113106424b84e11d7e02246e983010caa252c4a381310b7a0974056894884030034100895901120b0c4cc43cf80ba003413d82e9044608041cbc49709c20e5a100c00d0401088e11189ee84f7007c077819906221c1a0ecc99f13ae17cc4e741d194da404454640bb86220adc15d827b03b23d1200fc05d001a02ec0e88e5d07e2193c27684a50dee138422b83cf031e09541b0842d05ae118c09e8423003e04c45348c330e7e2c4c3a88f710a3e255200fc99f132626544c886a50c0a007a211c94d134626944c681550be50f3e37b84570c16242447b82ff05ae0c4409e88f5026230c20e8c0bb001a13840e88201092e088c1cbc3f7092e13844a6833986023afa111c49709c226c44af82fd1d7d08064d5895907fe27ba0e8c0bb00ba003411284cf02a6053c1888fe5023613840e88d390fba1f841a6880902e23804052820103e623dc4348965131a0aa415d81db05da25e47e789a5017a177c4d185e1082616242118eff0c5908060a783111fca26c44848891133e209c15482bb03b60bb44c5876b13ae177c08b85e083a3089426789ab120627bc17f80df104e09dc2ff860513b6045c1f541a189e62cb205dc05d001a02ec3278e5d0a9a02ec0c4c75301fb0bac073c11b04d902ee05d80e7061a0ba448188ef1db223d2073c4e11b220ba4073813112962664180822281cf071c13189591296251c69c87612021033616c8dba81773764044c9ef12be3b64174899e80bb01744f8805d001a03f4552808909c211344d6815913e613e417f8905086609dc18d8a310ede1e543cb80af0cbe1e2c3a887930bba068472883230b661114345866a80bb017407e8089001a13842268907135e05644fa84f905fe1a9413b8a31063610cc3008605015e029c3ca878b0f263b74165405d81fa039c04480cd040201740e8869f09f21384226815905fe09dc3b78a310636180430186050cbe198405387950f161e4c0d08323072d017645b81d100ba12944a689a502363e1c7e08e1712ca033c4d3818913450266383894c80bb074434f82f3031e0c440a782bb03b60adc25283b90236219c4d284eb00ba096421889a70176101404c897880bb1294063851500b902ee15d81db056e09f47f283b303b202ec02ec9650116268c20b805c81770ce406080ba86df0ce482881cc8403033407e8089040223da066c36f01fa039c044800d019a0f3a05dc2b7057609f413d81db076600a405d833889130ecc19c43cf894a00340c789b102b216e44af89d705fa3f0c7e089e086e329a41a68797063603fe17e895e819b033435789b10ae6198c4cf40cd894a053c188811b07723f9415b82bb04fa09ec0ec81db1362056435185b90ebe275c4c584eb01fe0ecc06684311b460ce61e683cf067239b2066c975094a13f44e7808b018e01bc0668515083e2b5c0e6436f8112003448442c3860204c483f41c7860241fa0c4c405093201bc769858906de1cca07ec0e70112003407e89f1001a022407380fd08ae27d44838189027a26740988305038e063c4ae83011805071e6e5811b1e66033c4b989df038e40420c4c907094a1c0c0c7895d03f2277c7e089d5015e0b9c2e240fd89c2062407e82c3133622dc0d8895b0f2e046c808897085872414381895b02aa0c0421982e7130d03f634f82c303a222dc1b880fd031e252c4a98f791c2e12644a840fd8d3e13846e5811b1e66033c07e86631ef206c42a1847910660afc73a860512d503f64b18995080a181474487950e5e201418e80fd03de18b21b8c4a50e06063c4a9885b05ce385c7e08949075a0262161c2c311ea198c0d8852d0f2e23bc808811b11e10b0e38188b711dd06264f9818905ce267c0d88797202209744ba41899212262c05681890f2e0c6c17d82c3133e04c433186a110490b0e1b88e32844f0cbc15741ed817603047298ea28133173c05681891e46178c3af82c30e62201c41481310ef2089c75981ed01310b0e05686a11e4506c6098852e81ff105c20289cf1dd2278204cc0ad0c5e008c04c80fe81cf0034044870d01ce185c4fa40e78112003437e870d05e60bd407381b113d634e483a87dd0bba261432e8de7135a07cc188895a836313840d8845120ea253416188ee88a322dc4ac41b1833232442708451092e34e43ee85dd130a197433086970362129c0458ebf169e08d417f8c5503d62592228d0811355039e07389b113de09c44af40e793e6066457d84e1089a053c1ac89b113de24240ac86a3092e3bcc20c845102ca1f6c2448df913ae0bec3c985c9014a0e4c6b680e68e230a7c2fe470d83321bf4386869d08ae04f4607813113391c360cc86c70dfa1c3434e8457027a303c098894b20ea2662386c1990dfa1a7422b813d181e1abe098899e8d3b0b9c1b88f8a85870bfc0b241b184320a1c0ee81b9192231540d8875b0f120b0a30bc9ed135e34e4701895d029e17be18881f287ef0bfc75f43d38ac616a2112c3110f950806270816d85fe05b2044c0890f3d031e34b8dc10d350226063800d13ea0224182830102aa41fc7e6813102861b4c4ce41f782aa1ce2044c089018e1d4c4ae414787a6) (q (ReplayFast.packedGroup 6 0x2f40ae89cf02af14d478c40fb89ba41e43408129166605bc10989ce81b70e8400380db01be13bc25083170bd62a9c00b822509a21bac30c80fb1e32051e813878081f70fd425080fa828b07342c540fb8d022ccc131854a81b701344f140cb809a2b2a03cc4e1028d007e27b8eaa801b16742cb86330d6e09fc06d4007803e03ec00684e108ae051400386f502f6064c03c815706023a540658ecf1a721f741a687b50b2a108c1ee813d1e1e2632065ce9508ae059c4b780cb027a266409882bf1801032e74a89c910fe220c37a84570cf60bb406583dd05521a5423589d30bb6167419683451926327c120800082cf26ac37a90630b4a14e41cb899882af01e40aa817b0dea27bc24b82230b4a1a5410085a313ae07644e7840705da37e4059846a80f305ec27083d512be25341fb8958800f051400f80fb09c2059c0ab83010312129421b86fb1c32093c707808f000e1a6c34b84bb0886160c32e836d0a5a26744d78889110e27344ea8677083601e43e489df1aba1834151841c831305140b38157031241d430b415782ce051400f80fb001a27d4446889113623f844cf81f7094a10dc37d8e191c1e3d1c4eb869b0d2e273c25d85830cba01e40ab41f784e227ba0b3c145003e03ec006895f02ce253417f895d0ca625620b3c4a5086e1bec70c896104f5051600f80fb001a138422b81450dea1ab40b3817b03260ba409e8e951dfa07dc18082150cba16946f282eb0d2a14ac2ce834506ba089c14b84410d69089e75f8998842b0c041b6830109c21cec4cc41f78dea05ec0c982e91d2a115c09e86ad03ee19742d28de505d61a54235852b0b3a0d141ae8947035a252a0fbc58112b105ee37a84a282cf1ab437a8e9512be055417481d9139e379424c8222828b007c07d800d02ce089c69c87db0fba35741a6814502aa41d4180817b028635340fb41459a721f742ee8505032613844ae8145130a2aac4a5865d0ca60c7c13c885910ba0bec7198f9703b61a64173859d1292151c10a8000844f003400f80fb02ce138411384a5086e1bec70c8e0f011e1a6c34b84bb0b06197413d8155060214b444489cd110e275420d85f300f21f244ce89df1aba19dc215813b0c1a0a8e06783ea84f713844ae895309fe2542113c959031322dc4f6416782ce27bc4af8155092e138469c89f51ef21f744cf834d02e20b9c4c580ad04ce24220b3c4a5086e1bec70c8e0f0d361a5c25d85830cba257c0aa888d1122275c0ec89cf00f23d1c0abc9e10c1a10ac2fa83eb01c6063a099c21d17a503ee281801f001a13842268189094a10dc09986fb02ae1be472e84ed085603ec16b814f003a197415182bd015e059c27c8227026205ac13d873f13460e544e242bd91ee23ec28888f4854726944e182a31325089e27c84e1089a26344ca81590d4a3b8c77740fb9cba10ac1f884a509da1be435c86fb026610dc28184e105d60ba4157908b029e372c127801d019e197416182bd01f61cc41a68595044e106c09889908587422c4c989c311fa0f3c4b4416789c2115c4e78b1313c21abc24c8166857b138447d88ff11ea126419681310f861f3c22e401d802e378c349859d0c7a1b5426486ab003a0f220abc01f0312003415e81571c3204cc12786fb086e1294003c2c3050e1a5c34d865d0b06102c48389d5139a001c4b9440b89f2138422b844d0d3e2614410882b0f161d443e8872902b20bfc2b985a10f261b6c3c882cb0dba04ac84580950d1236a47a74157826610dc4d889d71212055c3a28735049e25d42058e19139d102e205806f1e5d0af600f81890df604cc21b84a5001a115c0a78703060e372c12780cf084e0b0c21e85a30d26092415e8ee50ace094432642c388ae118c2228433011610ec05784af0262198c16144af9322258c1968f9e887723d421d88fa888b27544c989c308771a7c810442789c227d44eb89090d5e267c057816b0cc61d0c3a285b70e6a3bec2308deb139e0cac4f085a3084d10ce48389cd12e62674057840b079f01bc0988764858741cc0b5427b8aaa05aa0c4c01f001a06246ec82c3079e34e40a7827b0cba19ec2ae81310bde263213dc14f1a721f742ca87b5069a388c13d85ef0847125c2708457134a1c9c4d1845d080e04c44c682ed12f23f3c0598e70879f0f3c211867b1d2a14e2211ce2310fe220c29c81af85521f8c0d743cf858626ac17f83dd133209ec1cbc65d02621a940ac84e1100629a423c8efd0e7e10ec3a8901c858726c44f78159092e088c16189d71c46273c0ec840705da37e4059898a858705644f78497044609ee37a8de509a20892111c65d0cf61abc291420189e6224444686f51bca1aa40d74189803e376402ec26105e9007e02e82011cba193c00f800d0446153413d8457027a1bdc4f98189062230c417f89ac84f704c44cd422380ba0b5c100c01f001a27cc11182011bb227ac3e3895a8447007c006805d13e60ba4100c201135a27ac701895a84030c440a789ad03e634e44f5415782b23c344eb408982b21a9417f84ae804702b409885bc803f007c077805d0d720034270845701121bdc3278e5d031e0b5c09e80230236055c100813104da08e411a823b045208645c78c1d1876307c05780a7101e3d62100c98d02b20bfc13b8a310c0a02bc4ca841f1325055e270899f0d5e26c44ba815714d1) (ReplayFast.packedGroup 6 0xd764ae835711de094c4ad831309421a0434c858309ba3bcc20c87e1101218b42ff86eb0b1a05644a6435789ba2404026827f14ad073600381cd0dfa08144f142c389ce1e320e6c9ed0586001c4f186810942139c189835705fa073437584bd166e04a43c641cd8626409c10286810c361b8c00b8e6b039a050c812435784a626aa1a2c4dd093e1f6c3ee8fef069a17747ef86bc867b03540264211867a128418f86991c52165c319863b0d6e151c10883448697128433e859d0d25032e13380ca868b171c80d84bb1ba22cda19ec4a10cfa4052100c4dd0401073615d85010942113c30d8781069640240e640cb81961dea19bc66f0cfa0c5e1898fa7204e0d2a186c94d0cd2254c111c5571f4e186c00b84a109de2ad42ab83f516b200547e440cb8196088c044830d09ba032c19b815504a60c5c1ec89ae862f032c044830d066e094c3dc84a10d021a6426e80ef0626409c0cd815509ba21a403e87dd069a14fc18b8dd480fb14341c6840d00fa268a19bc25312ba1a044a6895b0cd2254c599907912a204a4683838c862f04a473584710ac63f22186c0cb0586088c4f6825313d6139c077819b1355094e34084a10d3209e41848eb5056a409c1868253023a12fc32c430d9f020b8e1a58eb4858702244ac40cb84ce032a0fbcda105c5032e00380cb01120b0c02681f712ae279c4f29075061a1bf454b870108e50c3675a85ff009a137420685cd0a1a3c743f042c3800e278a065c089000e032c161826b05e90b0e6d082c305c7279c4ab907513d10b0e52a808d1591032e00380cb058607dc02642c3800e032c04480ef14aa2b2454e8ac709ce066a065c0070112032c02682370dfa0b0a151c3a10bf20a8a161c3a105ce17e40c982a399661e0c5448988819729545648237011b22dc5654089800e0234065808905460af605e8e850cf21bdc2b684ed1cba140c16b814f1ab615bc06d83730bf5036e33c83f501b502f637b80bc85470a8c72586f71cba140c0a7811b062227a44d482ff094a2c8c249837916da3e8c1bb869a8547240437b84ed0d720bac15780ad023609b421b8db501921e72044c0cb1bde02241f980eb05e5062617f8f9b0c1d03ae0a783111fca1a040c481371aa502ae21580eb1dae3962044c0071bde02ac0a78311056e09bc04489a88157001c06580ab13d1075e1f981d684f70eb47444227883e0e6418580eb09220fa20ebc1cf002a12946a18431066e2ccc337868d06ae0aa2065c08d000e0af4065827b03ae1374480804d015e3e143ee834d1dde26a20ebc1d70332278c25084f10cf23c641888f1483af1ae423381d713c5032e15e80cb011a001c16182a3094206640a783111e2a12dc11342c385461b5c34084a1089e140c0a783111ada081415d81cd1c521bf209ac4a10d0204d2151c90113c60134164840f1f0a03543ee84b102b21ed4550905b04c22a1a13acf85058609d43ee832b025217747ff84708197023400382bd054609ec06540db81b61542065c9011c96032c5658aa302b20352161c0af1b1e3e12151c08d057a0b8c161830d12120bcc0a7850307820a8c4eb835920f204dc05d430d858627ba17bc4a10d023d6c10242e3857a023400389010586032c5658ad1154602bc20782f71cf10b2602680af09ba3e143ee834d1dde05c455083b1153d0b0e04681ca857b023418642a9889e0fd427786b71cc10a8e05784e509423e1413a87dd02520d343da85dd1e1a12c42598d37065611c432e86bd13e909fe05783b11f9502367d2808c842b0bfc26e86a520de29a206ec69f09ba0bfc01ac74120de0b8c01a8832811b001c0468d9101ba085413dc27b08de3a14028827e84f7128423681d79d0a11bc33c84f10942113c281814f0552375c34c8e050dea0d642b183750a8e16a4718839b053e39dc15c815f03ad085606e827b01ba128436b86810d32081432386fc83e719e478c40dd9b22278c4d4804d029e0c4427282ff0d4a41bc77783a102b213e40f982b70c3a1434137847507461e3c164408d9f4a023400380dd0546085205ec46f0cf213c4227850302c21ab405e86d505d635941a4833c854727a42378e8500a209fc2378e8500a219e4250844f0a06053c10286f50d3238141ba85631cf616a213fce690449085606e8007042a36444f4827b829e128406f8311044a17ac25f82279e321fec15b4215811a037410a80071b22089c34084a10d3238a42ce87e31c61089e0658ad1154605642438fd704d62a2a10ac08d080603740038215094227bc4eb89f513e6080620682010a19088e37e820484031f741a687b50bba080210acad101962b2c567840d0a1a1f743b9825f151501a630886e50bfe01a443c8609138d084e3cb831884033e3432e85cd0d7e37fc6f8832b103907de4f289e70cd226a2046c07b0119036e23786790942113c78c8015023e1aac7028692817b140c0b086ad076d023600380db0742023405e80ca82cf073c2af8b32817b037c3e2842f0942113c2818311029e3f9405e852681b7001c0b380da83b3128433c881682cf059c1d08e4b019611bc80c812913de26c44f989cf09ba084c5344189829e02ea0b3c4f30742419c065867908de12841748f19023e161a07dc4dd0a16126c4e740db9b220e8400380db019612841f084ef13de26c44fa89f3111a056407d82250622))) (q (ReplayFast.packedGroup 6 0xc040aa84e912e6071c8268f7f06363f3409485ff0c0a033c3ca879908f612042418f6913be1d443d7832b01861b7c6a48e4881870cfc0ff89cd13aa1624204408d8cf203b203ec6e90cf227d2015cd53185a0144252807c802b00340348d530252022476080cb013202340e38d5309d2164c08f8c2d00a239a400a84a51e360fcc22784fd01ae00944fa8d53185a01441f984e9094a13f437b8e5d01b600aa012c31f060a009406140d789d215bc37b89f4811b003403480cb0112026406b808d1aa5035e16b8ec113e9032e044800d00d2037434086e90132197429680cb15c214b4273815501ae267c4d887911f360a2c10940d7858626c2065c305204e1a0437480990cba14b435c83f302aa113c25280ed01d204dc0ff80fb0f2e177429f86bb0196173c4cf89751316278406b825f121104de07d87970bba3e344eb40fb933e40444ba40e98d021ae4274866f01da0ab437480990cba14b42738155025205bc30387490f2e20b435d8f8d0b92051c3408577060a0fcc07d84e9094a061c09b80e8828f1a9c8088a90826f1a3434084690cde0fcc27484fd079a1a1428a82a903b6027c4ba40ed8d02051a06ec069001a022404c8d5302520b0c04c815509ce354c094816f069a1e5c45b8c2d00a23b041f984e9094a03742c98f1b023e0e445be81d081bb22dc34c811d13620c1481380dc8133256c04c80ed0cf22572076c4a51aa630b4028807d0dee2572061c6b70186151a04cc09901d305d40c781171031026637980990d7203a4076865d130a20b46d7831d026e051e12e82f8826f19544a340fb90223e6409c40ed81321ae427484a51aa6164c78d811f16fa0bca074c6f312bd026604c81a5204e0bec18d8f8b0f2e3e6c452409981d2063c1158681185a129434c8d53026e390c20f84e9023a04a41f980dd01da062434f818f148607ec04c40ed89ce0dc452340e9894a13a43408d5307e6257c3408699023a03bc07484e702d903a63408137129a037618f83051f1605440ed8db700ed035e068840509ce0afc80885431a8e1e52065c0e91b6e1cda040c0811ad501f60ba8819031e0d84721869480d3003404482f1000e022400689570dd2279c45b89e8801b003403e86f500d21284278867908de3a146ba8de3064a01446eb834b1c463ae41674069801a01f4044800712ae278c26e80cb0dea064c09e8069132e27a41808ecf070a326460789a906320b441458c8280d30134308801700d1032e37a82ed20c611ac1ee8dd705d2274424a877f09ca3f3c1a687dd0a16278a03ec00d0112001c06580ed01ba13740ec846f025203ec03e8dd5069a1f744f9830120e2035a03ec46f002a3a1419280510aee204433c84dd03b204a40a3819b1baa0d343cb87dd2022142c03e847b01ae0c047b38974833713740ec873d133d03ee23780151d0a0c940288577102219e427884a11e3607640948b7d01f50376076895903b20372076c95713c6384426e873d13d1032e06584dd1c2203b4237812905d203ec0a3873d1361051e26e825b14d103ee4af8215129903b60658e1109ba255c4f48ecf05d226a2065ce110196256406ec46f0252071c4f740cb9c222954565815506023f341ff81431a9a2a72006c089000e032c076800d01ba066c0a381cd03ee03ec26e873d13e903ee0a3815501aa41d42508265133e275c4ba8345057e278418e86150842391c1aa879b14d603ea0fbc08912ba022400380cb01da00340e680dd0336051c25084dd04ca257c13a8953128e195418e87970f36177453589850ff2197438941cd801a03740a388ef0402241a0cdc0dd067a07dc3bf41479b420bca06ec9590c26094c4f6408d8252071a006c08d001a0bdc0aa833c801b02340a3819b12be23bc4ae820509421a0434c86330c8a0f9c31d827510b203744a9800d129901de13c8f8b060a069403b419b9202013452c8a5b081e1eec2e9833d147e0b9c3bf41478de208144ab408d92b227b430982f7011903b604480cb000e066c0a3819501da1bf40e682f309ba088c13889f513e20c040b242719f6224a2111c2f920ea08044f984dd1de6374c3ee8235069a31546ea8295133d080683a8908839b137417c81cd1482298448e8dd3057e097451e41cd81da1bf41ab88ef12b6137477987dd0bba074c32e898512bd03b61648155067a03b448384dd0aae0bcc15189f081db08040e6827109ba155c74589ad0aae13740b282fb01da269a0e6ceb509ba155c7458155039a186c4ee41cd861212842ab81cd06d908062ab89051f4e1284100861b002e20f447e878104450b261ab895d11de0b244ad84dd1de60c343ee865d0bba1df44a642c98aae13744ad82a39d6a17fc2508ef308321f84404862d039b160c19b8698828f066c04480cb032a051c37e82f3039a094c7d88ad484a722dc4f741cd94ba114452f41478336155c00380890196278c0ca8959039a051c569846711ca3e9c30d8781158a417c06884050851051e003819b039a278c17989eb09ce09fc75a83090c36005c0a3822313a507360658902833702240658007039a06540cd86fd040a240402682c905ce0a8a0cdc35d02aa0cf4129819b04e226ba0cdc155033609c425086810d32160c1298313135a0db626e8ef3083216343f087cd0dd5066e129890509ba066c47b433d867a24021abc35714b1) (q (ReplayFast.packedGroup 6 0x544410882b1aba1d443c9900d0e8e1b641c982fb02e20eec03380a3097202940a5806505ba0d4c01d40d390de21ac35c82f51342086411983031ee211fc097812b0e7e20dc77a83c501a604ea060c4a50de60604113800b09d6038c06081bb8a323f041f889c111f226dc34f86050ece25ec17389a102b206ec089894e837718140a78ec9100a20844c2865d15b50306071851511f2063c25286b90e060ee417a80c11366105c5b2806f0236259a060c86d029e03020cdc25d1f520bd2060c31101763d7406081bb067601520c0c0e31269002e12d822701c61bec37989b5126a27040aa869f038e20846ae878b0ea2066c0058fd712f5002e077828704320b9c4d0869f02aa0c0c23f8d3f1ca21b7416584830d1206043ba8521001636a20cdc1c71042139c14182e704fe066a12dc22701c61bcc12d894f055b36744e089b501f226da12dc0e304b60aa627389b504fe23e2141c6b912f617e406485cf01662f1212dc4a50de627e45098a1d055a243a113c0e302e507b62e6841104762c92071c25b0df61bcc07181ed053e1ae4113877a84f7181449d4227844601ec003822704f20c140d98e2b12563fe449d42278d721e7a0f6c6f3053e07b413d80e3094a001c0c78fc1125623b40fc893a83db096c14180e3030b1ae417986c70a2a12941dc82f909d613f41138307029e3f940b081851c360aec14081db03da0ecc1b742838de60a0c14fc00712890a0e37d869d04b61bec0718283000e24ac1ff893285071c0c35c82f5094a0ee40a783590622046c05d82bb056e03040dd81db053e0a8402a869906760f4a071c6f304b61ae437d82830ef6030e00382231f4a251400389390d3e071c07c88210bba1d44003892b12760c0421680e30dba030c2ff8279060a06cc1f640c3800e030c49942838de6096c141827b055212940038945127223b4156c5cd038e104441488090c5e160c188814f0b561a62141c6f304b61ae4179827b05520a0c00389450557001c07c8f3312750aa6003828312560a8e0038945038e0c043b64283800e24e213dc0070df62502046c2ff011909d62ee80c281430b8405041c78b9a071a138c31b0b9a1e5c2ee81c684b7001c08cc6f71285037e06f811884ab2cac3958b5c84a700045a5413f80b204fa07dc03301f502161fc840f1565006600c808481970e0c02385a9068e0184065422f813a08bc76f407580b601d2118c4a1094e3602115c4bd1d05088e0038940842b29e40038a0684272af40038a348403113c2e0418b9ca6062a0fdc811057101d6016807483ef16c410f87f4816b00b40788f4d0e4602d20ecc0b11451075e037892c83a3086413641cf91f226cc0378966839b284450683031439071e2718aaa83632b041818301153105d60ba8a0b1452174c51c417582ea0abc2e88a2a82eb173c2b4416b800232ba015c00709ca139c5574005811200140b5802b02e90696091868283373dc448f4189a0e602ba0b5c18902d600120bdc17b0b9e1744557417b957e174c556416b8432001c4a7898f033626e409e857f02d6193c17c416b800e263c10c818d02d623e43a480ad105a05ec4df8e5d0dee2b945c780c9076a3ddc177419b857a05d610c82f882e71bec4de40b3800e02b4059892082d7001c0c6816b015a23e203cc00712f5009678d8f1902960ada002c089004a0014015c64f1cba1bdc276815502ee001c4c7802b04aa063c4dc857f136610e403c89b4800b0094003898f000e25ec0c4815509f605dc00389bf09ce1a7c0cd8005137215fc2268edb0cc612644c289b3104220ac6a187930e8e1f444da8173074a1182002c00709d205d440c800504aa063c2168439034a26f20cdc19b031106964d989b516ea26da0cdc007094a26fc37d89bd0336097c47c419b89ce05540bb800701de044c13f818f136e3f044da4189800e27020c3cf711ff5044e089860514120ef424187c1106a39d2015c6f70cf200aa0c2c2831c35009601280890d720abc72e86f7094a13f4003898f1382253c30588f905d626840a782bd02b21a944dc813d0afe380422684e115ca1cfc249811b12ce0de459c806f1366109421889b7003e26d2012c0250113001c4dd402585e6001c4a784a5000e1d4c6e58f3302c2053c1dc89bf131e270447c80cf136e1a7c01289b91db606c423b84790f7e20cc36c83db0c0a26d421b89bc804b001c4db88f910da356c1a781851042261432e8025011226d20c2c007136e23e427e87bd07b626d421b81d704f626f20bdc663130905b62e689b482c705240ae818482a31a7c7914147817e19b209bc21d1b8903fe019836281f7153c1994037812200da076c10708bd03a6359830e801308c400440dd87560cc206dc3110a5102a601680a881af0c8c19a40cb8a664152061c30308f902be273835a8133073c1558b32811302bc044408d81fe26c2012c4e90b26058c0a5802481130fe473e402589d2127422784fd06823c6c012407d863e0b8a034c1051b950056193832907dd003633c846f09e21bd435683490da9001e0038089001a005425286fb000a05ec03489570d2e197429689e680d3129437d8e0f097a3eec00289e8802b022400680690132005403e865d0cf2023429689f0811b1ba44f9407d81323b046a98129038e27ca00ac089001a01a406580150cf20264252807d011a) (ReplayFast.packedGroup 6 0x55422682b3104220ac00f87930fa226dc1c984df1a8a26ca036c00700da26fc15489bc80db063c036401d80de193c00e81171cb901be4a28935003a01bc04782f3002e030c4a1406f8016023c03784a51c1e135434b865d128624ac49982750565023e00e877b094a002c00e801705ce01bc04781750bf2081405184630186289469540a3873e129434b86710cfe1a6c21f8599097e01da047c4a50d2e19c433f8e0f011e12fc42a807680df3e9400ec945003a24d2017c12908de15fa00ec8ed003a02ac3278e5d001600bc0c7894112660bfc0da893b084a0c4408d8937125a022c0378b6c805f193c07e818e803b23b4055802f0c9e063c06082d701460bbc12781d70039028e72e842b09da1ae400b800b09fa0bac05e816101920abc49e908b065a2b8c5e680a11d2e028a060c6f9126d00762f48e5d08561be427684a5002e002c27e814f049e007404586791d8608e406040ab91da2514055802f1286129400589410822071c2e6882910121ea431740ab91da03142fa818f0016129405540c5928a00bc4a1869f12760314130892e81832dcc59783ab16fd028e0588bad1772190c099406d8a3a1294705402f802e24e200cc0e313fd005e0058017094a0d8200bc00b09d6129428d8517031e00bc00584a51e5a01b405180c1136e10dc4de89c10c0a263c6a189b311f221b449a84eb0a36063c00b851707e213f40a7801905de268407589b90932258472a40eb87ea19e410080eb0fa5006600c8dcb07be1cba060c4eb094a146c0c78f2d086e001c49d89451282181406080fd126503ae355857b0d250346282800481830bfc13b40a380da002c27584a50a36063c28b83f11e5a350c28282f3000a10dc49d8945126e250430283511b96033c08d87150b1224b2036c00b094a13ac28d818f00d712940058047829e06dc34b4019800e0bac1c78dca80171bec005822302e6002e0058fa5008e0064020c0071255002e00586f30dee0bcc02380070032250c4958945030a0aac49c400b8dee1bcc0238007003224ac3818047000e251400c892b1286002c17a8769008e001c476801912561294005814f008224e407c893b084a07b470e4041800e21544298040808f030449a8505028600644a787030032253c35c82f51f4a23e4436887109ce002c13f89b50083053c27583110176046c15b82bb0082022c13e81db0862122200cc6f3008e00640038119128a0c040358271127101ae252800b02222dda023c01902ee063c37b84a5000e250c4a288ed054607e449c8fc11275006637b8019029624d200cc93500d61bcc173897b0016129400c88f9008e26fc4e081550d3e3f5c4da4047937e0e7c173800b1382139c2528b7709d605544bd8151104220ac6ae87510e8e131c0b782fb0252091c34f84e702aa13ec43689b90da6028c2268811096a011c1c98108803325ec0bb861f01de02b40c780190bf205ec6a5401982ee03bc0c7897b015a385c7e080191e8237d45c080d102f22ada035c93500d61bcc4e088f900da26fa035c17701de063c03581810de612940be406b82ee03bc0c786f3138205540bb86d7094a04ec08989b71f8201aa071c00713f603e44fe40a7923e001c48640999232001c485406b934227044df806b129d002e071800b126900ee2fb83cc8017002c07186fb0de61bdc01d807b137a0ab44df403b80161bec3798505000a129437b80e3129e26f44e089bf02aa1a7c03682e704f225ec0a885cf1fae208441489b51aba1d44404803b098e26cc17d82630366259c7158589136e1814314406d93420264035cf71136a20840e3400b81c624d407188f90a0a1bcc002800b0e0605b2005c6f702da0bd410c85050de6001414386f70016038c37d89bf138226f44d082c115360aa43c287870eae061c28a81bb094a0ee403580eb137101ae25286990b0613ac27c886f10d6053c0d8812f025601b44d98dcd12ce01ac2028259136d01ae0e68ef5014e1bfc0358002839b11340ac84f909ce1cfc3a28749101220b4316862f1c8216bc30185cb0cbe14c2036c41700d906c6226815909f2139c2b98e150362197c330873f0e9211e43a8882d1cea16bc30185308377053c0dbc2a10bf901b6095812f050e1a642c181bb1dea029c37f806d16aa06dc5bd41bb893211340ac84e70e7e1d0c3a487af105a39042d7865f0cc2116471b8530836311340ac84f909ce385439f87430e921e4c2db882d072611747ed8aaa830f13ac2828005094a06ea0c0c6f7143505b6071816d126905f650e8a0d039a3dc40be8821142a071c7e08a128277055456081b1153205f47b88ab70e7e3f0409d4179815e1d24416838702a22ac47e08ab882db063c37b80e3137e1bcc07186fb137a129427389c1129e23e413f8155136a044c7e089b6829b05b44df400b8302002c0a5c50502871bcc002413b9e1a2aba069c3111e2a0532005c00b01c6030637b89be80170604113800b01c61bec37984a5018201ec4e0894f02aa00ec4d9809905ce09e44bd85cf02a220844148d5d0ea2202426382fb1f521b4c0d98967028638ac2c48179136e0f5c317409981de139c27583a10d720bd44d080bf1ee2061c41089b91556034c2e4858f136d00ee0aa89c10d3e13e44368439073e03bc27384eb07421ae427e80991ad226e44db844d0c0a034c173827912f6)))) (q (q (ReplayFast.packedGroup 6 0xa2c68741539872308c1468c2a82a30a5c14d8c2a8297052c608414d828a33120a5cc19043e2e2a0a2cce7043e2eaa0a1cb071612134a0a0cccb19c60a3466c413f924e02b40ec413b80023292097c12f10d904ce62a8c83052232e2098c6cb0c4d04be00388528257097403c412985d601e208cc25f00f1044e438800710a900ae0158dfa80f301e44974109834e3be2080c0b9073a178207ec25f00fd03e651d80eb800e27da073c1170a2a130a071cadf15b902ae0558c0081af0a4462240278026009c09181fa81ab33c45ad81eb197d034e0ef8b5681a30dec70440c9803a0012063ccf303d234b2062c4010832244a05ec40d0cce3cd473c40bb98860a2c62240ab852e2fe2020c131065d00d622786791d0a0dd434c402f99ee320a00ec02f0a0a00740e5402f8a0a00740cc86c7029e00bc05d80070a0621b443888f9138226840ac804101aa26e44da84a1006a26fc37a80bc806b001c05d8505003a01044dc88f902b203544da84ef0332005401a816705f626cc78a8156805f001c4e089bd003a001c47c874f0fba0d34438886d017614140cc84dd0d8e26840208a690d4a26e4094802f015612840ff80d2817b03ac03f40418262194200ecd910082001c4d081690a06053c02080070176392c4df86a3028226e4250844f02b200542ab8a670de226f44db801d136a059c0a240bb800e02be00a898e803b007423a83c68083053c2828587000e00544c780410a0a26840578225099e396c4db800709ba00bc534834d0fba3cec69c89b3137219e471140af800e27044d086a5002a263c0a785030a0a26fc0a089b9089e1284249803505f608940b184bf1e321fec0d940358d4a137401a4041800e26f42828d91044a268425f815d015e001c00a898f09ba00bc534834d0fba010469c849503e626e2057cd9100ed02ae4df814d136a1afc20683208083141c020403f802a00fa051c0f5027d023600a80048113005417c407f802a0bba03bc01505e501be35485e480cf00541d3405d802a363202ac23d002b01540058015127d015600580150111011e24b893c802b011c7088014808f011c003801505d224cc00a804705d2002c02e846f00ce011c00380550f2a25147b8892a80ab01540234067829e1c4202ec05d011a0c6c003879b14d634e449e405d800e053c1888225056e054c13780550f2a1e6c3c58a6b1a7228cc17f905680ab001c18d82ff1289011e49a8055002a011c4a78e031c222702023c0150cf6011c005887110da06ba023c047002a0bb40734047802a392c4e0804700ab005417489a0808f1374023849b0a161f741a687db0f160054176897b02b21a940b8811b029e0c4415b826f059a00644b3821f1ef9011e00a82e91366268425380150cf6140c26e800b02b208940a7831107720d640338699097e132c0af8f5d056e02ec09a8375053a01fc02a80a502e20d343ee8d391371010679080bc80570c0402340158056001c00a8942805726fc00ac02b002a02aa015c007002a002c4dd4015802a00ac14f802b1382005602e801500820c04329406d8786015a035c0071265005649a806b05ce25ec037805d002a23e44a78189015e19741a68e2900d901ae03589a080df099c00a405d8e06017400a406b9c7e098400ac01501560054005808880cb0c0418d80478f2a0e146ae8751095a12ac7b7401f800e250a00ac0151286001c4df4015802a006611189bc802b007c06b869f0056002c37e8205008e028c035800b00561bf417a82791c360c147c58ffd1f52076c369902700de3e5c1368249018e379c2a48301049600541c0867100ee019400c40a38192028c50b4047801600ac06b801f0dfa081434f8007134203444dc401f81ae1a7c26d802b0016007c00382ff0dfa059410288ed127a125c1e38939008e147c36e88011275011e26d8833106e177453582b30a0e19741038936803f035c26d8ecf129e035c015800b0dfa24d4102869f09b613d40ac81bb10d6011c4dc8695092a129c2268d390b060f1c7c880c513661f6c3ee87df0cc2197c22c84130f2617743d7836b1bf216bc00f40d780560a7c01589c081a30b9c051c0a312f503261738a0c818b341c7de40bd936a02f44d9406f83263262015c02b00de030e00380ab801624fa015c613005608dc17a402b80de00ac12f822305ce001c4998007125623b417e8758805702ac01540c18bda24e2055c00b04be072a051c4d70b9e3fdc69c406f801601bc4dd409580160642037c06f046e2682037c613137e066c06084f509b621ac438886d126a259c4de894f02b201bc4dc844d092e1a1c69c83c70cba198432f87db0fba1f7c762834d0bba1ebc70a8ef50b5e116404a80ab1366129c34c859f16de028a055c4130b12035c1b5406f82b221b44388681015601bc4db84a10626186c7d3904b0a7e01b63ee806c8183002c0a783150b16095c0cc82c50f3d02f63a7850911f210046c389b680df136c037857d1e6d01be20084db0936141c1a883c70fbe26d43d7806e81571a046d540a3862e023e3388e6a80df1284717867280db3ef424d89b280d70b9c499402b82020bd200fc09501ad007627181f4802f0004659400b8dd2007400582d701a1002e00e8007138200742828005094a002c34b865d040a13e400b801d0056001c035806d137e253c4dc89b50d3e) (q (ReplayFast.packedGroup 6 0xe404ec0b701de0272052c56306fa36940cd81fd08922d441f1802d17ca03c405b405f806e187c00481cb199e00840e08155012602941df814100be03fc05b802d00722d4466481fd0ac6032a07fc0090396333c01081c102aa024c2d88cd30aa6009639087251afe1ff410580250bb1017e07780f701e62d445f281fd00be3e0a01bc0090396333c0e08155012616c401b820880430efc1d083ab004100de6698553077e1dc43bb87a50ffa175c6cb8036813b06646214037874200861d48cc904e60502004c2970512002401080ff006e070467c403781b6072c2878289052e002c0ab8b63026e2fb404e81151a1a00dc31181df1a22092c676413785120a5c09b81df049233b20abc1cb02ae143a07fc02101b600240e080ff02a90096162802482af07ac09b40ff852e0a240e5850f001603fc077809c81ff03fc0d9801881ff04dc15f88f8813b066464040218386002614b8289077e055c02481c917da059c143808900fe1ab4080850f043a008467c86cd013a0b7c004824500ae042c26983b51a22342c5b180ff1a19008636a8ddf09e200820abc289052e036c11081011a1d04d609a829705122c7209acb11051a2c0206dc16301b50406098816481bf2c841488b04805f00bc64840db974e0a345d540d993ee007c50040d788a605a205fcc8f01ae31da05ecca919120a5c62540b98172305c671829919b102e605c8c35052e30a205cc29505363462057c1570da101360228ed900990206005816f003e02041098a4f07f6294a040c00b015e02041fe8a4c815f104c2008a4a8103002c528801f156501be040805500dd023e005891b003e248a040c26303860004117806f8386011400080bb00570b6403f402799fa347410f8bc2803f030c003804500de0a7c0158027057e007c00c82651259007e061801f02b60bf4003834311d901be708806e80f7001c476406f803e0b1403b402780de030c00f82c5000e011476784470056135426b84d907e20afc03b8015025e24f449c892d094211bc33c8191020207540138f1880df007c162807e80d718ec0b84065857e1a3a029c0890361011e69c876100a5009635c8076803f01ac00f80c3000e011c012806509ae377419c894480cb001c49e4025800e24f404480c3000e011469c87e71b5e4044095892c803f01ac005801f000e24fa00fc00700ca25146ee801f000e00540378da11d6a0c2400c85ff004a04bc0c240258942009434c84ef0b0602f449c406f800e1ae4044812f001625142a281fb0cba061c37e4053a022011602280ae809700546b181e90d29011600a8007126100ee0058224803706bc0b08188801f046404481c7001e13cc00a826302e5003e00d804b008a003c0c6843901bd003e0078007005300744dd400f84ce00a400d805300960684742800f003201bc49f81a1127a00ec03d86b10fb61ef4279862b0b920f441c989371ef624ea03dc27b128901be01d88050ea201bc50c8a37145e147c81b8203141d01be4068a6b100a1ef43588a33145a2884302850709523dea01dc03b145e0ff4511403b8826100450f400f84ce00a400d8053008a004c00781a3086a051c102803b071615ac2cc85a702ee023c0dd401b84ce00a400d81c7086a00540f68081036900a603d86fc8037006c2798029032202fc1e884cf01b500a600d800b09e6068c014806f073a02e41e8406f8302083a014c56b04c606da00dc01b017203640af900500de06fa00dc2671b02156437e80290cf208c4277806f003600546cc401b803606e478c406f802a07b2014c1a31b02099c2ac86fd0cf22d6411884ef089e15c42818135005207140ae812300de05f429d839b02f5083e2c3807e840f18fc8434205899a12f40258053079507fe69c86631f5507ee83085448137086404d410b8432042a0b9c21902e5042610c8f2880f3042403c406d843201b20fcc2191cdd061e0c3807883c708640f14021843200820a3c14700f106ae10c81aa83eb086429541f384322a3a0e4c2190391015e10c805683db086471c41e98432414a0f0c2191e01076e10c8eb683b3086479341d784323c0a0e9c21916d5073610c8d70839708ec03c41c7846a01e20e1c23900f107061148078837f083c03c41b9837201e20ddc219038106de10c81c2836b08640df41b384d601e20d8c26100f106be10c821681130864044407f843201fa0cdc26900f106462f88078817f02fc03c409b9cde019c00884ef013505f60be86988217042c6fa418f965e2f345d8845b179d05ce6b88f271e5205ca0aac155198233141468cc2831707947a441138b8605d2084c11302110626089818a830f044c1084135822604d20c2c1130f0106060898e5282ff044c408417d82261b020bdc1131ced05e608986aa82ef044c2ef41758226151a014c113005105ce11587b28077044c01d4139827204f4028836482e3002c36586fc82df1bbc5548ab307fa2af2055c0ab02de0a5438c416f991e0a6c62240bb82de05fc05d416f97fe30041448bf8815702ac606416d8dfa189a0b4c16716062c7c1488b1682cf059c3738b0e82cf0a2414b8b1a82cb08ec044416382c62f241488bba82c70a2414b8bbe82af074c09e415582aa34041448cf882ab0a5c1488cf481ab190467040d381aa07840f280d282a7054c0aa8d05052634820aac1530532) (ReplayFast.packedGroup 6 0x6c400b801d0006006c0cb80370075006e02281ad0045000e019800b1376005c1338613003606c413281f300963cf43258003082a26ca011cb3b03de313200ec03304ca259a00bc2670066184c00581b104ca191c31f86350c92008c0138243003a005a013c01b004e00e4016824100560ad201cc00b003b00740ca4027847e0924013402d8276000412980f517c1009e005807f003a0b140ca813b0002094c384816b01462f82011c265002a06c40fa86490c6a18fc022800b04ce06b4013824900fe1494011402784ca00540d881f50c8e034a006c033008a002c13381b104ca003401b8027011201fc356830b0a4a090c124825101ca0b9400e81ad01aa0da40859083051e406c27986470daa15842cb804c803b007453b40038116073c00140278362003413282670066005401380cf0c26006c00580890072032450c90331425009e01b8e26801b099c01986130036011400a800b0362099400685ff0c62091412582510c6e18e430a8635004e06b4016803d01e6021402d81cd03c601540c7403d99ca031c0f181bc805b2fdc5f38beb043e01545c34027801629dc51d86e114e5008e024805c801b06c4022826504ce00cc3098027001a008c02081ad0036014c37a802d0cba016403f80490d5a2e446f280b1015a284a016c1b1008a099413380330c26009c0068023008206b400582670362065401680490d9e00f2020c045001629dc53e8a75092e010437a8a7b0cc61d2a020c01b0082002c53b801b008a172403185e701b21994538406394ee07fc53d4041801629dc26b80450c9a168c53787f90fba0d340208a008047003401382670066184c00d8045001606c413283f10c96065462a81ad14ee29d401180d8801b06c4044800d00fd016613380588037006c4924027802a06c413281bb0a6e01540ec81f30356078c0e681e9008a002c1338027047e08b40a981971916321c62d8087168501760ca803d8baa2e446278c511896090c11f8bd7007a30fa02dcc5500b3002c0ca4049802a002c044807f032a420c3568ae90bce026c0378c4e807313cc0b9864b009100ce02280330362099404486f500960192019c033049209347268265003e03aa019c00704ce06c4132800b00fe149406c402786d2009c019805d04a900ce02d806306d200cc1b3806d0072087c06e8ceb0f561c7c1248be901e201640394039975e2ed40f88015008a07cc0d581bb036a2f245c6853700260a4c041824917761e841258b83050a35fc5e382c5007101b602d808700c70da4031821f00da33ea031c36900da2f0202dc36919fe2f140cf804500ba01b412a8d1706ce153c0318d211ac6075c0ee81f1185633bc02d819d0ec602a43d1812d01f5018e0368d170a9e011400a865d00c606ac0dd81b51856054c29b801301060a143d082c51b3635fc0ce8cef0492092c5f780391a3d018e1b381dd03e233bc2ba859106ce1fc43f987a30e3a018c05880748037006c00581990d8e026400f88f88037029c046800b00f6243c00d8e031231023600586d7011a2452036c01503da071a030ccc71602008202fc05f018a1014517405f818a2452018c1a7006101360d4865702e901266cc810903b20f3200ec01d140100e62da8097041900de0b0807e806315e4089402d832a314a00dc923003a243a004c07f00420a34004800b00621b1c0058199022e002c0cc8089077e0a1c09e86ad00120084146803102c21c5c2788577005a059c00d8037028a0414662824505a6355405040378a2616ea00dc3bf073604c4146812f028a0f340828cc500a20b4c00d40318326314a016c3bf02ce0a1c024808903a601fc09e8e690d5a01b43394021801200840168111188500b60048c43004b002c0cc4021805a0024012814116a200841df8287011201fc35680310202026c6678bb301b6090c11f824517ca32ec01e8cd08063002c84180db01ee02cc48a8911081a0ea448b8207199d00b60048021005a04045d9810d188500b6004802502822d441338263048a0404016821519a2188c667402d83ca08fc65d402580122d440128be5050e0efc010802d01b603c401b80310202333c01c86490c961a5201cc13f016617444884031806e0a1c1df8021005a0094004803101120e845a88be501b603c4048800b09e6040403f81d117660b8416f823f048a07741d785251976334482f8099011e013405a40378012045c621402d821e15dc0fc40258042090c08380250092076a012c1011765008601081c301b5008600481cb199e07040aa8021199a009466886210032072c6678cd3005a0504018c64b0c4d00b6049855307523d5c77687f6804b009431b8626804b00246698021199a072c6678553004a00b41288be4805b00c41258cba804b00240108ccd0382055404981cb199e002c312814119aa00941d083ab01da33245f28f590ee21c6c01680e7188500b61af837f16a207bc8174025801600240e581c102aa00846668ccf0c4a050401680930b62334c2a98025006d00b6667802d00722d44664811504960dfc65d844903ce15d41f181f717c900de049809c8043072c0e081550012333c669800b077e059c01080370c3e017c0308cd101fe0292030c61f012616c47a78cd50ee21ddc1f287a50ffa365c664856306fa1a446be8cbb03162d440fe806101a1029604980a51992))) (q (q (ReplayFast.packedGroup 5 0x24008801d811204aa008c00d00121a443468039002204aa009c045001606640554011801601fc1688d3b002a00dc0918138801b00241c8868d008a00e41df80090b361a4401680150016004400684bd0d9a196c03b808902da01e407440118d1a00e4005819300420112004c6910d1a005400480770d9a0074008811f0b59004601c868d0012007403b8691005a011400a80110066004a008c03100721a340048027003a01dc36186cd00fe072c016801500220464022800b032a2be4574829715e100467ce853d0b52150434880d1006a0dd41bb80110e16069401e40318d1a002400e802d0d2201dc00a85030025009e022801501ad004e09c813d0026115474280350ab5007601680390d1a1a4400480770dda006403f8045002a002c1df8453002e007428180c91c0a16a4835837506ee02e402f81470181007601c868d006d005e0a7803680131a443468039005a002c02086fd0d9a1b0c004801705a2007424787ac803b005c168801d09161eb200ec0170af204bc01f831f02e9005e2bc8015025e01141df81690cb600cc01881750b7e0b5402440099bde0022006c1490b59002600580410dfa04a436186cd003201ac348868d0072011400b804d00120064094804d008a0b6416d800d003a009c14b8fd8803b00dc00a80670039009e00a8045029a0a64013814a801b0054022800d19ce0a6460c8027824616b200ec1a500ae3a12006c045052e340c006821b003a0434013404d808a04d416c80e3009a2c2c14b8b26809b1314260804d161a188c0a1810f0019013614b821d1629005e01c868d0d220104035800b0dfa005c36186cd0252013416c8369001a0434387404d808a0efc00a8dbb00930b9409085ac802f04a416882d300920da400b800d021a0002024c04500660022020c02d0d1a04bc03e403d879a0e2424683551e1100ee01d89f9143a3d5450b403b808a056401d8a491a72353c700403b808a3b641634039838e00540f44033826a00ca011c015012a0322010c0bf0046314c1448135004100de022800b032602aa019c0df163100b60198311005900ce00a802d0a6e39340a78249056e17ac7328284805b005400580450ac215940c980ab027a158c0168e85011100b60168015001601142b085650326167c055813d0c8e158c2b081190ce6112a016c015001601142b085650326167c055813d0c8e158c05e80810d223a1408e86fd097a3eda013ccb1052e313a011c297051a018200ecbb7043a2f4200dca77000e281200bc045002a33743648d2102a20a4468282d90246367c1b4400d83a2000e1328267000606c40448e950115000e006800b04ce) (ReplayFast.packedGroup 4 0x4bc0008045027a15dc22784a11d0a19e427880510d263c6c00186d5023a05fc7028178802311a42328f1b026500260128001008a005400484a1027a004405580138096071a008c015027a009400080451ac6346a004c02500021a5c6b180058d8e000402280150016004462a8c911a36007c14081eb00862d3a001c02915d1000600b812b002e071c00280010012002c00181190dfa065c0098eb50496027c00fc0f9003e259a00bc0010111004e0008076800b053c00080771b9609247b24001800a0004003c00b002d000606186c90002008400a8457027a2bf400381c7008a0afc009819b1259008600380050a061b24004814f0d3224f42428200800b00840158015005e001c0008129002a1bb4002802d138100be37680c8805b2684701894e805700040948a0d0016286436480090dda36ac01d4001800201fc0158069004a0002015c0010016064a000c00100fd009e2bf8021800e0082000c00105a60332000c001004d00a657c829115dd009e01386cb0d9201146588c4f05360a446058c7f0056175400a8db2804f1b2c3648c8d196200540228299051a302c63f804f0e09008600f892a802f00a449a4011832600ba006c045057e26844e08f73129d002632386910d1a00e400680110012049400a8139002d002600e80088023)) (q (ReplayFast.packedGroup 3 0x540058193000604f40138c0e8007000c00680090009003600280010016064c2508045002a0044742801c8013002c0c98001002a0a9c0278123190600240f0812a801300040228cb9051a3242002c46f0039000e001800b000a04140c98dcb01f9001600480010026011400a80bb027a01c40028076801300040098003008a00540058009029e1b1c383807f00ee0ac40d98071003204f401186d1024e060c08180e1020e034c61b801b0802280a004c0010026011400a80af0002004c022800905a20a9468d40098002005433a826f0002004c648801f000a0032001c001008a0094004807f00ee072c0e38d1b002a) (ReplayFast.packedGroup 2 0x3000200542c28001000a001c0388076800f37bc0014005800e002c00a813d000a00046078199000603240228eb1127e24f449b855d1cae1b140078938800f001c00280150006032409e8001008a1cb46174007800e000a002c00b008a15fc00a8003019224fc49e8047125a046c001c001008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23696 : (runProg 6 (evenMask 217) (s23696,get4 s23696 0) p23696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h30 h64 h76 h78 h87 h88 h91 h92 h94 h96 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z5078 u78 78) u96 96),Z1042,Z1042⟩,⟨Z2057,(R (R Z7178 u16 16) u92 92),Z2057,Z2057⟩,Z2789⟩,⟨⟨Z186,(R (R Z4103 u12 12) u76 76),Z186,Z186⟩,⟨(R u91 Z1292 91),Z5414,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2223 43),(R Z7351 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u88 Z382 88),(R (R Z4745 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1582,Z6308,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7595 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3318⟩,⟨⟨Z750,(R (R Z4959 u12 12) u76 76),Z750,Z750⟩,⟨Z1877,(R Z6885 u16 16),Z1877,Z1877⟩,(R u113 Z2617 113),Z3559⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5159 u78 78),Z1114,Z1114⟩,⟨Z2078,(R Z7238 u92 92),Z2078,Z2078⟩,Z2841⟩,⟨⟨(R u65 Z239 65),(R Z4188 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1340 94),Z5741,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7381 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z437 65),(R Z4860 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6564 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z7764 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z6928 u16 16),Z1943,Z1943⟩,(R u124 Z2669 124),Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5245,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2094,(R Z7294 u16 16),Z2094,Z2094⟩,(R u88 Z2881 88)⟩,⟨⟨Z292,Z4464,Z292,Z292⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R Z5788 u96 96),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u109 Z2319 109),Z7412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4917 u12 12) u76 76) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1774,(R Z6768 u16 16),Z1774,Z1774⟩,(R u113 Z2515 113),Z3452⟩,⟨⟨Z931,(R (R (R Z5020 u12 12) u76 76) u96 96),Z931,Z931⟩,⟨Z1986,(R Z6994 u92 92),Z1986,Z1986⟩,(R u113 Z2719 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4072 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5308,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2180,(R Z7316 u16 16),Z2180,Z2180⟩,Z2963⟩,⟨⟨Z335,Z4648,Z335,Z335⟩,⟨(R u94 Z1501 94),Z6088,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2336 45),(R (R Z7452 u64 64) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3237⟩,⟨⟨(R u109 Z660 109),(R (R Z4937 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1849,Z6833,Z1849,Z1849⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨Z992,(R (R Z5041 u12 12) u76 76),Z992,Z992⟩,⟨Z2022,(R Z7064 u16 16),Z2022,Z2022⟩,Z2769,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1065 u23 23),(R Z5094 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2061,(R Z7183 u16 16),Z2061,Z2061⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z191 u76 76),(R (R Z4116 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1309,Z5495,Z1309,Z1309⟩,⟨(R u107 Z2232 107),(R (R Z7356 u16 16) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z390,(R (R Z4750 u12 12) u76 76),Z390,Z390⟩,⟨(R u91 Z1611 91),Z6328,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R Z2457 u16 16),(R (R Z7696 u64 64) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3322⟩,⟨⟨Z775,(R (R Z4964 u12 12) u76 76),Z775,Z775⟩,⟨Z1885,(R Z6901 u16 16),Z1885,Z1885⟩,Z2647,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 (R u88 Z1123 88) 94),(R Z5168 u78 78),(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2082,(R Z7251 u92 92),Z2082,Z2082⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z251,Z4220,Z251,Z251⟩,⟨(R u94 Z1351 94),(R Z5756 u96 96),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 Z2299 45),(R Z7386 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z459,Z4903,Z459,Z459⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R Z7814 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5006 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,(R Z6936 u92 92),Z1959,Z1959⟩,Z2677,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5271 u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2100,(R Z7300 u16 16),Z2100,Z2100⟩,(R u88 Z2885 88)⟩,⟨⟨(R Z297 u78 78),Z4548,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1489 u30 30),Z5855,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),Z7437,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u107 Z551 107),(R (R Z4922 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1780,(R Z6774 u16 16),Z1780,Z1780⟩,Z2522,Z3458⟩,⟨⟨Z936,(R (R Z5024 u12 12) u76 76),Z936,Z936⟩,⟨Z1990,(R Z6999 u92 92),Z1990,Z1990⟩,Z2734,Z3707⟩⟩,⟨⟨⟨Z141,(R (R Z4080 u12 12) u76 76),Z141,Z141⟩,⟨(R u88 Z1239 88),Z5345,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2201,(R Z7325 u16 16),Z2201,Z2201⟩,Z2971⟩,⟨⟨(R u87 Z345 87),Z4716,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 Z1552 94),(R Z6236 u16 16),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2356 109),(R Z7488 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3262 u123 123)⟩,⟨⟨Z676,(R (R Z4944 u12 12) u76 76),Z676,Z676⟩,⟨Z1856,(R (R Z6847 u64 64) u92 92),Z1856,Z1856⟩,(R u113 Z2554 113),Z3505⟩,⟨⟨Z999,(R (R Z5046 u12 12) u76 76),Z999,Z999⟩,⟨Z2044,(R Z7097 u92 92),Z2044,Z2044⟩,Z2775,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5147 u78 78),Z1077,Z1077⟩,⟨Z2065,Z7189,Z2065,Z2065⟩,Z2821⟩,⟨⟨(R u1 Z195 1),(R (R Z4120 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,Z5631,Z1316,Z1316⟩,⟨(R u107 Z2239 107),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u88 Z396 88),(R Z4760 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6344,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2478,Z7730,Z2478,Z2478⟩,Z3327⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4982 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1889,(R Z6917 u16 16),Z1889,Z1889⟩,(R Z2652 u60 60),Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1129 94),(R Z5181 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2086,(R Z7271 u64 64),Z2086,Z2086⟩,(R u88 Z2870 88)⟩,⟨⟨Z263,Z4246,Z263,Z263⟩,⟨(R u91 Z1397 91),(R Z5767 u96 96),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 Z2310 45),(R Z7393 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z478,(R (R (R Z4908 u12 12) u76 76) u78 78),Z478,Z478⟩,⟨Z1754,(R Z6732 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z7839 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3393⟩,⟨⟨Z905,(R (R Z5011 u12 12) u76 76),Z905,Z905⟩,⟨Z1967,(R Z6958 u64 64),Z1967,Z1967⟩,(R u49 Z2688 49),Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5293,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7304 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z309,(R Z4584 u96 96),Z309,Z309⟩,⟨(R u94 Z1493 94),Z5862,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u109 Z2327 109),Z7441,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4928 u12 12) u76 76),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u43 Z1789 43),Z6782,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2526 49),Z3465⟩,⟨⟨(R Z960 u27 27),(R (R Z5030 u12 12) u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1994,Z7032,Z1994,Z1994⟩,Z2750,Z3713⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4084 u12 12) u76 76) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1275 u27 27),(R Z5374 u96 96),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2205,(R Z7329 u16 16),Z2205,Z2205⟩,(R u124 Z2976 124)⟩,⟨⟨Z354,(R (R Z4735 u12 12) u76 76),Z354,Z354⟩,⟨(R (R u94 Z1567 94) u96 96),(R (R Z6256 u16 16) u92 92),(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,⟨(R u109 Z2361 109),(R (R Z7530 u64 64) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4948 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1863,Z6867,Z1863,Z1863⟩,(R u113 Z2558 113),Z3521⟩,⟨⟨(R u88 Z1016 88),(R (R Z5052 u12 12) u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2049,Z7159,Z2049,Z2049⟩,Z2780,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5152 u78 78) u96 96),Z1095,Z1095⟩,⟨Z2069,Z7198,Z2069,Z2069⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z221 65),(R Z4168 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,(R Z5715 u96 96),Z1323,Z1323⟩,⟨(R u43 Z2244 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨Z401,(R Z4774 u96 96),Z401,Z401⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6496 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R Z7757 u92 92),Z2483,Z2483⟩,Z3352⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R Z4986 u12 12) u76 76),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u109 Z1918 109),(R (R Z6922 u16 16) u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u124 Z2662 124),Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u88 Z1135 88) 94),(R Z5188 u78 78),(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨Z2090,Z7288,Z2090,Z2090⟩,(R u88 Z2876 88)⟩,⟨⟨Z277,Z4308,Z277,Z277⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5773 u96 96),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u109 Z2314 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1769,(R Z6763 u64 64),Z1769,Z1769⟩,(R u113 Z2509 113),Z3412⟩,⟨⟨Z920,(R (R (R Z5015 u12 12) u76 76) u96 96),Z920,Z920⟩,⟨Z1976,(R Z6970 u64 64),Z1976,Z1976⟩,(R u113 Z2712 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4054 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1194 87),Z5301,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,(R Z7309 u16 16),Z2175,Z2175⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,Z4624,Z328,Z328⟩,⟨(R u94 Z1497 94),Z6006,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2331 45),(R Z7447 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z628 45),(R (R Z4932 u12 12) u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1819 107),Z6800,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2530 49),Z3491⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5036 u12 12) u76 76),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2017,(R Z7054 u16 16),Z2017,Z2017⟩,Z2759,Z3756⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4098 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u91 Z1281 91),(R Z5378 u96 96),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2213 43),(R Z7346 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4741 u12 12) u76 76) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R Z6288 u16 16),(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7586,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3304⟩,⟨⟨(R Z746 u16 16),(R (R Z4955 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1870,Z6871,Z1870,Z1870⟩,(R u113 Z2602 113),Z3531⟩,⟨⟨(R u88 Z1028 88),(R (R Z5063 u78 78) u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2053,(R Z7173 u16 16),Z2053,Z2053⟩,Z2784,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1050,(R Z5081 u78 78),Z1050,Z1050⟩,⟨Z2058,(R Z7180 u16 16),Z2058,Z2058⟩,Z2792⟩,⟨⟨(R Z188 u76 76),(R (R Z4104 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u91 Z1293 91),Z5417,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2224 43),(R (R Z7352 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2989⟩,⟨⟨(R u88 Z385 88),(R (R Z4746 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1588,(R Z6310 u92 92),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7628,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3319⟩,⟨⟨Z772,(R (R Z4960 u12 12) u76 76),Z772,Z772⟩,⟨Z1879,(R Z6891 u92 92),Z1879,Z1879⟩,Z2628,Z3560⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5160 u78 78),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2079,Z7244,Z2079,Z2079⟩,Z2843⟩,⟨⟨Z244,Z4196,Z244,Z244⟩,⟨Z1342,Z5742,Z1342,Z1342⟩,⟨(R u107 Z2273 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z440 65),(R Z4863 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6626 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z7768 u64 64) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5003 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1947,(R Z6929 u16 16),Z1947,Z1947⟩,(R u124 Z2671 124),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5261,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2095,(R Z7296 u16 16),Z2095,Z2095⟩,(R u88 Z2882 88)⟩,⟨⟨(R Z294 u78 78),Z4524,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5830,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u109 Z2320 109),(R Z7413 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u94 Z3188 94)⟩,⟨⟨Z512,(R (R (R Z4919 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨Z1775,(R (R Z6769 u16 16) u92 92),Z1775,Z1775⟩,(R u113 Z2516 113),Z3454⟩,⟨⟨Z932,(R (R Z5021 u12 12) u76 76),Z932,Z932⟩,⟨Z1987,(R Z6996 u92 92),Z1987,Z1987⟩,(R u113 Z2720 113),Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4077 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z5316,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2195,(R Z7318 u16 16),Z2195,Z2195⟩,Z2965⟩,⟨⟨(R u87 Z336 87),Z4676,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1503,(R Z6098 u64 64),Z1503,Z1503⟩,⟨(R u45 Z2337 45),Z7477,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3239⟩,⟨⟨(R u109 Z663 109),(R (R Z4939 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1850,Z6837,Z1850,Z1850⟩,(R u113 Z2551 113),Z3500⟩,⟨⟨Z993,(R (R Z5042 u12 12) u76 76),Z993,Z993⟩,⟨Z2032,(R Z7066 u16 16),Z2032,Z2032⟩,Z2770,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1067,(R Z5098 u78 78),Z1067,Z1067⟩,⟨Z2062,(R Z7184 u16 16),Z2062,Z2062⟩,Z2815⟩,⟨⟨(R Z192 u76 76),(R (R Z4117 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1310,Z5498,Z1310,Z1310⟩,⟨(R u107 Z2234 107),(R (R Z7357 u16 16) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u88 Z391 88),(R Z4751 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u87 Z1612 87),Z6336,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7716,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3324⟩,⟨⟨Z776,(R (R Z4965 u12 12) u76 76),Z776,Z776⟩,⟨Z1886,Z6902,Z1886,Z1886⟩,(R Z2649 u60 60),Z3589⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u88 Z1125 88),(R Z5170 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2083,(R Z7253 u92 92),Z2083,Z2083⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z258,Z4224,Z258,Z258⟩,⟨(R u94 Z1352 94),(R Z5757 u96 96),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2300 45),(R Z7388 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z466,(R (R (R Z4904 u12 12) u76 76) u78 78),Z466,Z466⟩,⟨Z1731,(R Z6721 u92 92),Z1731,Z1731⟩,⟨(R u49 Z2499 49),(R Z7829 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3388⟩,⟨⟨Z883,(R (R Z5007 u12 12) u76 76),Z883,Z883⟩,⟨Z1962,Z6944,Z1962,Z1962⟩,Z2681,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5278,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2101,(R Z7301 u16 16),Z2101,Z2101⟩,(R u88 Z2886 88)⟩,⟨⟨(R Z298 u78 78),Z4552,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1490 u30 30),Z5856,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2324 109),Z7438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4924 u12 12) u76 76),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1781,(R Z6775 u16 16),Z1781,Z1781⟩,(R u49 Z2523 49),Z3460⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5025 u12 12) u76 76),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1991,Z7016,Z1991,Z1991⟩,Z2745,Z3708⟩⟩,⟨⟨⟨Z147,(R (R (R Z4081 u12 12) u76 76) u96 96),Z147,Z147⟩,⟨(R u88 Z1243 88),Z5351,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2202,(R Z7326 u16 16),Z2202,Z2202⟩,(R Z2972 u60 60)⟩,⟨⟨(R u87 Z346 87),Z4732,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 Z1554 94),(R Z6242 u16 16),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2357 109),(R Z7491 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4945 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,(R u113 Z2555 113),Z3506⟩,⟨⟨Z1003,(R (R Z5047 u12 12) u76 76),Z1003,Z1003⟩,⟨Z2046,(R Z7106 u64 64),Z2046,Z2046⟩,Z2777,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1082 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2066,Z7191,Z2066,Z2066⟩,(R u87 Z2822 87)⟩,⟨⟨(R u1 Z200 1),(R Z4124 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,Z5638,Z1317,Z1317⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7370 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨Z397,(R Z4761 u78 78),Z397,Z397⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6436,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2479,(R Z7732 u64 64),Z2479,Z2479⟩,Z3328⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z4983 u12 12) u76 76),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1890,(R Z6918 u16 16),Z1890,Z1890⟩,(R Z2653 u60 60),Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1130 94),(R Z5182 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2087,(R Z7277 u64 64),Z2087,Z2087⟩,Z2871⟩,⟨⟨Z267,Z4248,Z267,Z267⟩,⟨(R u91 Z1400 91),(R Z5769 u96 96),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2311 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4910 u12 12) u76 76) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1755,Z6742,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z7841 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3394⟩,⟨⟨Z906,(R (R (R Z5012 u12 12) u76 76) u96 96),Z906,Z906⟩,⟨Z1968,Z6960,Z1968,Z1968⟩,(R u49 Z2693 49),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),Z5294,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2908 49)⟩,⟨⟨Z318,Z4592,Z318,Z318⟩,⟨(R u94 Z1494 94),Z5864,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u109 Z2328 109),Z7442,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u94 Z3204 94)⟩,⟨⟨Z618,(R (R Z4929 u12 12) u76 76),Z618,Z618⟩,⟨(R u43 Z1792 43),(R Z6783 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2527 49),Z3467⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z5031 u12 12) u76 76),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1995,(R Z7033 u64 64),Z1995,Z1995⟩,Z2754,Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4088 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1276 u27 27),(R Z5375 u96 96),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2206,(R Z7330 u16 16),Z2206,Z2206⟩,Z2978⟩,⟨⟨Z357,(R (R Z4736 u12 12) u76 76),Z357,Z357⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R Z6266 u16 16),(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u109 Z2363 109),(R Z7556 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z696 u30 30),(R (R Z4950 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1864,(R Z6868 u64 64),Z1864,Z1864⟩,(R u49 Z2576 49),Z3522⟩,⟨⟨(R u88 Z1021 88),(R (R Z5053 u12 12) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2050,Z7160,Z2050,Z2050⟩,Z2781,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5155 u78 78) u96 96),Z1101,Z1101⟩,⟨Z2072,Z7200,Z2072,Z2072⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z225 65),(R Z4172 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1327,(R Z5716 u96 96),Z1327,Z1327⟩,⟨(R u43 Z2247 43),(R Z7377 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z406,Z4779,Z406,Z406⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6526,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2484,(R (R Z7758 u64 64) u92 92),Z2484,Z2484⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),(R Z6925 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u124 Z2663 124),Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3898 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u88 Z1136 88) 94),(R Z5198 u96 96),(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨Z2091,(R Z7289 u64 64),Z2091,Z2091⟩,Z2877⟩,⟨⟨Z283,Z4344,Z283,Z283⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5778 u96 96),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u109 Z2315 109),Z7400,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1770,(R Z6764 u16 16),Z1770,Z1770⟩,(R u113 Z2511 113),Z3417⟩,⟨⟨Z926,(R (R (R Z5016 u12 12) u76 76) u96 96),Z926,Z926⟩,⟨Z1979,(R Z6982 u92 92),Z1979,Z1979⟩,(R u113 Z2713 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4055 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1200 87),Z5302,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2176,(R (R Z7310 u16 16) u92 92),Z2176,Z2176⟩,(R Z2942 u123 123)⟩,⟨⟨(R u87 Z329 87),Z4628,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u94 Z1498 94),Z6008,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2332 45),(R Z7448 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z4933 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1828 107),(R Z6805 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5037 u12 12) u76 76),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2018,(R Z7055 u16 16),Z2018,Z2018⟩,Z2762,Z3758⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4100 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u91 Z1283 91),(R Z5380 u96 96),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2214 43),(R Z7347 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2985 124)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4742 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1572,(R (R Z6291 u16 16) u64 64),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7590 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4956 u12 12) u76 76) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1873,Z6872,Z1873,Z1873⟩,(R u113 Z2604 113),Z3553⟩,⟨⟨Z1031,(R Z5065 u78 78),Z1031,Z1031⟩,⟨Z2054,(R Z7174 u16 16),Z2054,Z2054⟩,Z2785,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1063 u23 23),(R Z5083 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2059,(R Z7181 u16 16),Z2059,Z2059⟩,Z2795⟩,⟨⟨(R Z189 u76 76),(R (R Z4108 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1305,Z5435,Z1305,Z1305⟩,⟨(R u107 Z2228 107),(R (R Z7354 u16 16) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2991⟩,⟨⟨(R u88 Z387 88),(R (R Z4747 u12 12) u76 76),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6312 u92 92),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2435,(R Z7693 u92 92),Z2435,Z2435⟩,Z3320⟩,⟨⟨Z773,(R (R Z4961 u12 12) u76 76),Z773,Z773⟩,⟨Z1880,Z6897,Z1880,Z1880⟩,Z2635,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5163 u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2080,Z7246,Z2080,Z2080⟩,Z2852⟩,⟨⟨Z247,Z4210,Z247,Z247⟩,⟨Z1343,Z5749,Z1343,Z1343⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7384 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z446 65),(R Z4867 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6658,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2493 49),(R Z7802 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5004 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1950,(R Z6930 u16 16),Z1950,Z1950⟩,(R u124 Z2672 124),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5262,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2097,(R (R Z7297 u16 16) u92 92),Z2097,Z2097⟩,Z2883⟩,⟨⟨(R Z295 u78 78),Z4536,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1466,Z5845,Z1466,Z1466⟩,⟨(R u109 Z2321 109),Z7421,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u94 Z3191 94)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1778,(R Z6772 u16 16),Z1778,Z1778⟩,(R u113 Z2517 113),Z3455⟩,⟨⟨Z933,(R (R Z5022 u12 12) u76 76),Z933,Z933⟩,⟨Z1988,(R Z6997 u92 92),Z1988,Z1988⟩,(R u113 Z2726 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4078 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z5317 u96 96),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2199,(R Z7321 u16 16),Z2199,Z2199⟩,(R Z2968 u60 60)⟩,⟨⟨(R u87 Z340 87),Z4702,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1518,(R Z6230 u64 64),Z1518,Z1518⟩,⟨(R u45 Z2338 45),(R Z7478 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u109 Z664 109),(R (R Z4941 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1851,(R Z6842 u92 92),Z1851,Z1851⟩,(R u113 Z2552 113),Z3501⟩,⟨⟨Z997,(R (R Z5043 u12 12) u76 76),Z997,Z997⟩,⟨Z2041,Z7071,Z2041,Z2041⟩,Z2771,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1068 u23 23),(R (R Z5138 u78 78) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2063,(R Z7186 u16 16),Z2063,Z2063⟩,Z2816⟩,⟨⟨(R Z193 u76 76),(R (R Z4118 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1311,Z5607,Z1311,Z1311⟩,⟨(R u107 Z2235 107),(R (R Z7358 u16 16) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u88 Z393 88),(R Z4757 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u87 Z1613 87),Z6340,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7721,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3325⟩,⟨⟨Z812,(R (R Z4980 u12 12) u76 76),Z812,Z812⟩,⟨Z1887,(R Z6907 u92 92),Z1887,Z1887⟩,(R Z2650 u60 60),Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1126 94),(R Z5172 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2084,(R Z7255 u92 92),Z2084,Z2084⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z261,Z4232,Z261,Z261⟩,⟨Z1353,(R Z5764 u96 96),Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R Z7390 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z469,(R (R (R Z4905 u12 12) u76 76) u78 78),Z469,Z469⟩,⟨Z1742,Z6725,Z1742,Z1742⟩,⟨(R u49 Z2500 49),(R Z7836 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3390⟩,⟨⟨Z894,(R (R Z5008 u12 12) u76 76),Z894,Z894⟩,⟨Z1964,(R Z6945 u64 64),Z1964,Z1964⟩,(R u49 Z2682 49),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5280,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7302 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2887⟩,⟨⟨(R Z299 u78 78),(R Z4556 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1491 u30 30),Z5858,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2325 109),Z7439,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u94 Z3200 94)⟩,⟨⟨(R u107 Z556 107),(R (R Z4926 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1782,(R Z6777 u16 16),Z1782,Z1782⟩,(R u49 Z2524 49),Z3462⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5027 u12 12) u76 76),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1992,(R Z7021 u64 64),Z1992,Z1992⟩,Z2748,Z3710⟩⟩,⟨⟨⟨Z148,(R (R (R Z4082 u12 12) u76 76) u96 96),Z148,Z148⟩,⟨(R (R u88 Z1253 88) u96 96),Z5372,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2203,(R Z7327 u16 16),Z2203,Z2203⟩,(R u124 Z2973 124)⟩,⟨⟨Z348,(R (R (R Z4733 u12 12) u76 76) u78 78),Z348,Z348⟩,⟨(R u94 Z1563 94),(R Z6244 u16 16),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 Z2358 109),Z7520,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z693 u16 16),(R (R Z4946 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,(R Z6862 u64 64),Z1859,Z1859⟩,(R u113 Z2556 113),Z3517⟩,⟨⟨Z1004,(R (R Z5049 u12 12) u76 76),Z1004,Z1004⟩,⟨Z2047,Z7126,Z2047,Z2047⟩,Z2778,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1083 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2067,(R Z7192 u92 92),Z2067,Z2067⟩,(R u87 Z2823 87)⟩,⟨⟨(R u1 Z201 1),(R Z4156 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1321,Z5639,Z1321,Z1321⟩,⟨Z2242,(R Z7373 u16 16),Z2242,Z2242⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨(R u88 Z398 88),(R Z4763 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u91 Z1617 91),Z6444,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2481,(R Z7746 u92 92),Z2481,Z2481⟩,Z3337⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z4984 u12 12) u76 76),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u45 Z1892 45),(R Z6919 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2654 u60 60),Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u88 Z1132 88) 94),(R Z5183 u78 78),(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z2088,Z7281,Z2088,Z2088⟩,(R u88 Z2873 88)⟩,⟨⟨Z269,Z4252,Z269,Z269⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5770 u96 96),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 Z2312 45),(R Z7395 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z495,(R (R (R (R Z4911 u12 12) u76 76) u78 78) u96 96),Z495,Z495⟩,⟨Z1756,(R Z6748 u16 16),Z1756,Z1756⟩,(R u113 Z2507 113),Z3395⟩,⟨⟨Z907,(R (R (R Z5013 u12 12) u76 76) u96 96),Z907,Z907⟩,⟨Z1973,(R Z6961 u92 92),Z1973,Z1973⟩,(R u49 Z2694 49),Z3670⟩⟩,⟨⟨⟨Z87,(R (R (R Z4052 u12 12) u76 76) u78 78),Z87,Z87⟩,⟨(R u87 Z1190 87),Z5298,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z321 u23 23),Z4596,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u94 Z1495 94),Z5868,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨Z2329,(R Z7443 u64 64),Z2329,Z2329⟩,Z3205⟩,⟨⟨(R u45 Z622 45),(R (R Z4930 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1815 107),Z6787,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z5034 u12 12) u76 76),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1996,(R Z7037 u16 16),Z1996,Z1996⟩,Z2755,Z3735⟩⟩,⟨⟨⟨Z164,(R (R Z4092 u12 12) u76 76),Z164,Z164⟩,⟨(R Z1278 u27 27),(R Z5376 u96 96),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2210 43),(R (R Z7331 u16 16) u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2979⟩,⟨⟨Z360,(R (R Z4738 u12 12) u76 76),Z360,Z360⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z6268 u16 16),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7578 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u124 Z3301 124)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4951 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1866,Z6869,Z1866,Z1866⟩,(R u49 Z2579 49),Z3524⟩,⟨⟨(R u88 Z1022 88),(R (R Z5056 u12 12) u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2051,(R Z7162 u64 64),Z2051,Z2051⟩,Z2782,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R (R Z5156 u78 78) u96 96),Z1102,Z1102⟩,⟨Z2076,(R Z7201 u64 64),Z2076,Z2076⟩,Z2834⟩,⟨⟨(R u65 Z226 65),(R Z4176 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1338 94),Z5738,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2269 107),(R Z7378 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3105⟩,⟨⟨(R u1 Z414 1),Z4782,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z6528,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2486,(R Z7759 u92 92),Z2486,Z2486⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),(R Z6926 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u124 Z2665 124),Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3974 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1138 94),Z5206,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2092,(R Z7292 u64 64),Z2092,Z2092⟩,Z2878⟩,⟨⟨Z286,Z4356,Z286,Z286⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5779 u96 96),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u109 Z2316 109),(R Z7401 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1771,(R Z6765 u16 16),Z1771,Z1771⟩,(R u113 Z2512 113),Z3418⟩,⟨⟨Z929,(R (R (R Z5017 u12 12) u76 76) u96 96),Z929,Z929⟩,⟨Z1982,Z6988,Z1982,Z1982⟩,(R u113 Z2714 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4056 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5305,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2177,(R Z7313 u16 16),Z2177,Z2177⟩,Z2946⟩,⟨⟨(R u87 Z332 87),Z4636,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 Z1499 94),Z6044,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2333 45),(R Z7449 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z4935 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1833,(R Z6808 u92 92),Z1833,Z1833⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨Z989,(R (R Z5038 u12 12) u76 76),Z989,Z989⟩,⟨Z2020,(R Z7061 u16 16),Z2020,Z2020⟩,Z2764,Z3759⟩⟩,⟨⟨⟨Z174,(R (R Z4101 u12 12) u76 76),Z174,Z174⟩,⟨(R u91 Z1284 91),(R Z5381 u96 96),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2221 43),(R Z7348 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4743 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1575,Z6300,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7592 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z748 u16 16),(R (R Z4957 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1875,(R Z6873 u64 64),Z1875,Z1875⟩,(R u113 Z2605 113),Z3555⟩,⟨⟨(R u88 Z1034 88),(R Z5066 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2055,(R Z7175 u16 16),Z2055,Z2055⟩,Z2786,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1064 u23 23),(R Z5084 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2060,(R Z7182 u16 16),Z2060,Z2060⟩,Z2801⟩,⟨⟨Z190,(R (R Z4114 u12 12) u76 76),Z190,Z190⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨(R u107 Z2230 107),(R (R Z7355 u16 16) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2997⟩,⟨⟨(R u88 Z389 88),(R (R Z4749 u12 12) u76 76),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u91 Z1610 91),Z6326,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R Z2456 u64 64),(R Z7695 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3321⟩,⟨⟨Z774,(R (R Z4962 u12 12) u76 76),Z774,Z774⟩,⟨Z1884,(R Z6900 u64 64),Z1884,Z1884⟩,Z2641,Z3582⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5166 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2081,(R Z7249 u92 92),Z2081,Z2081⟩,(R Z2861 u64 64)⟩,⟨⟨Z249,Z4212,Z249,Z249⟩,⟨(R u94 Z1350 94),(R Z5754 u96 96),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7385 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z449 65),Z4879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6696,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7807 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5005 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1955,Z6935,Z1955,Z1955⟩,(R u124 Z2674 124),Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5267,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2099,(R Z7299 u16 16),Z2099,Z2099⟩,(R u88 Z2884 88)⟩,⟨⟨Z296,Z4540,Z296,Z296⟩,⟨Z1477,Z5853,Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z7434 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u43 Z530 43),(R (R Z4921 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1779,(R Z6773 u16 16),Z1779,Z1779⟩,(R u113 Z2521 113),Z3456⟩,⟨⟨Z934,(R (R Z5023 u12 12) u76 76),Z934,Z934⟩,⟨Z1989,(R Z6998 u92 92),Z1989,Z1989⟩,Z2731,Z3691⟩⟩,⟨⟨⟨Z139,(R (R Z4079 u12 12) u76 76),Z139,Z139⟩,⟨(R u88 (R u87 Z1237 87) 88),Z5326,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2200,(R (R Z7322 u16 16) u92 92),Z2200,Z2200⟩,(R Z2970 u60 60)⟩,⟨⟨(R u87 Z343 87),Z4704,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 Z1550 94),(R Z6234 u16 16),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 Z2339 45),Z7484,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4942 u12 12) u76 76) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1853,(R Z6844 u92 92),Z1853,Z1853⟩,(R u113 Z2553 113),Z3503⟩,⟨⟨Z998,(R (R Z5045 u12 12) u76 76),Z998,Z998⟩,⟨Z2043,(R Z7081 u64 64),Z2043,Z2043⟩,Z2774,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1071 87),(R Z5143 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2064,(R (R Z7187 u16 16) u64 64),Z2064,Z2064⟩,Z2818⟩,⟨⟨Z194,(R (R Z4119 u12 12) u76 76),Z194,Z194⟩,⟨Z1315,Z5628,Z1315,Z1315⟩,⟨(R u107 Z2237 107),(R (R Z7360 u16 16) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u88 Z395 88),(R (R Z4758 u78 78) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1614,Z6342,Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),Z7728,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z4981 u12 12) u76 76) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1888,(R Z6916 u64 64),Z1888,Z1888⟩,Z2651,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z5173 u78 78),Z1127,Z1127⟩,⟨Z2085,(R (R Z7256 u64 64) u92 92),Z2085,Z2085⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z262,Z4240,Z262,Z262⟩,⟨(R Z1357 u92 92),(R Z5766 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2309 45),(R Z7392 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z477,(R (R (R Z4906 u12 12) u76 76) u78 78),Z477,Z477⟩,⟨Z1745,(R Z6730 u64 64),Z1745,Z1745⟩,⟨(R u49 Z2502 49),Z7837,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3392⟩,⟨⟨Z904,(R (R Z5010 u12 12) u76 76),Z904,Z904⟩,⟨Z1965,(R Z6949 u92 92),Z1965,Z1965⟩,(R u49 Z2687 49),Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5281,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2893⟩,⟨⟨Z300,(R Z4560 u96 96),Z300,Z300⟩,⟨Z1492,Z5859,Z1492,Z1492⟩,⟨(R u109 Z2326 109),Z7440,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R (R Z4927 u12 12) u76 76) u96 96),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1784,(R (R Z6778 u16 16) u64 64),Z1784,Z1784⟩,(R u49 Z2525 49),Z3464⟩,⟨⟨(R Z959 u23 23),(R (R Z5028 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1993,(R Z7030 u64 64),Z1993,Z1993⟩,Z2749,Z3712⟩⟩,⟨⟨⟨Z160,(R (R (R Z4083 u12 12) u76 76) u96 96),Z160,Z160⟩,⟨Z1254,(R Z5373 u96 96),Z1254,Z1254⟩,⟨Z2204,(R Z7328 u16 16),Z2204,Z2204⟩,(R u124 Z2975 124)⟩,⟨⟨Z353,(R (R Z4734 u12 12) u76 76),Z353,Z353⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z6252 u16 16),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u109 Z2360 109),(R Z7527 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3292⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4947 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1862,Z6863,Z1862,Z1862⟩,(R u113 Z2557 113),Z3519⟩,⟨⟨Z1009,(R (R Z5050 u12 12) u76 76),Z1009,Z1009⟩,⟨Z2048,(R Z7133 u92 92),Z2048,Z2048⟩,Z2779,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z5151 u78 78) u96 96),Z1093,Z1093⟩,⟨Z2068,Z7196,Z2068,Z2068⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z206 1),(R Z4166 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,Z5642,Z1322,Z1322⟩,⟨(R u43 Z2243 43),(R Z7375 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨(R u88 Z399 88),(R Z4764 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u87 Z1618 87),(R Z6494 u92 92),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2482,(R Z7750 u92 92),Z2482,Z2482⟩,Z3351⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z4985 u12 12) u76 76),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1913,(R Z6921 u16 16),Z1913,Z1913⟩,(R u124 Z2659 124),Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),(R Z5186 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2089,(R Z7282 u64 64),Z2089,Z2089⟩,(R u88 Z2875 88)⟩,⟨⟨Z270,Z4263,Z270,Z270⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z5772 u96 96),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u109 Z2313 109),(R (R Z7396 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z505,(R (R (R Z4912 u12 12) u76 76) u78 78),Z505,Z505⟩,⟨Z1768,Z6758,Z1768,Z1768⟩,(R u113 Z2508 113),Z3399⟩,⟨⟨Z908,(R (R (R Z5014 u12 12) u76 76) u96 96),Z908,Z908⟩,⟨Z1975,Z6969,Z1975,Z1975⟩,(R u113 Z2708 113),Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z4053 u12 12) u76 76),Z88,Z88⟩,⟨(R u87 Z1193 87),Z5299,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R Z7307 u16 16),Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z323 u23 23),Z4616,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u94 Z1496 94),(R Z5966 u16 16),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2330 45),(R Z7445 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨(R u45 Z625 45),(R (R Z4931 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1818 107),(R Z6792 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2529 49),Z3489⟩,⟨⟨(R u91 Z970 91),(R (R Z5035 u12 12) u76 76),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2006,(R Z7053 u16 16),Z2006,Z2006⟩,Z2757,Z3739⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4096 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1279,(R Z5377 u96 96),Z1279,Z1279⟩,⟨(R u43 Z2212 43),(R (R Z7343 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2983 124)⟩,⟨⟨Z366,(R (R Z4740 u12 12) u76 76),Z366,Z366⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z6278 u16 16),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7584,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3302 124)⟩,⟨⟨Z724,(R (R Z4953 u12 12) u76 76),Z724,Z724⟩,⟨Z1869,Z6870,Z1869,Z1869⟩,(R u49 Z2588 49),Z3525⟩,⟨⟨(R u88 Z1027 88),(R Z5057 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2052,(R Z7169 u64 64),Z2052,Z2052⟩,Z2783,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z5158 u78 78),Z1105,Z1105⟩,⟨Z2077,(R Z7226 u64 64),Z2077,Z2077⟩,Z2840⟩,⟨⟨(R u65 Z227 65),(R Z4184 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1339 94),Z5739,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2270 107),(R Z7379 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z434 65),(R Z4849 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1678,(R Z6562 u92 92),Z1678,Z1678⟩,⟨(R u49 Z2490 49),(R Z7763 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4990 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,(R Z6927 u16 16),Z1939,Z1939⟩,(R u124 Z2668 124),Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3976 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5216,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2093,(R Z7293 u16 16),Z2093,Z2093⟩,(R u88 Z2879 88)⟩,⟨⟨Z289,Z4368,Z289,Z289⟩,⟨Z1424,(R Z5784 u96 96),Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R Z7410 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4916 u12 12) u76 76) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1772,(R Z6766 u16 16),Z1772,Z1772⟩,(R u113 Z2513 113),Z3451⟩,⟨⟨Z930,(R (R (R Z5019 u12 12) u76 76) u96 96),Z930,Z930⟩,⟨Z1984,Z6990,Z1984,Z1984⟩,(R u113 Z2718 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4060 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5306,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2178,(R Z7315 u16 16),Z2178,Z2178⟩,Z2952⟩,⟨⟨(R u87 Z334 87),Z4644,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 Z1500 94),Z6052,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2334 45),(R Z7451 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z4936 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1837,Z6812,Z1837,Z1837⟩,(R u113 Z2549 113),Z3496⟩,⟨⟨Z991,(R (R Z5040 u12 12) u76 76),Z991,Z991⟩,⟨Z2021,(R Z7062 u16 16),Z2021,Z2021⟩,Z2768,Z3760⟩⟩,⟨⟨⟨Z180,(R (R Z4102 u12 12) u76 76),Z180,Z180⟩,⟨Z1287,Z5396,Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R Z7349 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4744 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1576,Z6306,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7593 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3317⟩,⟨⟨(R Z749 u16 16),(R (R Z4958 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1876,(R Z6880 u64 64),Z1876,Z1876⟩,(R u113 Z2613 113),Z3557⟩,⟨⟨(R Z1039 u92 92),(R Z5069 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2056,(R Z7177 u16 16),Z2056,Z2056⟩,Z2787,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23696 ok23696)
