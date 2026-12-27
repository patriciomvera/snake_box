import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s38654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1062937482922655764) (lf 90117)) (node (lf 87421577519247) (lf 16107724912) (lf 9003074085033454960744) (lf 87421577519247)) (node (lf 1630403) (lf 1117009263874179100) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 950362884863918092) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3506497) (lf 846774597218435122) (lf 110511187370119)) (node (lf 33538124898317) (lf 9664004112) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 9372062969021915398174) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792429613) (lf 14161510460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9346855575561) (lf 3473785) (lf 9002857874867945439268) (lf 9346855575561)) (node (lf 31339638464533) (lf 9371657641756916432920) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 9371873825534146887724) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 6789203534629336137736) (lf 2007157) (lf 2007157))) (node (node (lf 204823) (lf 107212987432990) (lf 8707908131370195288106) (lf 204823)) (node (lf 66524279021593) (lf 10603446300) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 1144030862041055296) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 93467883945996) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597587) (lf 3178773) (lf 6936777493816350752788) (lf 1597587)) (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 1134993975837786142) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 14161182740) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3244369) (lf 12617777212) (lf 10403029131)) (node (lf 11611185293) (lf 927820693310537744) (lf 11611185293) (lf 11611185293)) (node (lf 62127843434513) (lf 123151745286184) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3506559) (lf 130852890460196) (lf 9731940489)) (node (lf 99517816152213) (lf 8855211858086892765208) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 1116991671687970868) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 104462731952136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573028832560988168) (lf 139648916504616) (lf 134152364916786) (lf 10330573028832560988168)) (node (lf 12819194011) (lf 136347495235612) (lf 12819194011) (lf 12819194011)) (node (lf 2089183) (lf 9371954905720602493000) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 8707745985290935238668) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 130851816718356) (lf 10000375941)) (node (lf 1026915284114751620) (lf 5829855753602429288464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 9297969747952281223198) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 1004396186398179364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 15973220462) (lf 9887652997286160605194)) (node (lf 7449600015) (lf 9150593946049359642640) (lf 7449600015) (lf 7449600015)) (node (lf 1080987069898670280) (lf 1008922871206674472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 828750301493657608) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 103365233573926) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 954846689523925016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 9150593965840568942644) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513108) (lf 81373255860236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6789122479188201341064) (lf 109962102112320) (lf 7674728343549600366652) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 1008905279020367900) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 139654083887216) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 1062937482520002574) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 846768000148668454) (lf 11208351879)) (node (lf 57728185999399) (lf 1008885487810871312) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 116558836432926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 109412288176133265261412394) (lf 950367285460631602) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2080497671) (lf 3162479) (lf 8707628904894762926116) (lf 2080497671)) (node (lf 16308936883) (lf 954846689523630104) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 11543248940) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 8781388844198808289288) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235091) (lf 1597468) (lf 8707691958588081111082) (lf 117108257235091)) (node (lf 8120639541) (lf 8265069170114444247064) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608356753915930) (lf 13825065024) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 6936714439023520940044) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 138551552344128) (lf 134153036005436) (lf 1269899)) (node (lf 69823350956063) (lf 1080973869248479260) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 9372081019704308629600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443678942) (lf 104463134605326) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 6789140490831622602772) (lf 1138821)) (node (lf 8191210140627843072142) (lf 16913031292) (lf 130857722298476) (lf 8191210140627843072142)) (node (lf 97926681115941660810297348) (lf 1117015860944044060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1098994316951322636) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3195205) (lf 11946688562) (lf 110511187435657)) (node (lf 59927477723173) (lf 6641602564839673528336) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 98960341893160) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 14161576004) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023080250851340) (lf 3219847) (lf 104464611000356) (lf 1225023080250851340)) (node (lf 64325524299813) (lf 1008889885857480728) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827033) (lf 8855446056262632734764) (lf 1827033) (lf 1827033)) (node (lf 68727329415221) (lf 7010591485112017682440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268893331) (lf 1134993975837745182) (lf 130853293113386) (lf 10268893331)) (node (lf 136351858458776) (lf 1080950779503951900) (lf 136351858458776) (lf 136351858458776)) (node (lf 6241820701) (lf 1144037459110920256) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521802424) (lf 8707691942095406694412) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 9002839851673342902292) (lf 2483101701)) (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 94568603549726) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 122607493185586) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3490133) (lf 1044942876427747396) (lf 11476787339)) (node (lf 15906218125) (lf 1116971880478670864) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192721) (lf 139646432968744) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 8707502788712033533960) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 107212047613968) (lf 93469628776486) (lf 14026940557)) (node (lf 103916265447573) (lf 7379508360984463310872) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901717) (lf 9371846808334429126708) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576181) (lf 8707908112678497615880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462613) (lf 900818886352863267) (lf 8560145035292481929272) (lf 101715094462613)) (node (lf 855787295240175770) (lf 900814488306286620) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12986944728738600517712) (lf 139651802185806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089211) (lf 114358605185036) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 801730904363253796) (lf 13221666949)) (node (lf 335911) (lf 83572547584016) (lf 335911) (lf 335911)) (node (lf 128106595147913) (lf 927828389891932190) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 1062965521542905892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95117487743109) (lf 3260771) (lf 6936723459416915230756) (lf 95117487743109)) (node (lf 1360147564766478350) (lf 9372026932528314974224) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 8855446076609906933904) (lf 1144046255204073512) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144046262788341966) (lf 1062937482117349384) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 29139004465171) (lf 1135014318682636312) (lf 8707745999584586399782) (lf 29139004465171)) (node (lf 4228325415) (lf 1134990677303099416) (lf 4228325415) (lf 4228325415)) (node (lf 14564270233) (lf 9298239976024551850036) (lf 14564270233) (lf 14564270233)) (node (lf 9298262528114529304756) (lf 801728703997820940) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7969822190145161576584) (lf 548928) (lf 8560226102284798001212) (lf 7969822190145161576584)) (node (lf 68723570745373) (lf 109955995140124) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 8265096221399022469198) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 8560036925811680657422) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1044926383753330726) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 1143993478645252112) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 138549069316126) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 14966734898) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 3457393) (lf 9002812838871671652388) (lf 87420906365063)) (node (lf 31339638579237) (lf 1134990677302804504) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 1144008871808335916) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194345) (lf 6789149491433807593480) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136316053) (lf 123156241842204) (lf 8560136020396645777450) (lf 117110136316053)) (node (lf 3825541145) (lf 9298167903037351002136) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 16643981376) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 90169349013516) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020038606868) (lf 13423370312) (lf 129755123646526) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 13825064988) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 950360685572194312) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 8781713106670514438158) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 9002749779680795328532) (lf 1138823)) (node (lf 123705863954577) (lf 1008919572671742019) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377182341) (lf 1144046255204073500) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 116009215361044) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 3342661) (lf 1062950677867495480) (lf 900803497552822404)) (node (lf 12684992683) (lf 7379508356586416799760) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125265038) (lf 1008905279020367912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 1099008065611399276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520417992845) (lf 3441021) (lf 8707800041680603316260) (lf 88520417992845)) (node (lf 93091568025198314593222676) (lf 1143997876691861528) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728711) (lf 9372026947921477763116) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 7010609499510527197192) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546503) (lf 1144021518340046878) (lf 101167015591986) (lf 10671546503)) (node (lf 12819341491) (lf 98959536488476) (lf 12819341491) (lf 12819341491)) (node (lf 16980353237) (lf 1135043453861691456) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 7674692288364302270476) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 9002857866071852417044) (lf 4630618117)) (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9371720695450234617886) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 116011631378500) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 1062963872007028816) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 113259361976336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858284177) (lf 15033172008) (lf 114912858284177) (lf 114912858284177)) (node (lf 110621361578709332567834702) (lf 6567707497755597504520) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7674566190327676371080) (lf 13087408144) (lf 7010591501604692099110) (lf 7674566190327676371080)) (node (lf 134702591025301) (lf 8264952076524132401176) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 136351522422836) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028021) (lf 129751499767816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88520954912905) (lf 1008913530995081268) (lf 114361557975096) (lf 88520954912905)) (node (lf 1126003272882405530) (lf 1008900880973791260) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 123709890961569) (lf 138552693194836) (lf 123709890961569) (lf 123709890961569)) (node (lf 68727732084845) (lf 129751768203276) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1044925284241702948) (lf 1006706695)) (node (lf 15436406946) (lf 9371630615761105649680) (lf 15436406946) (lf 15436406946)) (node (lf 128107668906181) (lf 1116979577060065310) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 950362886608748582) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 94567664820362) (lf 3211625) (lf 8707610890496253411364) (lf 94567664820362)) (node (lf 16107536528) (lf 711652306021744664) (lf 16107536528) (lf 16107536528)) (node (lf 1728707) (lf 7379508371979579588652) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 6272631650169745866760) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074117) (lf 10939072540) (lf 8781695105466144456742) (lf 46730922074117)) (node (lf 11437512784544570687510) (lf 9298059816646293913624) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007709) (lf 13422362688) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 1044923083876270092) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378259) (lf 116561319460928) (lf 8707908141265799938108) (lf 1946378259)) (node (lf 139100905971885) (lf 123151745286172) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990887) (lf 9372081009808703979598) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 8781415869095107444750) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 828755800662409258) (lf 40133852274697)) (node (lf 10994736873683535806474) (lf 86871082516496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 8265096195010743402526) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1062965522885083192) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 3277173) (lf 8560118002699601379364) (lf 113810124955783)) (node (lf 33538661834773) (lf 6641539518842936737816) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 123156845821996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177937) (lf 8707610875103090622472) (lf 16175177937) (lf 16175177937))) (node (node (lf 954862087250813074) (lf 138549404860444) (lf 8707718980185845383210) (lf 954862087250813074)) (node (lf 35737953542169) (lf 9372026936926361485336) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 1008919572671742016) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 9002758782482003574796) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 8707908145663846449220) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 16643981340) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 950340894631034892) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 134149948997646) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3440913) (lf 6936741465019331723284) (lf 1204363)) (node (lf 123156108132496) (lf 1080980471888609364) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670170696942895236) (lf 810734797835272222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 950360686377500692) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3440975) (lf 882808891795603516) (lf 1006739467)) (node (lf 95119232770189) (lf 9297969740255699828752) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 109955995140136) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152620) (lf 16376389748) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059465) (lf 3383707) (lf 8781695104366632828964) (lf 114908697059465)) (node (lf 134702591025331) (lf 94568200896536) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023647) (lf 927840484519837748) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 8707709954294892953608) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10330428896601853558792) (lf 1597480) (lf 104465550524466) (lf 10330428896601853558792)) (node (lf 12685041819) (lf 113254932480028) (lf 12685041819) (lf 12685041819)) (node (lf 1040479) (lf 136352864600136) (lf 1040479) (lf 1040479)) (node (lf 8523833459) (lf 103363488743436) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 114359142055956) (lf 9463472261)) (node (lf 99517413499013) (lf 1135043453861691459) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 7600869293167915466782) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 1310803) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 24740957921293) (lf 3375457) (lf 1071984265401319528) (lf 24740957921293)) (node (lf 4228210703) (lf 136349106503696) (lf 4228210703) (lf 4228210703)) (node (lf 132506252353737) (lf 17046683688) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 81372987424776) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 89620398735384) (lf 7010609516003201613862) (lf 10134659219)) (node (lf 134702322458773) (lf 9371756720948718764056) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 9150512901047276126260) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 8559928838321111941132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007061) (lf 1135006073083625524) (lf 7231979464182001549372) (lf 119309428007061)) (node (lf 35738221977629) (lf 98960341893148) (lf 35738221977629) (lf 35738221977629)) (node (lf 8302034753247350751392) (lf 138553498501216) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050675347516) (lf 7010429358823966933006) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 11007164452) (lf 10134560903)) (node (lf 31338833174565) (lf 79169132396560) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 8855337962174994251806) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 1062972119015325738) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973579) (lf 3178861) (lf 6936741473815424745508) (lf 1140973579)) (node (lf 7717953587) (lf 83567178907672) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 8264952087519248678956) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 7010501413119470108680) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83417800140907063963435012) (lf 13086752796) (lf 130853024677926) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 131951596797976) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 1080973869248479296) (lf 679963) (lf 679963)) (node (lf 16712130803) (lf 10738565132) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579283) (lf 131954482479168) (lf 9003074060844199149628) (lf 10671579283)) (node (lf 4362592287) (lf 139646432968732) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 101164599672846) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 1062942981286101034) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 9297870661063897497616) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 9371954882630858309662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 1044951124644003900) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394321764490) (lf 3375481) (lf 7010609514903689986084) (lf 927828394321764490)) (node (lf 64324987412501) (lf 8264852997332330070040) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 139649520484396) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 7231889363602151653384) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 774708756708950046) (lf 8560226092389193351210) (lf 1237015)) (node (lf 66524279119897) (lf 86864103194652) (lf 66524279119897) (lf 66524279119897)) (node (lf 1663131) (lf 1144027563506122816) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 7010528436916257636364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86441664369572064459407374) (lf 14228676692) (lf 127557308317776) (lf 86441664369572064459407374)) (node (lf 175926223011896) (lf 1008919572671741980) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 950350790235832332) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 801728704534691860) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 10738630676) (lf 90119)) (node (lf 8191075032088930599054) (lf 16644333688) (lf 129757942218856) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1135023662652096540) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 950367282910494732) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3522881) (lf 855781796473192498) (lf 84122371432581)) (node (lf 59927477723179) (lf 1008885487810969616) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 9372080983420424912926) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314408036) (lf 14966816828) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44531361898509) (lf 3506553) (lf 103365099356196) (lf 44531361898509)) (node (lf 64325255864357) (lf 810731499300388888) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 8265096202707324796972) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 8560090965708674318344) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 188435) (lf 900806791725080606) (lf 9003056036550084984874) (lf 188435)) (node (lf 136901614280857) (lf 927828389891653660) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389402717) (lf 1080987063388209216) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 97865930522636) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 97866467393556) (lf 7158066364012550996100)) (node (lf 352291) (lf 1135030259721961507) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 1144001175226744862) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 14966489108) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3375445) (lf 1062953976402378814) (lf 11476770955)) (node (lf 15906218149) (lf 954842291477413904) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192777) (lf 131948912050216) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211051) (lf 8559919828922833928200) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697043081) (lf 3539327) (lf 134151425392676) (lf 114908697043081)) (node (lf 134702322573477) (lf 9150359763266782461976) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 1135006070465888308) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 8707745983091911983112) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573028832560971784) (lf 94568939257900) (lf 7010609525898806263864) (lf 10330573028832560971784)) (node (lf 16845889707) (lf 138546786926620) (lf 16845889707) (lf 16845889707)) (node (lf 1826975) (lf 116562057658446) (lf 1826975) (lf 1826975)) (node (lf 2072827) (lf 8560226075896518934540) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 134150351650836) (lf 11074117765)) (node (lf 1026919682161262724) (lf 6346364587667236257808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 9371756724247253647390) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 950362886474530852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 16375873652) (lf 9887652997285959254020)) (node (lf 1360121175145234446) (lf 9371954874934276915216) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 1008921229322158224) (lf 1080987063388209192) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1144046262788374758) (lf 846764700003172360) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1220629) (lf 954870333587488792) (lf 8560145025396877279270) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1008889885857677336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 9298167918430513791028) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513076) (lf 738678309214519308) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7969714099905612644488) (lf 109964249595968) (lf 8560172059089269456956) (lf 7969714099905612644488)) (node (lf 33538661785629) (lf 1116991671687872540) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 138555109113976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 10738581518) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 855775199403425830) (lf 13355835527)) (node (lf 57727112241161) (lf 1080943082922541072) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 123155906297886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 1044951123972915250) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 3285391) (lf 93469494558756) (lf 5301854223)) (node (lf 1089970077883973778) (lf 1008889885857382424) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311307415701) (lf 954857684640202796) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 90169080578056) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136283283) (lf 116559171977244) (lf 101166478721066) (lf 117110136283283)) (node (lf 4362543145) (lf 9150512885654113337368) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 14227767360) (lf 1827037) (lf 1827037)) (node (lf 1144050661371822310) (lf 7010501415318493364236) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 33537050976269) (lf 139648916504640) (lf 107764890763326) (lf 33537050976269)) (node (lf 516127) (lf 1117002666804314140) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 9298276037806919712880) (lf 1876069) (lf 1876069)) (node (lf 1148555360443547838) (lf 8707745986390446866446) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204357) (lf 3391755) (lf 6936714443421567451156) (lf 1204357)) (node (lf 8191210140077751713934) (lf 17046986878) (lf 134156257230956) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 1135030259721961500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 14161117196) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 3227973) (lf 846777895753318456) (lf 684626317392527492)) (node (lf 59926403915789) (lf 9150359758868735950864) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 900818886352863272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 14966882372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023080250851336) (lf 3375485) (lf 8560172045895129923620) (lf 1225023080250851336)) (node (lf 64325524299797) (lf 1080947480969150488) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777863) (lf 9150593961442522431532) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 8560117987306438590472) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671562903) (lf 1134996726899245086) (lf 134151828045866) (lf 10671562903)) (node (lf 136351858458776) (lf 1116979577059786780) (lf 136351858458776) (lf 136351858458776)) (node (lf 8389369885) (lf 1117024657037197376) (lf 8389369885) (lf 8389369885)) (node (lf 9187586568371679461560) (lf 101164465455116) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 101165002326036) (lf 4630585349)) (node (lf 1400995) (lf 1144037459110920227) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 7822194193255813709854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 122607895838776) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3539285) (lf 1062957274937262148) (lf 13624270987)) (node (lf 103915460010125) (lf 1134986279256588304) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 13422362664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826438291535) (lf 720657313366704136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 107212047712272) (lf 8560090982201348735014) (lf 10805715081)) (node (lf 134702859493557) (lf 98966247473176) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385241) (lf 116560312827956) (lf 5973385241) (lf 5973385241)) (node (lf 134706483601589) (lf 8781695088973470040072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88520954929289) (lf 1008905279020367907) (lf 8707718987882426777656) (lf 88520954929289)) (node (lf 1126004373065187498) (lf 11543085084) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348696) (lf 123159530176596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056435) (lf 8707908114877520871436) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 828752502127525924) (lf 13221798021)) (node (lf 319495) (lf 8855121781696298680336) (lf 319495) (lf 319495)) (node (lf 119311039013061) (lf 954849988058808350) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063176) (lf 1062972118612672548) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774698310208405636) (lf 3309923) (lf 7010510435711887654948) (lf 774698310208405636)) (node (lf 16174653585) (lf 9298275985030361579536) (lf 16174653585) (lf 16174653585)) (node (lf 1080987069898621072) (lf 1135043453861691432) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1144045712696983758) (lf 1098966279136378888) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15944596496389) (lf 1144003925751349272) (lf 107763280150566) (lf 15944596496389)) (node (lf 4228276263) (lf 1143997876692058136) (lf 4228276263) (lf 4228276263)) (node (lf 16711884953) (lf 9372026952319524274228) (lf 16711884953) (lf 16711884953)) (node (lf 9298276040562678857908) (lf 828750301762093068) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7969822190145161560200) (lf 1597504) (lf 8707800054874742849596) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 524316) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9298167932724164952142) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 91268994875406) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1122313) (lf 3506485) (lf 1071947981517602854) (lf 1122313)) (node (lf 57728185999369) (lf 6641539514444890226704) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 139648580960286) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 950362887816708152) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 3482023) (lf 97867541135396) (lf 113809185431687)) (node (lf 31339638579221) (lf 1143997876691763224) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 109962706092076) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194321) (lf 6936723444023752441864) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136283269) (lf 123151745310748) (lf 8707709972986590625834) (lf 117110136283269)) (node (lf 8120639529) (lf 9371954879332323426328) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 16912449600) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 7010510422517748121612) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606860) (lf 954873085252239432) (lf 130854635290686) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 14227767324) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 950362884595482632) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 9003074035555431710734) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 90169885884436) (lf 1204359)) (node (lf 123705863905425) (lf 1135020364117164067) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276696404162) (lf 1135043453861691420) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 950349691261059092) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609030) (lf 3424585) (lf 1098979474886524984) (lf 900803498022609030)) (node (lf 11611234445) (lf 98965710602256) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 1080962874132037672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 15839420524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731956877) (lf 3506557) (lf 8781587017975575740452) (lf 9731956877)) (node (lf 103916265447603) (lf 6641602569237720039448) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023635) (lf 9372062976718496792620) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 7231970428395444469768) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 711652314142883974) (lf 98966985670696) (lf 8560136024794692288562) (lf 711652314142883974)) (node (lf 12819341483) (lf 4295295004) (lf 12819341483) (lf 12819341483)) (node (lf 138553499295956) (lf 1144050653250650176) (lf 138553499295956) (lf 138553499295956)) (node (lf 8523849851) (lf 8560136003903971360780) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 103364025614356) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1135039058432458864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 810734798640676894) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 127558315409512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3539287) (lf 1071971071261786192) (lf 1155085)) (node (lf 4228210727) (lf 116557896908816) (lf 4228210727) (lf 4228210727)) (node (lf 132506252353743) (lf 16107044904) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 6789068426640514777096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422724115) (lf 107212584484888) (lf 8560118003799113007142) (lf 3422724115)) (node (lf 103915996881045) (lf 8855247886883911794712) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 138550545711156) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 130851011411976) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101715631349909) (lf 1080962874132037667) (lf 127555697705016) (lf 101715631349909)) (node (lf 1126004372394033306) (lf 1080958476085461020) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709890896033) (lf 139652204838996) (lf 123709890896033) (lf 123709890896033)) (node (lf 68727732084797) (lf 130851279847436) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1062939682751217700) (lf 2617319431)) (node (lf 126455045701766) (lf 711647907975233552) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502109321) (lf 1134993975837982750) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465800) (lf 1062965521677123622) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 94567463469188) (lf 3309929) (lf 8781397866791225835556) (lf 94567463469188)) (node (lf 1966224) (lf 83565568294936) (lf 1966224) (lf 1966224)) (node (lf 1990867) (lf 98967589650476) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 6567779555349635563528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 107214463729692) (lf 127554489745446) (lf 46732801155093)) (node (lf 11437512781245633052694) (lf 9371846792941266337816) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 761883) (lf 927851479636181056) (lf 761883) (lf 761883)) (node (lf 8121147495) (lf 1062937482385784844) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378251) (lf 123156241842240) (lf 8781695117560772362300) (lf 1946378251)) (node (lf 138551150149804) (lf 131948912050204) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892547) (lf 8855446078252865290324) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 93468018163726) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 846770199171924010) (lf 40134926016521)) (node (lf 11611234443) (lf 7600770206279531741200) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 9298113863140357341214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1098994319904112696) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 3309941) (lf 8707691955289546227748) (lf 711647915559436422)) (node (lf 64325524299827) (lf 711652308303462424) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 131952938975276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 8781397851398063046664) (lf 16175145169) (lf 16175145169))) (node (node (lf 7822230218758660702340) (lf 138551552344092) (lf 8560172049193664806954) (lf 7822230218758660702340)) (node (lf 66524816023605) (lf 9298275989428408090648) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 1080977167783411776) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 91268860657676) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 8781713136357328388164) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 16912449564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 116009215295500) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 738678309751390228) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3457297) (lf 8707628896098669903892) (lf 1335435)) (node (lf 1008894837821472912) (lf 1135023667417153620) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276495052932) (lf 86865713889310) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 950362885400789012) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3457359) (lf 1044938478381236284) (lf 2885787659)) (node (lf 130303739125925) (lf 9371756716550672252944) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523123217) (lf 524328) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399415980) (lf 720652915320127496) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10805715087) (lf 3408255) (lf 127554355527716) (lf 10805715087)) (node (lf 103915996995749) (lf 7600833261072361553944) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 954862082686713908) (lf 2023623) (lf 2023623)) (node (lf 112434528969722038816768052) (lf 9002857859474782650376) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10330573011789929414664) (lf 123156241842216) (lf 8707746006181656166450) (lf 10330573011789929414664)) (node (lf 12684976283) (lf 116553870016540) (lf 12684976283) (lf 12684976283)) (node (lf 778271) (lf 138551887888456) (lf 778271) (lf 778271)) (node (lf 8523833451) (lf 8707718963693170966540) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 127553281785876) (lf 10000343173)) (node (lf 125906229502117) (lf 1144052854756982908) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 8264952079822667284510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 1728672) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 1099005863165591656) (lf 80999653353768227677749252)) (node (lf 7449600043) (lf 138548129792016) (lf 7449600043) (lf 7449600043)) (node (lf 123709085524113) (lf 1008919572671741992) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735759) (lf 738678308946083848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403094675) (lf 107212584779800) (lf 8560136018197622521894) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 900803493190172696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368585) (lf 9298086853637220974644) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461493) (lf 720657313635139596) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715631349897) (lf 1135006070465912884) (lf 8707718990081450033212) (lf 101715631349897)) (node (lf 68723839311925) (lf 900818886352863260) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714764448) (lf 139653010145376) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050675216444) (lf 8707529813608332689422) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 765703206855852070) (lf 11208302727)) (node (lf 22542605918217) (lf 900799095143366672) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 9298059819944828796958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 14161362986) (lf 8255299691) (lf 8255299691))) (node (node (lf 2080514063) (lf 3244397) (lf 7010528450110397169700) (lf 2080514063)) (node (lf 7717937171) (lf 900803493189877784) (lf 7717937171) (lf 7717937171)) (node (lf 102762974726248130400632900) (lf 9150395803058917769260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 7231862342004387381256) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 83418980840614172431630340) (lf 286748) (lf 134151559610406) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 136349643374616) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 1117002666804314176) (lf 1007691) (lf 1007691)) (node (lf 17114800375) (lf 6125057699778824273932) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579275) (lf 136350381572160) (lf 129754989428796) (lf 10671579275)) (node (lf 8523358271) (lf 13422362652) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 9372026976508780085344) (lf 1925283) (lf 1925283)) (node (lf 14093884496544365527102) (lf 8781496933888400261134) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 1098971778305130538) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 9371657637358869921808) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 9150666011339979096094) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792478765) (lf 1062965523153518652) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 927828394321764486) (lf 3408249) (lf 7674692301558441803812) (lf 927828394321764486)) (node (lf 33538930286629) (lf 8855148807692109463576) (lf 33538930286629) (lf 33538930286629)) (node (lf 729111) (lf 8265069181109560524844) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 878296495940796446) (lf 8707800044979138199594) (lf 1677910035)) (node (lf 35737953443865) (lf 810734797835190300) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 1008922871206674496) (lf 2056347) (lf 2056347)) (node (lf 136905775456441) (lf 7674611223571009454092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521357615247) (lf 15033720928) (lf 129756331606096) (lf 88521357615247)) (node (lf 565315) (lf 1135020364117164060) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1004396184787566604) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 828750302298963988) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 6125057704176870785044) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 16644595832) (lf 134155988795496) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1144030862041055260) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1062965519932293132) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499205) (lf 3547567) (lf 1044932980823097394) (lf 110510650499205)) (node (lf 59926403964941) (lf 1080943082922639376) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 810742494416699432) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 14966833214) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 44531361898505) (lf 3539321) (lf 8560145024297365651492) (lf 44531361898505)) (node (lf 64325255864341) (lf 83567179005976) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 9150539918246993887276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 97865662087176) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 253975) (lf 10940039198) (lf 127554758180906) (lf 253975)) (node (lf 12416614552) (lf 954849988058529820) (lf 12416614552) (lf 12416614552)) (node (lf 6510321693) (lf 1117015860944044096) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 6936804511016068513804) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 872488965) (lf 3293461) (lf 6936804515414115024916) (lf 872488965)) (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 6641602572536254922782) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 122606553661476) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3391829) (lf 1071961175657136190) (lf 13624254603)) (node (lf 12684992653) (lf 1008885487811166224) (lf 12684992653) (lf 12684992653)) (node (lf 53331750363153) (lf 136347495432232) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 8707493781512778776584) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715085) (lf 878285499884830736) (lf 8560054953404329705510) (lf 10805715085)) (node (lf 134702322573461) (lf 9371720692151699734552) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 1144013269854847028) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320629) (lf 8560226073697495678984) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88520954929301) (lf 98960341893155) (lf 9002857885863061717048) (lf 88520954929301)) (node (lf 12013887643) (lf 139646432772124) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 136353267253326) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 8707800028486463782924) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 747687708834709540) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 900806791725056030) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 950363985986175012) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997286160605188) (lf 3539297) (lf 6272640672762163413028) (lf 9887652997286160605188)) (node (lf 1360147564766511142) (lf 9150666003643397701648) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 1080978823360086160) (lf 1135030259721961512) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1080995317913796814) (lf 936836692550746120) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 15944596496403) (lf 1008895936929988632) (lf 8707718977986822127654) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 1080947480969347096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 9371954894725486215220) (lf 15101272217) (lf 15101272217)) (node (lf 9298276040563618382004) (lf 747685508469276684) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7969822190145161576596) (lf 524323) (lf 9002893916859104002108) (lf 7969822190145161576596)) (node (lf 68723570810925) (lf 1135006070465789980) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 139654620758136) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 8560027918612425900046) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 882796797167697958) (lf 11208417415)) (node (lf 31338833158153) (lf 1116971880478375952) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 131951999451166) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1062965522482430002) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 3375473) (lf 6789203550022498926628) (lf 87420906365067)) (node (lf 1482805) (lf 1080947480969052184) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 1008900880973955116) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194349) (lf 6272640657369000624136) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516071190661) (lf 116561319460892) (lf 7231970447087142141994) (lf 99516071190661)) (node (lf 4362543129) (lf 9298086838244058185752) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 15033172032) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 8560027917512914272268) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 139651063988288) (lf 114361960628286) (lf 10478020865789331144716)) (node (lf 1040447) (lf 1135017065582231580) (lf 1040447) (lf 1040447)) (node (lf 7315726437) (lf 9372081028500401651824) (lf 7315726437) (lf 7315726437)) (node (lf 1148555359906676926) (lf 107761669537806) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 7010501419716539875348) (lf 1335429)) (node (lf 88521357598865) (lf 17047249022) (lf 134156391448686) (lf 88521357598865)) (node (lf 125908377215173) (lf 1144037459110920220) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 14966423564) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379382255801213173892) (lf 3260741) (lf 855785095008075832) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 9371720687753653223440) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 12080021544) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 15570985064) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250834952) (lf 3391869) (lf 8707745998485074772004) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 1116976278524985368) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 9371954890327439704108) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 8707691939896383438856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893319) (lf 1134993975838007326) (lf 6936804531906789441586) (lf 10268893319)) (node (lf 16644513944) (lf 1134993975837704220) (lf 16644513944) (lf 16644513944)) (node (lf 15101305045) (lf 1135039055815114816) (lf 15101305045) (lf 15101305045)) (node (lf 1121531562716496056) (lf 7010609501709550452748) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1409392645) (lf 3473689) (lf 7010609506107596963860) (lf 1409392645)) (node (lf 1466531) (lf 1144037461594194016) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 8264916051025648255006) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 116011094507580) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476885643) (lf 3359063) (lf 13154648132) (lf 11476885643)) (node (lf 130303739076749) (lf 1143993478645547024) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1135017065582231592) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 6051198663690790535176) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940553) (lf 89619861864464) (lf 8707664934791293583398) (lf 14026940553)) (node (lf 101716973625493) (lf 7600869289869380583448) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 123157382692916) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 127552476479496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715631349911) (lf 1008905283517022260) (lf 104465953177656) (lf 101715631349911)) (node (lf 1126004373065187482) (lf 927836086473162780) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1585320401457348688) (lf 131955623329876) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 127552744914956) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 846766900637040676) (lf 7231862348606289805445)) (node (lf 843815) (lf 9150269686876188377104) (lf 843815) (lf 843815)) (node (lf 128107132035269) (lf 1008893184392560670) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 14161313828) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79174300680324) (lf 3342691) (lf 7674593222366639472676) (lf 79174300680324)) (node (lf 1409168) (lf 9372062961325334003728) (lf 1409168) (lf 1409168)) (node (lf 696403) (lf 1144052852273938472) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 10738532360) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 8560226090190170095654) (lf 29139004497941)) (node (lf 11437260579666500304918) (lf 109961363914776) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 761939) (lf 9298276004821570879540) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 846764700271607820) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 113260637044800) (lf 8781587031169715273788) (lf 1269787)) (node (lf 16980091061) (lf 113254932676636) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 9371954909019137376334) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 7674611224670521081870) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 22541666164743) (lf 3522869) (lf 11141382182) (lf 22541666164743)) (node (lf 1400875) (lf 711647910256951312) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 8265069173412979130398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 950367285863284792) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3506545) (lf 6936804524210208047140) (lf 113810124972175)) (node (lf 64325255864371) (lf 711652306692849688) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 8265042159511796252716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 7010510420318724866056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 123158389325852) (lf 9002857878166480322602) (lf 810731505810817156)) (node (lf 8120639513) (lf 9150666008041444212760) (lf 8120639513) (lf 8120639513)) (node (lf 1827019) (lf 17046683712) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 8560036924712169029644) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038557708) (lf 1008916278633300040) (lf 134153170223166) (lf 10478164998020038557708)) (node (lf 17047216286) (lf 15033171996) (lf 17047216286) (lf 17047216286)) (node (lf 7852630117) (lf 14161084424) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 129751902421006) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 8560036929110215540756) (lf 1335431)) (node (lf 88521290481808) (lf 1135020364117164099) (lf 88521290481808) (lf 88521290481808)) (node (lf 954873085387358340) (lf 1144050653250650140) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 1004392886789505044) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609028) (lf 3457353) (lf 12349341752) (lf 900803498022609028)) (node (lf 15906218155) (lf 8264952072126085890064) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 1135006070465789992) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 15839518828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417992841) (lf 3539325) (lf 114360215797796) (lf 88520417992841)) (node (lf 101716973740197) (lf 774702703086764056) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728663) (lf 900818886352961588) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 7674692286165279014920) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1253401) (lf 13086752808) (lf 9002857882564526833714) (lf 1253401)) (node (lf 12819341467) (lf 109955994943516) (lf 12819341467) (lf 12819341467)) (node (lf 794719) (lf 1144052852273938496) (lf 794719) (lf 794719)) (node (lf 8389615731) (lf 8707709956493916209164) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 104463537258516) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 1135039060579942512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 7379508364282998194206) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 129756533358700) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 15944059559947) (lf 3440987) (lf 13959954512) (lf 15944059559947)) (node (lf 2886000655) (lf 123154966773776) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573265) (lf 16643981352) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 8559955857719852957704) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422740499) (lf 734173610880778264) (lf 8707691956389057855526) (lf 3422740499)) (node (lf 134702859460773) (lf 9150395792063801491480) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 139650057355316) (lf 5973286937) (lf 5973286937)) (node (lf 136905641205941) (lf 134149546344456) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715094446217) (lf 1080962874132160564) (lf 129754720993336) (lf 101715094446217)) (node (lf 1548349) (lf 1116987273641295900) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 131956428636256) (lf 123709622460577) (lf 123709622460577)) (node (lf 68727329366077) (lf 134149814779916) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 1071946882005975076) (lf 4764852231)) (node (lf 126455045701766) (lf 79167521783824) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595131529) (lf 1144001175226941470) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 14161330214) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 94567664820356) (lf 3342697) (lf 91270471270436) (lf 94567664820356)) (node (lf 16107536528) (lf 774702701744455704) (lf 16107536528) (lf 16107536528)) (node (lf 1728659) (lf 7600869300864496861228) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 6789140484234552836104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190509573) (lf 4295254044) (lf 9003074048749571244070) (lf 46731190509573)) (node (lf 11437512784544570589206) (lf 116558433779736) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 680011) (lf 954873077803057216) (lf 680011) (lf 680011)) (node (lf 991351) (lf 1071944681640542220) (lf 991351) (lf 991351))) (node (node (lf 2080595987) (lf 123158389325888) (lf 9003056046445689634876) (lf 2080595987)) (node (lf 1564735) (lf 136347495432220) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 9371954912317672259668) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 6936804512115580141582) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 882798996190953514) (lf 40134926082057)) (node (lf 15772000427) (lf 8264852992934283558928) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 8855446048566051340318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 14966784056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 3342709) (lf 9002839860469435924516) (lf 7600770206283894702214)) (node (lf 29140480991253) (lf 7379409281792660979736) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 136350985551916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 91268592222216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954862087049461892) (lf 139646432731164) (lf 8707746001783609655338) (lf 954862087049461892)) (node (lf 31339638497305) (lf 9372062965723380514840) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 1117005965339246656) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 6789167508031340363788) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399822) (lf 13826023502) (lf 130855037943876) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 17046683676) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 122606285062156) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 747685509006147604) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3490065) (lf 93468420816916) (lf 1597579)) (node (lf 123156108083344) (lf 1144030866671910996) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 10603528222) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062965520469164052) (lf 16577847527) (lf 16577847527))) (node (node (lf 80396297311661228071944203) (lf 3490127) (lf 1062952876890751036) (lf 80396297311661228071944203)) (node (lf 130303739125901) (lf 900799095143661584) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 113254932676648) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135037413930598572) (lf 6051162634893771505672) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114909770817679) (lf 3441023) (lf 8781713118765142343716) (lf 114909770817679)) (node (lf 103915996995733) (lf 7822194189957278826520) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630359) (lf 1008905279020466228) (lf 1630359) (lf 1630359)) (node (lf 112434676543674628493180980) (lf 103363220307976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330573028832560988180) (lf 136350381572136) (lf 129754318340146) (lf 10330573028832560988180)) (node (lf 16845873323) (lf 123151745089564) (lf 16845873323) (lf 16845873323)) (node (lf 1843423) (lf 139651399532616) (lf 1843423) (lf 1843423)) (node (lf 17114833147) (lf 104463000387596) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 8781713109969049321492) (lf 11074084997)) (node (lf 810742502000967812) (lf 1144052856904466556) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877768) (lf 8855247890182446678046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 1826976) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 15570567272) (lf 9887580933094851559428)) (node (lf 7449436175) (lf 139647641436176) (lf 7449436175) (lf 7449436175)) (node (lf 132505178546321) (lf 1080977167783411752) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 747685508200841224) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 8707709970787567370278) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 10201071640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885013) (lf 9371900851529957670964) (lf 16711885013) (lf 16711885013)) (node (lf 139104664330421) (lf 6936642381429482881036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428072601) (lf 1144013272338382900) (lf 9002866895261339729980) (lf 119309428072601)) (node (lf 35738221912093) (lf 12080021532) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714698912) (lf 136355548954736) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14020088513050138345532) (lf 738678309348737038) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 801732003874881574) (lf 13355786375)) (node (lf 57727112241189) (lf 9663905808) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 9371846796239801221150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960523) (lf 14966669354) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789811215) (lf 3309933) (lf 7674611236765148987428) (lf 43432789811215)) (node (lf 11289920812058490978322) (lf 10200776728) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762089264516544363790356) (lf 9371756731943835041836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 8560027915313891016712) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 83418980840616371454885892) (lf 1335324) (lf 97867943788586) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 138548666662936) (lf 3825639465) (lf 3825639465)) (node (lf 614427) (lf 1135017065582231616) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302683) (lf 138549404860480) (lf 9003083068043453907004) (lf 1302683)) (node (lf 4362592287) (lf 954873077803057180) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 9298276029010826690656) (lf 1990851) (lf 1990851)) (node (lf 14093884494345342271550) (lf 103363622961166) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 84122371432583) (lf 3440961) (lf 11409817642) (lf 84122371432583)) (node (lf 24741897609229) (lf 810727101253877776) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967755) (lf 9298239963929923944478) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 1071960072789844028) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394254614662) (lf 3424633) (lf 8560136017098110894116) (lf 927828394254614662)) (node (lf 33538930286613) (lf 9150296712871999160344) (lf 33538930286613) (lf 33538930286613)) (node (lf 778263) (lf 8855364991469339918380) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 8707628889501600137224) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 810737553727979550) (lf 8781587021274110623786) (lf 2080579607)) (node (lf 66524816023593) (lf 86865713807388) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 1117009263874179136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 8560054939110678544396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014166282395) (lf 15033983072) (lf 130855843250256) (lf 105014166282395)) (node (lf 581699) (lf 1144027563506122780) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 950357387305697292) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 846764700808478740) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 6567779561946705330196) (lf 1106053)) (node (lf 8191210140627843104910) (lf 16912769148) (lf 9003083094431732973676) (lf 8191210140627843104910)) (node (lf 11953940559313576148996) (lf 1080987063388209180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1062972117002059788) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3178821) (lf 1098976176351641650) (lf 110511187370117)) (node (lf 33538124849165) (lf 1134986279256391696) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 11543085096) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144620) (lf 1062965523690389572) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361882121) (lf 3187075) (lf 8707718976887310499876) (lf 44531361882121)) (node (lf 33538661720085) (lf 10200875032) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777875) (lf 9371900847131911159852) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 6936804508817045258248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 188423) (lf 13087522846) (lf 129753781469226) (lf 188423)) (node (lf 16644513972) (lf 1008893184392282140) (lf 16644513972) (lf 16644513972)) (node (lf 8389369941) (lf 1135030259721961536) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 7010591487311040937996) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 8560117993903508357140) (lf 1409359877)) (node (lf 1351843) (lf 1135030259721961539) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 774706001621647390) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 122606687879206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 3424597) (lf 12751994942) (lf 10403045515)) (node (lf 15906349229) (lf 1080943082922835984) (lf 15906349229) (lf 15906349229)) (node (lf 62127843385361) (lf 138546787123240) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523751535) (lf 76974940848136) (lf 8523751535) (lf 8523751535))) (node (node (lf 114909770817677) (lf 89619861569552) (lf 9002776811174164250662) (lf 114909770817677)) (node (lf 103916265447589) (lf 810731500105793560) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 109963242962996) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 114358336749576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122774184073) (lf 98960543318068) (lf 103366441533496) (lf 84122774184073)) (node (lf 16845791403) (lf 810742494416699420) (lf 16845791403) (lf 16845791403)) (node (lf 12986944728738600517712) (lf 138552290541646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 8781587004781436207116) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 765702107344224292) (lf 11074183301)) (node (lf 1368103) (lf 684626312492679184) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 10603724830) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 1004407181514620964) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743115) (lf 3162467) (lf 6789149506826970382372) (lf 95117487743115)) (node (lf 1360147564766511118) (lf 9298239956233342550032) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 1080987069898670224) (lf 1144037459110920232) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1144046262788374734) (lf 1044923083607834632) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46730922074131) (lf 1134996726496591896) (lf 104464745218086) (lf 46730922074131)) (node (lf 3825623079) (lf 1116976278525181976) (lf 3825623079) (lf 3825623079)) (node (lf 16711885001) (lf 9150666023434607001652) (lf 16711885001) (lf 16711885001)) (node (lf 9150688575524852891828) (lf 765699906978791436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7969822186296669536392) (lf 1335360) (lf 107764756545596) (lf 7969822186296669536392)) (node (lf 68723570810909) (lf 1144013269854748700) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 139654889193596) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 8707601871202370748430) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 936839992696242214) (lf 13356032135)) (node (lf 57728185999397) (lf 1134986279256293392) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 136350046027806) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 14161428530) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3441009) (lf 6936777502612443775012) (lf 113809185431691)) (node (lf 33538930286643) (lf 1116976278524887064) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330671253) (lf 1116987273641459756) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 6567788562548890320904) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108257235077) (lf 123151745048604) (lf 7674692304856976687146) (lf 117108257235077)) (node (lf 8120705081) (lf 8855446045267516456984) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 16107044928) (lf 1810635) (lf 1810635)) (node (lf 66528440393785) (lf 8707601870102859120652) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164980977407000588) (lf 13422362659) (lf 127556100358206) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 1144024264971190300) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 950357387037261832) (lf 7852597349) (lf 7852597349)) (node (lf 1148553160883421374) (lf 8707908115977032499214) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 8560027921910960783380) (lf 1597573)) (node (lf 123705863954585) (lf 1008919577168183374) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 1117024657037197340) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 14966439950) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 3293509) (lf 1044936279357980728) (lf 900799099506311300)) (node (lf 11611234469) (lf 810727102059282448) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297806) (lf 927840484519739432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 15571083368) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3416479) (lf 8560226089090658467876) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 1134990677302902808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777815) (lf 9150666019036560490540) (lf 1777815) (lf 1777815)) (node (lf 68727597867061) (lf 101164197019656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671546515) (lf 1144003926154002462) (lf 9002839868166017318962) (lf 10671546515)) (node (lf 136351858458776) (lf 1144001175226662940) (lf 136351858458776) (lf 136351858458776)) (node (lf 16980386013) (lf 1144046255204073536) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 7231970430594467725324) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 8560136008302017871892) (lf 2483134469)) (node (lf 1351717) (lf 1144037459110920259) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 9150359766565317345310) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 116011228725310) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624500363) (lf 3424599) (lf 1044949473497514064) (lf 13624500363)) (node (lf 130304812884109) (lf 109960827043856) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595529) (lf 14227767336) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735119) (lf 6124985639985762959368) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 107212047908880) (lf 6936804525309719674918) (lf 14027071633)) (node (lf 134702591025317) (lf 7822230218754297856024) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967257) (lf 131953475846196) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 8781713103371979554824) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094462601) (lf 1008905279020490804) (lf 107764488110136) (lf 101715094462601)) (node (lf 1126004373065121946) (lf 954857684640038940) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457315920) (lf 136353669906516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072701) (lf 8781713105571002810380) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3227941) (lf 855774099891798052) (lf 1105927)) (node (lf 11208507526) (lf 9297843639466133225488) (lf 11208507526) (lf 11208507526)) (node (lf 114912455598217) (lf 1080950779504230430) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 14966620196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774698310208405636) (lf 3178857) (lf 8560036937906308562980) (lf 774698310208405636)) (node (lf 1966252) (lf 9372080975723843518480) (lf 1966252) (lf 1966252)) (node (lf 1745107) (lf 810742495222071340) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 6125057697579801018376) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 89620801110044) (lf 114360350015526) (lf 46731190542357)) (node (lf 11437512784544570687526) (lf 8265042148516679974936) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 761931) (lf 9372080995515052818484) (lf 761931) (lf 761931)) (node (lf 8121147507) (lf 855771899526365196) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080612379) (lf 116559171977280) (lf 114361826410556) (lf 2080612379)) (node (lf 16980091053) (lf 116553870213148) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9298239990318203011150) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 8560054940210190172174) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 801734202898137130) (lf 22541666230281)) (node (lf 3020251147) (lf 7379409277394614468624) (lf 3020251147) (lf 3020251147)) (node (lf 1695823) (lf 9298086841542593069086) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1044951124375568440) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 3178869) (lf 7010591500505180471332) (lf 113810124955787)) (node (lf 33538661834789) (lf 6346391613663047041048) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 116559775957036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177961) (lf 8560036922513145774088) (lf 16175177961) (lf 16175177961))) (node (node (lf 954846693886673028) (lf 131954482479132) (lf 103365502009386) (lf 954846693886673028)) (node (lf 35737953542185) (lf 9298239960631389061144) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 954876376337989696) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164280) (lf 8707610877302113878028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 1008916274136809539) (lf 8781587035567761784900) (lf 1302559)) (node (lf 1441187619047702584) (lf 16107044892) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 14966390792) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 130851414065166) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 91269397528596) (lf 1597575)) (node (lf 123156108132504) (lf 1008922877850550356) (lf 123156108132504) (lf 123156108132504)) (node (lf 1026930679425286276) (lf 1144052852273938460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 950350790772703252) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3359055) (lf 855787294031331388) (lf 1138699)) (node (lf 103915460059301) (lf 9150395787665754980368) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412361) (lf 1144013269854748712) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416036) (lf 16376291444) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956873) (lf 3359103) (lf 8707908128071660404772) (lf 9731956873)) (node (lf 101716973740181) (lf 7379472332187444281368) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827015) (lf 12080119860) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 8560136001704948105224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759285257) (lf 109964249595944) (lf 103366038880306) (lf 31337759285257)) (node (lf 12685041835) (lf 327708) (lf 12685041835) (lf 12685041835)) (node (lf 778319) (lf 116561655005256) (lf 778319) (lf 778319)) (node (lf 8389615723) (lf 9002857861673805905932) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 8707745989688981749780) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 1135043453861691427) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 98966650126366) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 134154579869812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 15944059559941) (lf 3318163) (lf 1062977066146562152) (lf 15944059559941)) (node (lf 7449436199) (lf 131951059927056) (lf 7449436199) (lf 7449436199)) (node (lf 132505178595473) (lf 16912449576) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 9002677715489687502856) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3422773267) (lf 810737553325326360) (lf 101166210285606) (lf 3422773267)) (node (lf 134702859460757) (lf 9297969744653746339864) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901657) (lf 8265069185507607035956) (lf 8120901657) (lf 8120901657)) (node (lf 136905641074869) (lf 720654015100207116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119307280490633) (lf 1135006070465789987) (lf 134152767569976) (lf 119307280490633)) (node (lf 35738221977645) (lf 1144008871808172060) (lf 35738221977645) (lf 35738221977645)) (node (lf 1013431976714764496) (lf 136354475212896) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675347548) (lf 720657313769357326) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 1098968479770247204) (lf 9597689991)) (node (lf 126455045701766) (lf 774698303697944592) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668971721) (lf 109961766567966) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 1062965521945559082) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3359083) (lf 6789167521225479897124) (lf 1171471)) (node (lf 1466419) (lf 810731499300290584) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7822230229749414133804) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 6936714436824497684488) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 10939269148) (lf 129753513033766) (lf 46732801187861)) (node (lf 11437512784544167936022) (lf 123155503644696) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007699) (lf 1008916274136809536) (lf 1007699) (lf 1007699)) (node (lf 1040503) (lf 1098966279404814348) (lf 1040503) (lf 1040503))) (node (node (lf 2080595979) (lf 131952334995520) (lf 127555966140476) (lf 2080595979)) (node (lf 532543) (lf 138546787123228) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 9298239993616737894484) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 8560117990604973473806) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 1044928582776586282) (lf 79790579942186610048679940)) (node (lf 1053936882281627786) (lf 9150296708473952649232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 9298167906335885885470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 950367286131720252) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 3252619) (lf 101166076067876) (lf 927820697673220230)) (node (lf 64324987412517) (lf 86871619387416) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 138550008840236) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 6936741458422261956616) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087250813060) (lf 139651063988252) (lf 107763548586026) (lf 954862087250813060)) (node (lf 66524279119913) (lf 9372080980121890029592) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056395) (lf 1135020364117164096) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 6936741460621285212172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 14228414548) (lf 8707908152260916215888) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 954876376337989660) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 1004392886252634124) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 765699907515662356) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3522833) (lf 6789203541226405904404) (lf 1335443)) (node (lf 303139) (lf 1117015863829921888) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 1008893184392364062) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 1098994317488193556) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3539279) (lf 1098981673909780540) (lf 9597722763)) (node (lf 12684992677) (lf 9664200720) (lf 12684992677) (lf 12684992677)) (node (lf 53331750412305) (lf 116553870213160) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399366828) (lf 6272523563778688778248) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14026940559) (lf 3473791) (lf 129753378816036) (lf 14026940559)) (node (lf 134702859460787) (lf 8264916047727113371672) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 1080962874132135988) (lf 2023575) (lf 2023575)) (node (lf 112434676557187076642734132) (lf 8560145008904202862600) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 84628054252196339615170568) (lf 138551552344104) (lf 130853829984306) (lf 84628054252196339615170568)) (node (lf 12819259563) (lf 131948911853596) (lf 12819259563) (lf 12819259563)) (node (lf 1827023) (lf 8265069196502723313736) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 8560172032700990390284) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 129752305074196) (lf 13221568645)) (node (lf 1026919682631049378) (lf 684626310076760080) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614661) (lf 9150395795362336374814) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 950352990869733412) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 15839002732) (lf 9887652990688889487364)) (node (lf 7449403407) (lf 9298086833846011674640) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353681) (lf 1135020364117164072) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 765699906710355976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 10939990040) (lf 9002857875967457067046) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 927825091357048856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 8855446060660679245876) (lf 14564368537) (lf 14564368537)) (node (lf 134705544077493) (lf 8707529812508821061644) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007049) (lf 1144021519816441908) (lf 104466221613116) (lf 119309428007049)) (node (lf 68723839311917) (lf 954862082686615580) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976446263456) (lf 138554572243056) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14020088509751603462204) (lf 801728704132038670) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 828753601639153702) (lf 10134610055)) (node (lf 31338833174537) (lf 927820693310242832) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560226109437932765320) (lf 113260301500446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 950362887414054962) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301739535) (lf 3342701) (lf 8560054952304818077732) (lf 5301739535)) (node (lf 12148170899) (lf 927825091356753944) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 900814488306450476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 8707601867903835865096) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99516071190675) (lf 548892) (lf 8560118005998136262698) (lf 99516071190675)) (node (lf 3825639449) (lf 139648178307096) (lf 3825639449) (lf 3825639449)) (node (lf 1007643) (lf 1144024264971190336) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 6789140486433576091660) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 138546787147840) (lf 130854501072956) (lf 1269907)) (node (lf 8523358271) (lf 1008916274136809500) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 9372063005305799114848) (lf 1990819) (lf 1990819)) (node (lf 115457101795695841518534718) (lf 8781505941087655018510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 828760198708920370) (lf 110510650499207)) (node (lf 59926403964965) (lf 79169132494864) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300559) (lf 9372026940224896368670) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 1098994320172548156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3449251) (lf 8707709969688055742500) (lf 1187857)) (node (lf 64325524332597) (lf 9297870665461944008728) (lf 64325524332597) (lf 64325524332597)) (node (lf 974919) (lf 9150512896649229615148) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 93467615510536) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 89620801388574) (lf 114360618450986) (lf 1677910023)) (node (lf 66524816023577) (lf 900806791724777500) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 1135023662652096576) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8707628891700623392780) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014166282383) (lf 16107044899) (lf 134154378182736) (lf 105014166282383)) (node (lf 1614019) (lf 1008922871206674460) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 950360685840629772) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1044923084413141012) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3d285e0a687134c3d286fe904b133c4124847908e4d0c1fa537f8b421ea41f587e8a6fb133c278537b91024bcc0fa5379899e13b29bbc8c3118216aa9bac8c311814dce33186e1055d4dc62c492d8a6df14c49a385aaa6db06040ce536b83d24da69788828a5af073c0be92d703e548b6916819ca6cf0d941f940958322109429040938126001c04a53658b1e1f3297cc64525f14d8e1b283f691eb18542fc88f4a6c3166c06d81f6a6bf13ec2d5535d910a23129add197220640cc17481b3234d4d6639287350bc14d563ad85a10e421cb43ce9354a6af053c97fc4cd25fd4d563f093538d661adc2f053518b2a486445c8919107e48529a7c54b03894c162cc9304a69b246445c53058b5622e448c883f122e4c12983c58b260d4cb62ce932ca697076c0728202a6830dc49a0530b8a5613349854875910a21d29a4d219268f0fcc9a2c8c12687230c4405341899a14ac0be8153033a209c4148919121e20fc45281f30aa6137a99fc5470c921e32986d30d11494cf645c933b9232245a99cc10103cd4cde3c993358b321d5c1ed87d8a667055c98a53318b321d5c1f387d8a60f0f84983532f8a6216aa996c53d0b1a16ea995c7d92653245c48c932790f20fca992c3e10b36160c96d9311121a13e448788bb0b554c8e3ab83db26214c863ab9310a63f1674980531d8842118a91dd23b0f754c6e487890ca633244445384dea62f22a446189130f75229e47f88a6a62b1624989c4cd0a4a137c9209218a62316643c992db0fb24c3e486930d921e246a985c4df033a4c26452890f10514c1e2cc879325b62434487884112364c160f985030fb14c0e452890f10814c062a192eea5ff137c45388ff106e07a297ec6150fc14bee3dd85ab247748ec48652f98eb6168432085e10f4e1acc3f052f78e021eea97ac7210e5a1782979c8c3108d4bc64878834a5df163c2dd52ed8a3e1e22975c77125d323044618902a5cf0f64972d22525c70fcc970c83f25bf246443c52dd8b421d6c3f152db8f261eea96cc1cf244a4b5e0f492d5907e246441952d38316488234fc59d0d3d4b463ad8737259f14f43c44233806e08ca966c37f0a6e0682965c0a324d9189631286230a414b2633786c284ab08a43128254a58f010406952c5920620be461882ea587181c275874aa58317e4326529d8bf61932157c5f90d310356157929c81a3034400480d4990b333c1b18c84a4f71884337927aa57f1bbc2fc861b0c994af63038742a577198c15852b98c364a5202fc0f300be148292ec50b0a1a497295bc58d09e14ad6054827688170fec205529d8082034c94e83d2a567028406952b1800e03ca957c22d06321bec171488f916e223a956c7c307a51a163678684a557109401152a987f6136420452a78d9a1a5a952c53b0a41492602484eb02e923d6370864e84ab019c12a47fb809249223c7c7fb11e91e1e3c3850d0f1d4a8e0f081df00454a8648c88f88fd71fac00247ed8fda001294fc8f711b54a763e387c101414a6e1fd85f309b2102a46cc227008e0ccc12248618a7613c2418c90710c11ffe3ff88308fef1c740ae87f711e51a1632b860f0d0a170c46c8907118d1f2e3e585690fa5106e1ff841aa533185432752978c2a1932478c88d0fe7238c478471b82661bdc44687f3104623c438d836d02b50aae1138043055608f294ac06104a54a4e009817491bf1fec46f526b813649ac1385291844e012c3058242a51f236434348cd8b861fec466528d8802018c244861f08554a2e34b92898cca199c2be52878df61d0a942c227250a09042e285c724f54a16003800904a6173c13b52838cd209da431c7f310c54a0642b880ca4ff0ffc025860b082d49f61ff804b0c161062412c53d09e51fde3fb882490af241c42b527b84a6004413b527991ba204645b8810a4ef203c93ac8f7111549ce113804b0c160902938c8db109f23dc427526f901a221c0618157081549b63378276a4d71a1c42b890711b11a7e2c685390b711a6e34d85c70d3d49a640a9267923220fa07dc6030f9103e607c801101f5403e933900f061643f2933c309061a40ba932c0af0af9498e3a8877324c30fdc92fc8fd11fe21f292ec59d0b6a1f842bb848aa4b723ac44a52598b3a150425d85b88cab30d461f86311879194e32a85c50ca5495e2ce85430b7548de2cf9236a4ab088410f82232189494e05182930195494622884410a41493e33786c48ce319c413b524d8762492e3d687ab0bc111960ed802284af108c212825688bf1194285845ea4930ffc2758607083519ae336866b0af9491e234857d0cd6124a922c549038d490e2a481c8a48322ec91fc90f114948f641a923b921e22ea44ec3b906e60fba3fec7fd113948e62a0859d095a48d42b385b689fb140c27e87d8a46f1084248523588421674256848ca4671ea43f246c98f461f42363c6c90b9e1b1a918c59b0a6e05f41bf81f7245f0684916c83f1232209a915c54b03910eae3ec81cb908e230c49041c18396143c0e043a9875615ec1d45229831e076410552278bf6192a912c59b039e4872911c68d0d2a1782910c1dd0409487e29b836d0ee148761ec9214a4370e1c0e252198b2a14942c085aaa42f485c1b2835f1a41485e5a3835b166948560c281f281430284052857ca42704f41715211843e08ca907c0410199) (ReplayFast.packedGroup 6 0x309c6168c250b2a16141b7883528b22bba41ac7a310c221bc61683cd184a220c6438c2706de0ed42a5897925ba30c42c2859507be50ec43d8881121e230c41a88c112f525e6430839110de30b41e68c2512f2220a4bdc5ab243213e4615932b26be050c9ae49798a9625ec4bc83ed059e1d6c9aa89a38f0a4d0c97c4883990e309c1b78595076a5114617486f90c20f341da87a3190e268c441886f19b2161458f92dd19ba3214589837b270d32161e683b50b0a510458fc595190e0f541f58cdd190a1d5c1fc943d110213ec9bb486f93460ed4643836f10de33ec3d18c87163e519496e8d0d07b6515aa32c3d507d63434a2bc757030250f612483f906aa340e9f7887899f721bc64389a306de0ed43d1854b19f64b7468683f910f6243c41a8d0327064d762af855103d1340e0a1815726be340a67dc86f190e268c1b781dd076a0f541f58d0d04920fe443c891910ba0b340c585a3041a080c06b80ed05921abc67d486f9346321c1b783b50f4621bca2b92dd287a16549ae8b24a8af0dbca1e836f07d62c942989456a8c7067467cd39710f921be2d18cf90b0a16541da8c8706de0f5443783f2a6bf133c9af546189f613e41aa545f86fa511aa2ec4cd0a52055c389858909bd512e9ed83f8910721844d183cd076a321c441944b190a3364589945b8b2a1614a2cd443265d512e1b7944b1a162c7c29b9457829a51560c09453833a514641588ff289f21f41fc544d87b60fcaa25c36f0b2a512c9ae8b22a89716541b79444a89316549e293451139220e43089a3079a0ed44418cdb190a511c66c488390c2268c2d183b5190e0dbca248d0b19f207741f588831a19512667a94478b2a51169e294439182230c44083f891d323ac47449a393463392976c50f25d951062d18cf8a87f1d743208784999f14843c286490855268e1e68ccf190e0d742ca81dd13462c549aec14d19e306049cd49a393460b32430ccf110c230a293dc59526b9337e20684ec90c321843d183eb25ba07741d6822d075e50fc1c68c8706c616841eb8249226249ec91948618f460fac96e8ce519ce1654643852f287e0dac58a818110c220ac47f88bd274921860ce81a1028605340a78075199e338c66f84cf0b221cf4430543f87d6168467cd2d3041a0b32678ccf919e23382a1dc3df07ed4ea61c187310f9650ec3c4535f8e5e4ea2678ccf126be321aa1ec3db28794d7e2c2836307b64d7a9e6c52b27994eee2678591277550e60c585a3041a080c0e481c501ca50e2437c87911022464461886f118216ac27d84f919d950f62c2935f8b321d5c12483f710f2220448c88c310de23049af8354a8771a3c34493949347062c64382490b46268c106820301d2093c836543982be4fd2684c919286d33b6124835491070f542cc8751190e50e448c89170fba1a84437837d110607fc35386af07ee220446188c1278a33ec684824906aa13ec931863719da12bc91b48838316168c101888305994d769f293c4910716643a88c872872246448b87dd06fa03b435783f719f6220c9ae93c4a8730df4a1bc87907ed50d648f943391d6217aa18c26d07614e462cd9390a85f133c9dd542d8ea21e4c1ef932aa8271dc4486d41312194dee2cd80db26f60fd2a15d31b10f54ec62c5814d27624da40ce43ab8b320eaaa0bc537282d50a629b858b099a053c38684df284f4fdc3b8532b8b324caaa04c4cd029e5022a12c16b02c6008aa11c5910fa1508638087caa83f111c290541d8e4e1782975c52f24321c4c975541b87720fca9e1c5950b061e4c9e15419907e245c0f9855f0fb1505e0ce92c50ee150560ab85890e264bfaa09c90f11f5504641d88c31225503e2c4814f02fa4c2a1d5c3ab03e54f562d093d4a81b15a42b583aca8171334a04c70d09bd501e2c585370e1a4d5aa02c1f328074b841fb54018b3a4ffe2a285baa7fb4b7c1fa53fb8112490a9fcc59d27814fde91f88faa7eb020c03e8022a7e71c4c3b853f18ea24c4297dc5950a5e160c97d52a1a5420d429f7c91910dd4fb647d8770a5434a8443753eba67623e29f4c41f115b24644568504a7cf1d7c3b085e0a7cb4d141fb53e38abe4cc29f0c53f09e14f7e2ce84b90a8216da9eec2ef20954f6e4428882a7b3247c44dc8eb11354f5e0a7870d26154f563ce87e2a7a701c40d053d18e7a16443e653cf87ae0fca9e5c1cf0b364f2a9e6c14f03394e4e2cd83e727254f2e2c285ab1172246441f93c987c648529e3c70f0ee14f1629785850b554f0e3ec933d0b554f0625f85bca77f0e3484a4135869e0d5409a82dca77b168c1f59220a77705a427853b98a6618c43b945a78a5a128c2d353b789a615f29dac61b0c9d4ece25b8490a76305341e381e8a75f1a243d087c8a75b17fc11f53938f264e4c90a53ab8a5a12942d453a98b2213c29d3c919122e4cd29d2c585265d4e8e43c88811232230c41f88c126be07ca95bc4cf256d4e86997817d118a07cc424c88510914e7e18490eaa73b23fc438539b8b0a14c4997819d273322f49cbc8ff10554e563ae87590bc14e4e0e59330a7234b8c0f9538f921e24343de538d8f260f049c1538b879a1f329c4c58f0f461f329c3c3df26dd4e1643c88811232230c41f88c103e6154c2d5538387b64ca499a52dfa5be245a9b7c5990b0a4dba9c0c6bb09154d369a6883e8f4f)) (q (ReplayFast.packedGroup 6 0x170a2b0c8b50ac114164598504901722bc28247f99162141204ec80b013900163fc80048fe31fc400247ef8fde00122d3c5950b4d53860c281f38b3607caa6fc5310b5316542d4413f86321bec09f82e2a9bb062c10247dd8b321f7290fc755243d48762cd921c99bf164466f52fd8b424bf2a35c54928d54b4e2d192d2a5df1684977529b806a4a6a95ac22b25694a561149294a59708ac96542578452095a338c22b0ce148ce2d09232848b089c1224243844e090a209c3ff082510661ff84188dff134c37f414189aa050211fc227047d09061138240847b089c11e45bd8b3a16f22ddc59d0b7516e62ce85b88b6f16742db42538452094a128c22904a1093e114824e89eb133c27a44ef899e13ba279c4cf09e511b6201846c882b0ffc20a441787fe105a246c59f091916fe2ce85be885710042154277845609da247c59f091d122e2cf848a8923167c24844938b3e124a3f4c5a10fd11f862d087e08fcb16843f242e3845a0b8a909c22d242508262d182088407168c10152218b464882102c5a30409081e2d182068fc716843f147e78b421f9aa6dc79d25b94d0e3af9342a57308a495c5285851e4a12914c5a3245153660c481c28417168c10554d788461482a6ac1f10aba11d2a69c4210962118aa68c01302e5533e2a394cd8c921e129f5d3eb0ee1532e01c808aa99309247744cdf899e1ce466f52fd8ec24bf2a63c7390e4e4d4aa62c68927cd1f4e347873b0fa5530e2cf84210a415306182830d21d952fe0e281c902c24fd29a5c5a3269552b62248520a6331c5c98c529f829e33c62ca836919e1222e94f888aa8331c5ca5648938dba50644495319899a162c1e39318a97b22a448954bb8b460f5496953198f76055c98c54b984924502a5bc75b070652d63c4878d0e4a4be29d2c5952749225647584ff112a10f2a59c633250552c607294af81d2008aa04c5370b165022a56c58b078e3392a55c18b277916ae2ca85aaa953073c67d54a7897a02240e1851d08c552961b594a38eaa1dc2a50c90d0f75527e9b58198a93b06849628772a937083c0e25393839e4e4aa4cc59d041e4b4aa4bc7510f26162c1e3870f28261eeaa4ac3e52785524e1948384a923166c0be81f2a75b089c9d6548f8e621e22a46d2df07ed522e0a1937ca913050c0e254878f421e7c2f0548591fe224a9e4d3c90f0d520e2f092f50eb21e12a39c68f28e5520629a81a0905720ac47f887d07e520f6442883ca8f70ed43e654798b1e2c5aa39c6890bc151ae0c5820d0112070a9e0c3d707ed4eee2c793dea7170cac19b81c4a60b1dcc47c89179232166448b87d8a6031674977523186c60fe2683d2e90ee5335698284fb09f20eaa668c731190b0e0c3c34b178b3a08449e0483f8eaa1dca41ac53f2775137626684dc89e320d40f784f10b3a163ca35883f2602150c58b44ed89da103434c4b1d87720534a29483f907e0b3a58bc5b7114b04bc10a483f990e3384a35947b106a13c42c7859d03de1e8c9ef947f0a1a148c29c8b17107e0f343e687cf0e02341c37287e0907f0f743d19473107e2c4c66e8cd10fc201d435d923101c6335241fc1cf0b36227443c887b1232243c41f88a503e632140be8b1c9a0f2c94a078d069a1305342c4871326152c5e278883503de163ca35947f0a72148c9ef8c8719c251ec3d183e1162e51e4a39870127152c5e1f092631a1218dc58b547399b60ee4a39547f8b3a16ec2db947d897e0852a3dc37d06f62c8aa3ccb23281e3412a3bc58928eb053c98554738b362c8c682814d0b124b5aa02c59b280951c62cd83f710f221f448c88ff107e23f40f9946f8a061dcaa36d2f110f521c642188ff10e233b2a35c4f10a8a16742c785bb04260b32a34c41f0879217e475885f0591519e44b8814a8cb23f4a0cc8ff11cd32162c48c84a6bf050c997c53d26bd4bfe1ec93a089e320d427881cf0b36321c1b1921d07b2500a90ac58925fd33a6113833c99cf1e3430c852099cb055c97f46e18dc21e1258ac75b0f111b8637083910f9513c66738835039e166c3d18ce50b0a13c458a932f19d222e2278c83519ca339c0e787a30a9613c4674c919107e33a2671c15703d113c62c288331172486467184cf0e5e13c2674c59b2702485467483d525b94dde19e9377067d4ffe17c82f303d1339e41a8c8719ce4ffc68583dd039e5192684c3e10ea20df42cd817d1a125062a32c37d28b3166ca01921c8feb001445b87f4a8af0d8c1fb53ffa7fe33d2a22c8b92883246441f9224a74316140e7859b27414eee39e93baa4db08ac936543d82fa06729f0c4cf0b224f829ffc83519ce321c1be83dd24f54f2637087caa70f01bc0d044f18b221f3427883b5028607a29c0c59b07ce4852673cce719c94dde0238240a5071d541b5877299cf339c41a8c318b0a073c2cd8c311de722e4770c919107e33ee2cd93c8990b13340ab871309bd30c629785aa985f10849c04c2b8a3a070a4bcd25b105920d641a8979185122a646188a8984f194c85e481f910a207a612d39710312c7e7958ee104ba3bca44bc919112d25ee3d183cd0e621f324bcc97904220b324bcc58f0b3a0b3c2de84bf059921862cc875110c1068e11592828333068c27d819891830f9467648838b1e21be2ce820f27fd218635386dd0fba4cec4724835990e21841da83cd10de) (q (ReplayFast.packedGroup 6 0x2a4011561b8bf21f2a002c0051122101ab0cc7932631585e0e78cfb24ce22e49d25615aad211e2b09c35f261558462b385b6ac1f1cc4b0087caac1b054cb05c35f03394e1e1c09386ac13028c13b5607aa9a22e2b02c3512c074fbc41354cb80b6532ab00c6ef0f0d57fe01f841aabfb100c2be55fba6ea48629b0c3e926c157e62c085a8abef1aec24555f5a69a4862af9c1cb0fb952563ab9494abe3147c10552c580e24b12af7c3e326c157b693394e0abd719cc0578276a7c724749f155e980860912af3c7510ee15796974921eabc722bc4478406abc31ea41d6559181ba564423b55df81ba07c2aeec241000e094aaedc89110a9576635f86bd0bc1575e9be93790f92059c9c255d18fc21f8c35083d52ba211e2077c1db01de080a9c0c1cf270156363528793267656343ed80d707aa0822aeac1cf03e5574e2158520a7ef4fdc3b6555591322474aaa55bd916a52144058773087a05e41ac95bcaba3227c42481f4ab2b56540f855cf8b1e25eaae6c0db03e9572e2fd92272b9317443a155c79092241291ed5b7247a16aaae2c9032b874dd42d555c1831a023aadfc51b08c556f603581c8ab77108424555b9a696491aa51c3612945542e978931b2a15530645a9485298156de0e781e8ab6b4dd42d654c58d1e5312ad9c7590dfd56c6286851f038556be0228414ab5b147c0e255ab8c6e4a0aad4c7a3079a1f42947c8b1251d569e3ad878ca96b1d6ca5a55a5a69a16a2ad1c79d2b431d6c3f0559f8a1614740e3559d8eae543a3a5c41f0e95566e305841aab33226c45f559783160722acac50108e9564e324846308be146c3fd94ceab2315740f8558f8842131aac6d33b112e1e4c35287d709fe11e2ac5c6630d314e8e29c93a2a8130604a0455898a8212e42df5587880a1c049bc54a7a732529aac2c0712a5953be0c094eeab07509c26f5581808a105aabfc59903021d5c3fc89210fad55f623993d90fad55ee9cb926a819f027c0675579895e54c2abbc41f01ba55d493554e7a9ce137aabad485087954f6a9e93ccaae71e8c3e452c58c624b12aafc7930ea2557aab8c3eb2ad555be046956d802605b2ab5c7a90fc555a644d8844aacf054c98555658f4615f2ab1c379033a55862818770aabf1a943eb555d8b1e16daaadc0410195556644b933b2aa9555ea2e8713284d555623995538ab61f5aaa8c55f0fb1553e207845caa9b499c99d93e3a7c64e02aa5c5e12a9311a435a848aa92f14dc1bc9496aa8f1e4caa2c7510fad0e9e1d3857ca58b54b4962883eaa870f943ec5541829e0db49f6553f803205b2a9ec7ff124554ee054926ca4d7210c44c926aaa7354b4962921eaa6f19dc36d55358ea21f62a99c6af0fb9522e380948a890f19ac243846c907f0db441f553188421232a97d43f290e1f32a96c18106da0682a95c751278554a620f8474aa4f00fc20a5525813e034aa91d2f303ed54862a185b6aa3f142c2db551d83ba082aa8dc5850b56073c45c926703e154662c0871329f923b623c93d90fb51ff63fe88ecaa2f04ec101551586da0672a89c18f004554463a8950f8f261f62a86c1dd0405542e9ae87baaa1324443dd55078c521e2aa82c607082d540e2c785bc8e971aa423c47458e9617243a253ed8a561c342c384df261648fc28193ecaa03150c2df54ff8aba11d2a7ec5a92482137aa7dc18f028153e63108252a9ef1e743f254f58fea22baa79d49125e62484a78c6a70fb953be1b693cc8ecf1d9c28254ed8a8216daa75c431115953a62fe8416a8df4e5c45a853728de4f32a04c537029e5024a73d30903355306a60876ca9cb163429c85b6a9c71fac41054d58e1a487aa63c04b0c160912a60c4ff087552fe3ce87e0a96f531c3f054a78b0a537a0b5d37926fa05ac20b544da7664de29e2c51b0f194ece02484168fdb1fb405f47ef8d4e0f943ee47ed8fde203a0a3c027028e01e43f68802a757108422d53078a7a4c1a9d1c58d0b754e6e01f93858c06105a9abc03b007e13ba02ec05d0a414d0635486daa6271c040a184f2a60f16342db52d78eae1f5a937c3fb24dd49ae2cb94d4a48f14fca5f44ed899e13b258ec371163933962f7926a985f152ca5b49198b123392487c595273524262ca9384920f166c96b48ff8b124d5a47ec59527451c6e176871a91ef1524a5348c18eae2302475c5812625238e2cd934091c30f0498348d786ce513246ac59f248d232e18594c0919312bc61748c78b3e4eca461c595275508ce2fb8232916f16549e240958b460252442c5ef081507d62cd81f48b5f16542d742dd844a0b72138c22304e1101e1fd840688130fec2044237843e08da23ac59708e9137e26684de89b7133426d44e1899a13822d6c5950b591f662cc87d883f3166c0fc41f18b3607c20fbc59b03ed1f6e2cc87da8faf16643eb47df8b321f7a23dc59708f511e62cb847888e7165c23944778b2e11da11ac21f046921b6442886c8ff3230c3fc481d9186207241dc8c310751fbe47b87ee900b23dc40247ed92121fb2444c90911112136484884c903723ac40d480b91fe202a45ac8ff11f90276487809c90d3243c43446619232198242ec91910b921de43b88d4912321dc4484807916e201a411c8e3104522c648388b08fd7241c3f548b3920e2382330c8d70cc1170e46485c29163231c2e148af9196) (ReplayFast.packedGroup 6 0x18f2b9fc0ff01995cf62d085a307d9308e1f283e318455cee366971cae731e343c4864126b157e629295f8ae6f1d5c29293c2ae6b167c2d086cd0d8d5cce2a5878cae630bf41809100869f0d3c13382651e3d0d3e882826b1db10d361a7850306995cbe2a3854b01215cb60d39666817b00c4203927701795cae0149210ae5319a414a92b4a4e317c4b9392710d0d5abe30785eb2d5e5c9e0179210ae4b113c93f501fae4a407c18390e4ae4b0bc41779008ae471abc3ed5721883e125c23a571f8df60b8ab6dc039021e5b6ab8ec6630d2d5c6e801905906024252b8cc53d0b221cbc9bc57178d72109c2455715811223dc0e186470a3a106c22e57138bf218043c2413b8a5a125c2d440a78276029c01157118a5a16ba342c5e50d095566296841f092e1abc2d7955911715c3e03087e8ae1b14cc31894c0ae1714fc041816703855c269a385aaae0f1e2c0e390cf807e17f422a841685330a6402180d29ddf1b9434c4edd9dde43c4867825f1db93bbeb83825904ca3bbab83cf0b04b644cab82c8e9117d5bee2c8841aa563003400d80d2a2d7180c30387ca97c32f843198b94973f2e7c3188b94a2574ac406650ff80160332870c157202d3c0e763906904b64142773cf0304d209747734f03a256096c78150d9a092417412e90849f2b06d40b84f779eee438c7c0828722dd3dde7bb828104f63da27bbd6fb22053d867ca90d91eee09fc7b050d9850a43627cacf9521fe09f48b54f7f9efe0a0414390e09eff3dfc13d8f66ae070a148e55701800e004c0b756ff8c0a0902a7ec52529f95bf640f88c49a0f0dac68356fb9f3209f48b756f98c1208fab7ac7132de9436614590d8adef010c11e40fb8b221ce407d9378adeb51740ab88ab10da0c42b79c2f720855bc67ac90bf050a41f2b77c2e920b15966b2c8772addb092489b4d078a5e18cc68385aa9dc316140e795b71dc220cab75c01902e95ba605096b5019550562949414adcf181411f56e5808205d20f6c621252907960f2855303d95b8e29785aaadc3164434787390f915b7e23b854f0b515b7602296db813e0332b6cc755187d5b5e023804b09dd5b562e985d90d895b4e2e386c48fd3094c3b086210fd15b461ea964b8d4248caa71c1850eaa14bc1f3964b296f581c2d543fd87c60576013949103ee15640e781d703aa0144405815d07fa538aa45c7cf296e1f321a9c8b5272e522a110c221044a0d4ab67c8e90db55b361e481eaad9708b411583a8ad93211444d88430b36037420f880b2d8f155423a56c58a6e0672962c5372589522e29b948b243d5b0e2ad8472a917522c0ce56438eaa590ab5fd3792d7e4df2b60d37d26f204f4b5fc04902d95af62b4856b075d57ce1f395f327015aee3128252ad731244247851d0af2082ab5bc53b08c55ad6020804509dd52c6b4e94b0a96f1e74a6294b6a96352c4232d69d0412081c0c88464acbf010cb2f56b3813e03daa53d4a727995ac629885aaad5f18f4b56c87710a957d60c281cf07ce57d40f956ab83ba081ab54d26729515a9e287851d08c15a9690f92e927495a8e21480eb09195a862eb8746ad3f1d5c9e1569d83b2063c102569b8e2e23aab4cc2f306a15a5eaed8406a9f70764a7d4005816e0012b4ac63d00f25a4e40388d2ad231214263568f829a588ab46c15720055a2e3809416aaaf14a4aab56898d261f3ab43c1cf0a6e05341f1922ca617054c98556858d4a1f72b41c0db0211544e0c89512ad03053c29581cf245959fe2a084bb08c559f60a69002a7d3165c9f454278e1a509ab3dc541097616fab3ccd4b0c6234a2b3bc14f200559d631890bca8eb16240c09474aa871d54aa15673839e5242b38c6930f95561629b9584aa871e4caa15427a84e136ab09c1532c2559be2eb8698acdb4bcc439566b81c65856b0a81f8a617161c9855317a62e137ab34c84f101d599e09c8192a9a3001ca685665808e598e304824490c318c4430562bac560672916c17d245a5242b30c5510b554cf63ee933d0b5159460c2818115f9593622b84450a41185e30c86170a4159262c084de969f14942958527169d586e2fd961aa73f5924b26939f232d593617982f722055926891964923c1415eb269056ac5f58bc2d4564dac9a0bccb28565f8c0a0ab41225057a13e415c84354bda97a4b6ab2ec70f27d71e4c9f587d8acb71dc4b2cd2e90b51595e29b88b5272e1dcc281819cabcb14dcaf25655875a19c41d45653801209dab09c5872c25415e1779056aca30c24824564dac9a4202b27c4b30b79593617b904c853b0a740d1564b8aa615441d5564985de4682b23c2750bc121d643a8922ac8b14a438685872b05590e0c09416ac8315042dd54298eaa50a2b1fc4a90b5958f61ec818512120fcaaf2c5830e1e57942d5563babfe116ab1cc35f276158de3f187e50ebe53149a996358e761f2ab05c14d2c1558ce31b8f2cabdf0614af75631a72e4f32b17c917117158b63208786a4834904a2e4177829e40aa0b8c177001605c2487c14f121d58ae9cb88bd243158a6acc8478ac4f1c343b856258a8e192422d561383021c5cb0956238302243aa79d2f90f0d539e3a883e929e54ce60be81cf0a56053c2c494e709be228c4559267107a4ce40f85621a7024bcc49083e70eae53c2981c1f32606137ab0fd31b0f75001605a8004ac3b)))) (q (q (ReplayFast.packedGroup 6 0x14dc43c887d27de22d49cb8351243e0be40ce46d78ede519436b585d8b9a177c3a1585b80ea0682ae4c5c52b9161668d2830721e9407e80f90ed231a0bd481258318b8a60c2c2bc5d30bba1d8c5f058558c2e192a69ec70d1a7945462e984010bb2100c8a858538b9a175432655838a52560ac28c09f3099613e14a869aa5430bc4950584d80ae03ca711ce4f1c460bd4734559b8096566ac25c6e30fc161260498eccb08f45ac2094c25984a042ac22c5c70b9e1932c21c32d3083011c121583f8ee223e4933933b2aa25242122c047048960f6127825100ca1892c1dc539256e541447f5839889e4d5c20b5837a6761fba952c425254959be2e4966eb06b18c48fc54e9889a53a2c19c13d062e0b8aa05c529281560c62e78696b05f1ed4901582d896a11b2c15c5c70bae1d0a23ac0dd08e960a602b808ab04f18241508e4ab04b0a8c34d58238c0e011420d582185521a6ac0fc5090af960762e485d70d2d09163028244b0371d541b69417830a505ac0cc273075d605e3048242acbb1d44b2e581586a20d5416e86130b854f8e42193e2b0270db43aa88b5273a487c1a8870105ae0cfac08c79d0f9d603e2cf8421254955e6abc8dccb01b1d14814580b8846189ac04c68b0bc1601e35d879d0fc253143e7558f88c2563c22f580588425e42160c2c1021149962d087a924ca0ebab50c5c72d41600e113833a89db14ec27658018abe07d2bffd35703855ff636e88e910fd5fee31895bcaff30eec1f9939110f6157cbfbd31b07761c3c3dd57f587be5234a8857f3830a5faaa15c3f128561ee2bf8c7510d4e5d361ef974cafdf001c00480f2afdb1504256931cafd7036c1ee9403a80607dabf4c3e1122e13ec93157e787ee340c1a857df82fa1d441f097df2fbb499c99d97dcafcb0edc1fc57e387b20dfc930921eafc30f849c8855f26555f7e1bf887907e60dfc29b88f9104e1dc41859792922f1d441f083f7280a21e42af8916afbb0f84a9a855f29215f6e29b837f0ee5527629b949cafb35f64387870d1a355f6669187131afd2f8620084d10a412e7e5f08637173d5f5e06380c90045536629f816129b15f5696085f92ed90b7e16f8140afa7171c2e78650828306240a055ad8a1a56b2be8c18d00d15f3eb73823f0c121f22be6cf2123ce09a48844c2b8a1630aabe5c46308ba17f420d57c980ae00e404753f38a92486a4b2c52927e5218e4b189650045170e43185c28edf1dbc27c8774a6231d441f09310aa6312c4a9857c78ebe0b8abe2c541095a16e2be1c599267622b42ab9534af8312d42dc850b0a1e12342bc8202a4e30a2c9384d078eaa341a985c7172615582e0c0960aa70f14dc9c355398a6e54e2055c567015554662979518a6f70f749bd57978cd25e5a3f7c7570fdd53f62c094fcae630c14b98483f8a6e20faa96c5372a5956de2c295b691c3073c47057af8b425eba20cc60708315cb602c972c8533028c14c57bf807a08f2464c543162908ce2d088c8843f087c11948858062221247fc53911fd599619c9664af7b163ca904cdf8a76337abddc7a32f730f349e857b785c24d0a9ebc58b27ad5ed61b392e6a63314a498c57b38d4a5b0c3ed523d82ae48f2a0cc7610ebe1e9c9a987e4a54b133c9524473892e107c23944878afa02ae0558486a8271d44a0992daa63350642af9318af6308340c581c926964fd291ec5810a4a48f2bd7c4d10802152c3ad8520af531cc43e553178e2e4c5a88cc5390b1a4de2869c4030bb210042e984b52f512c7e88c8b1f04c609a486957ad87fe17742e5853f09de4de40b48742af57069c29057a98d86122a8a8c6c3092515ee2bd87cea2333cac8a8825b22315e9e1778ee6a4875a9c92157a58fb25e8e28181f2af4308bc7b082891efd0e861d0857caf3f1e8c3e753038b124c0abcec9f5092e27a2bcdc4b72bed5c562a49714abef100c20095f6ac4b0ffc2009624af3314f4277530382ae073c981537187724dc2bcbc2950d314dc60ab9370af2b1cc42a5838316295e4e1bf96c4af23039c235848caf1f5c7434b86650fc14eae25793aa91ff163427744eb817230a220cc4eb08311efe29588fe8f731ee42a887beaf1b1514977578b8b0a52daba4c1cf2e91581eb0385acaf1332a41f38c1aaf0f0114bc2c60308355e0e035810cabbb186c2ff95dcaf03036c06f8c6eaeff08b411583b0853b028c14e54cb8242532abbec5cf04ed5d361fb92df0fb95bfe48483f69d0b010cb7f4e598bfe392e02182409c83510c90c4e0780b604c26fdce411bf609fc7034e4184fa0a2c72c4df79bee39041428e4a9cbb397413e8e0c9c1f38f4ba68e850236383abbdc11b01f15de637b82dcaeef00bcbb44e9585163a5210dc59d0b4606ec095821aaeeb17fcbb9c03d048101de429880700ed5dc603c976f900e214abb6c5cf0d315dae01780992ed35d3c11b549d82fa5272bb3c02f046d5d963108250aec70b8437f575f8c360942b9ec061049d3a16b9e975f1d095d8632b8686aebf0f942d085a32ebe0f5c62a575f8b3e16841ee80e31af15d7601d808eaeb7016c129575980b6093ababc05b2eab186c129456f8ade158cb44575385360ec2260c42d09815d462968d54ae9f59a405d574d8b3a168c10c574b8b0a14b4a5b57498f263352ba3c3ed07595d1602d94f8ae8703fc07c57418c1e) (q (ReplayFast.packedGroup 6 0x41b2123c1ef07b2509a0efc15f03bd03869df9885033a03845dd836707b21d540c2896912da022447b8bc12c7621e443e926727de22d40fb835512ca035c071824717fe2fe42c894d9009a12c421081312f225f44beb80d291ef0d9c1ec87a3106a0f345ff88f70a52301c1b3926117390b7e29782deb1130614b8ac3d903ed23de04490952e2a0594ad888f70dd21f82b8ac4bd0a920224b8a97cb0662146cc3a87ca809b15240b3804c97bf0e1c84a4bbb97764efc5ef42df90f2220499d937505bd4bae3a892ea97772eecc4498d4977703840ce8835312648545dd58d5a432365ac59c87b25e24d72b82d34d116d501644085532b854a86b8286dc81c3067407092a12809625e1b397f0a7f3163c9fc54058b1e496456d93bf839e06141b39894a5430dfc4b5c765277d259e39e92b683af4bbc28693d4828f1c0495b40e1b12e2d5cc4b80e106fe0f740be9405039e4a845e040e185ca625c1bf853702fa03fc2cd83dd280a0fdc0eb81cf10f221f44b3896b24ce4fbc9cb81f7287a06843aa8ced01c2051ac4bd8b331126352c49c3730a5e0f64b1e9893312d635645b8adcb1a72f1c0a98c04b1a305f4c4a58cfa2d6106aa11c73d2845067602a819d1ad5632e2b487e2883b1b1c86043fd87d207d20cec19d00aa166c1fe98cb167a358c2a284cd0e1a14a4b3d8d51282e359c31881850eaa1db447c9267115a107420f8d61096a16e42b383e3091a2f2c06b81cf03f163361b586330eaa4a0c47c93ef19d9632e9d183fc9a0f359c6838c9ab193536401158c78fc25edc9a94ced830a0f8c67658c58c0618049bc43fd80aa0ff4c62836b19410ff61fe81cf00aa63143aa8ca110e306141f1887119f56316c6083fcb1571c3ca5149798932107c07198aa833f067c4bc9468abcb01040b7419d833a01546b554d5913e21240f84955859633820cec3fd02fa01540ce93d70702326a0cec0551ac64e8c0ce80551ac90ff602a8bca833b585c02a8bd706da14dcc4588bd272e22d445c926700aa25540be859b033a0684af294d507f9630e1f48d5e87fb1d541fe58c18a5e622cb5488b8b17b62f448158bf923a22d43b6530daa224c34a0558bda6ea6272917c17d245e07c20acc58702b1589e2949626ab5714ccad558bb8a521c34a5258b587ea627ea3681ea85bf5984a9a41df83be0b7a02ac36700a951162a781ea80ab015490ec1cf28b122c645888ee80ab01545f95215a88a22da44ac89503e90156c40989f316a065490e921505ca01545ff921d316a627c29f84cf1c1e2e74c5cd83d049241b2c5bd2790d0d62d690e988117da2b74c59c52f06fe05f41ec96feb10b14bc1b383d92c8b0614b7f542787da429aa0bc54531094876a0b8195242a0b94c59988100ab1c342c38529099a166c3aa836707b20614c3394272c8a23e41fd803524ce4fbc456921d03ee088402a58b3a74662045f558b18a5262be3869866b15b03e47e158ab8d521ff211bc5f7046d62a605c81eaafc719fc3dc5417b1022b74a0b8beb0e1a5f8aa0bc37f02fa14e42c683d906a6505a026c40f26ae5ad4b6b804c908f211c0f958a7a4ba1aec25985670ad2122cc52c51b0fc16276297988aa817161ca05565d86e60f84b2e5215a42a627469958a386fe48b2c50c8fd07e9627e29798893115627690a98811779626e25d869eb12315142dc5215b11e4854c4d9890b1270bcc3aa81853125626e1b98db90a5e1d541ec818530fe0bccc49c35110e64dd49799892b133497c1f95891b11e48541b998910772302c2979897b0ce23e4481926726ea624e90e85530b5562461ee83f310fa22d4ab08db90a5e2422c45c5830b55596e297965aa80721f445a876ea42b6244c49988f06e648542a2869f0b1a622c25d84ad1576369c06e94028ffb1b743fe8478b11712546cd988b17e562561ee9404a42b36c490a8bf2b127623c1b998910a8a36fcc4297f315756246c47837325422d72c47c3dd2ff16236a258904aff30eec387837307e621f445a95612ff2154c9c8556189f65582a27c43b289d4af627792bd26f9622e1b39225108610ee3188533116a10ec27f93b8a6f7073c9bd5889918a4f6cc43c3672c75621625f85bea8b30f64a2c52158a521c4c90a5883880a117ac40c3c12f6948560e7815707724852c3fc52f06ce58f2a01c3d9030a500ac3cc3e130f161f60c692a4b0f718dcbf458798ea2245c27d9868b0ef061448b58758dca1f82930c63324c24a0ac39c603082546668cc903505ea4422c38c73b0e521782c37c4b329c961b62a084ad0b6d61ae319876eb0d349843b852658f5249941d786738ce611b2c1fc3672fe55fde1c48fd8a56f14e495b57eb8a821084256845cafc30dfc0be97eaa5571004955563b87ba0fdaac3c431101534f63878d3ca93b1d44bf05485895a10842a0963b2fd91dd630185f908b510ee45a94850eea561c21d531786fe14dc3a883e1307d49a6bfb88fa912b49a4084482da93a2254416525d8d7612ccb27925d0b6d1fc69a987e082b3054c98b405580aa07540eb87f110460562c33c75506ce1dc20aec5f90c95051e0a3815cb0cb050cbc958638e1a1eea9c7c87b0abe4e3ac30c3ed075d617e1f49510ac0b4e5ca0bc87d07ed4a861ec817d28ca0fcc3aa817d25420c2c17996052d894a863aa817d243e4a84a0b54658eaa) (ReplayFast.packedGroup 6 0x11dac9ac371261564ce29b837f0ee1051e0a18146b263092416458d58eba1d642f092f531a964be35d95a2b25b122c247842901e564ae2a58788af331d24bcc8742805b00b40f180bab2530cbcc0b59278f3a4d92c92c75706a9241e0a68906b2470f44bd45505912e499ca8259218b221e743e4591fa08646dc1809122b23b133c2698748a9e30f7ca78591b841e062ca86447788f211dc27f9552b2331d6c92b95010ad21bac3f0591781da5f0410885670ad61234c8ac51d04054f663ee93d908f55d36357974cb1ef0dfca1d45af893e4fdc45c98f70b5d63d60fb81f50a02140c2ae855f08f64f643ef5555893e63d427b88b92aa908260c5820f0411644e3d487e0a4df17bc9375911804a1794adac437080d360eada87ee9aaf03fcbda8d57094e360a804d02520520c24804590f87b664369fe9336b2170f640c281cf108d642625f9500b20f0e0ca1cd43903b25ec2c82d4432c7d640e33492b4b20316142d558f9829e241aac8c35b07dd55560fb81f509f655529fbc89724ce564227bc84527ee226c27b84788b5f16b42d7854f31f163fe2c185ac88eb53fc45c8474af830844be040ab8af202aab24c5252c9159162929644af93043cbe455bd8a6656f2667d43f199d0d4e1b68352add3133cb7455638a6e558aaebc5912bad49be018926ead93126cb645639830258e2ac9c5472b25530629994c099cb088c67258fd8b06230ac7dc6430f0963c619198eb8df61d22ab4c3e92ad14f1628593c4b0030d641fb43ab830a0eaaab4d267300263aa23ac0dd093e63c42d785530a9e13dc0fa956908e963e627d94d4b003036cc0058f78aa616b2a6ac0dd29aa11da42fc24910be2112c7ac49f29fd63ce2529710b1e3127c2d694ff11715e8e0719586ac7b0d6cb1e561fac3e21eab30d26726761f6c3ee855f2f4513f61f088791102242499d93752cc213f2c77c793077663b61ad9382b1d74cec93383e909fa4d82c74c8b90b594d36af7934d0b59639e321878cb1cb1edc17f87bcb1c7135426982e2b1c30efc1fa48b191621c62bd9c7dd09fe5ecab91c385162934e60718d38ae2b038cb8a4d599ab25c8aa91c53106ca58f26acc92101c6548a613c369118106760ce8c271ab10676251819cb1b701bcc6d43ab8eae0eaac6fc67f0f796376324845eab6b56d449058db86d20682457c7070e2a22bac6cc3e92e45635e00b801d080203cc24658d58c8a1e1aa7fc89724ce03740fb81f50a0253fac49c17d03ed61ae298988a8ec7036c163461d8c3a1d8ac02c4b1300957f626895fcb0070df4c3557fb895216ba6a9ca9d093e354abdad7b5153a12a46ac57e98c3e1b12beed0e3223e0a147b457d1894a125c55057b5894a128c5535791845a600a551caab106a2a8ab6fc08124895a2e411888cac8b160426d53c786e64f1aaf3c3bf07f1571e0718abeab8b050cb455599a39e1ed48fd559181ba56442808478ab2b07d416394331089561e3f087e30d420f549fb81f50aa615742d4959908ed4ede2f0924b276d55562a985a8aa0b0374aca53f7908a499c44d88b92dbd45362518ef3839e161477985a8984f128c6134f259e4a443c12d914ca4b34fdc26f419d893a354a070c76701c206742cd95872b8a49642998d651ac6163c2a2978d27f216e42668d6d1ace125425a87511ac2107c35297fb2aa94966070819d2a0a163c92c55c5ab0e1d9c070819d0b2214fcae295c71aca5e349fc869f06c235b46b38495096a0f9c21d8d611132247420f97b2ab8f067407085912a0a496692c8d50ab8b20d468b5241a4824862ae1c1cb03f1185e30b864cab0f30c46645505999203846188d64a9cf1d541b58ceca92306240af81c2a8e3053c26f4d0982fa0de46845419801a007c0b6476781c22cf40ce941927f233240e780e10ece35b4a738d668ecf14dc0be819d0b1e49640e780e10b36075c9d185bd1c720f5425a94911082210c424923f272e35446b18d610b12053c9e6841f0ece137aa0cc0e128322cf2a13c79d2dc2330aa0cccc901c2585c6b252278e02579a664c0e1179513d69be84f50a7649fa661d4190fc532f62518d50984f125c6b94bc197822c141bb8b2697830de41c08c88973f4cac4b5d8b307e51416023817482bb4bf40ae92270f911066024841881c30d9ca388b9f039e2f044b580e10a6606742cd94272a0a1d5461386311992330c0c283d9244a163c2a285b90756212425a85570a0a107c65e4c2781c210b43b29471184d5416a1380e128e22e7c5e0896b033a5e346618755244a571c9dc5471833a2e7c07085332f6a48941da83bd108613c445a86932842619aa13d215173d2f7e277950526f92e7e070842d0eca2f7c3298b9f21792f7e0ce80e117820f749fc853306ce59145ce4bc197be073c1be80e10c6e14cc5e04bdf81c210b43b28bdf0ca6501631b90bc97bf06745ef80e127f20df431b94052fd23032a02c3dd06fa18dc2999471280a0fda982d5c311014b363a892610ee61544ae252618ea24c12603c04704791ff620f84990ff92f7e0ce837d01c218dc21687650f3a2f7c85e83cd25fa586c3284bc187ba51c25ddc37f02fa14cc2cd87512fba0f841d588f9104e52442ab8773259a561c421496b86ce25aa123c37306fa0dfc58140e1a77e03840ce858f24b22f6a070c0e1048d23de766905904b6))) (q (ReplayFast.packedGroup 6 0x1d5caa9454f8a5e125c2a79721112e226c45c891f0b521544a9a454f8a5e1d442ad854f2c5d68b63a8955285bf0b7c1fb5a2b8a524fae386875127d568a60e7884707ea140c43c887b26764bc4d13d35d0fb1554e09d86af1172225c99d955308e568961b383d724f5688e1de83f0b443053c26e5a1f8b224cbc39797190f9201249c24767842e1d9a0ebc3eb03ad68761f093a0b4371d6cab55a19874a0e9ad0bc58928e154261bf95612f25229e453855f2a1168561fc8cf90331684e1e083f8b4230f3c3e65a0f8d5e1f7aa12d42526f968362c8857cb41715142c785b70e5e5c64997816733ce53a43c35a09a4ce5752d03c213263d68160ee818b041a0812d01c54b0706071ad00c18b041a5432cffc0df326d641e2a59906b3fb084ccbe43fd81b60ff2cfdc73721e967e60ab9648adfb5bf42d656cd81725b32ae6c3dd2b99245e0be837f122d19b6336846cad63160ca2196b0903b207444059f78b8a18543a48784b3eb06249a759f38a8e118ac20c4850d8d5e66304984107525af419186fb25225e62053c18b014d185e2ff8616b1971824c2055b58eb6632c92b50cd8bd256d2792c1dd0f520fac1d7422f845e43341318f24845f08bc1348f24b3e31d443ee59ef8a36142c1c1878cacc31a9cb30963a8d2f17e434b59eda3be45bccf5c2b722814fc62c3870d27e167a63c983bf27fa54d2cf3d3a303664adacf2c6a90591678e0c4815f331967863809388a68f4d1c9d259df8a624e9445e93972c1567760a192b6a7130f349c459db86ce4e0acecc35b279d47768ec91dd0d9e4752cebc22d04560ecaceac18b0405674e93b80c2b3a310dc05e59cf831a0172bb4c28b0be25da26bed7d91b2235f438b8d20afd3148433597e8b39b1d444b259cb8d4e1abc67e59c98f260f0499547d3879a1f4ace3c1812c1605341dc8827105222b497885590a9a07a2ce2c2df07e9670e092811304054c0e295817d039e055c483922d05fe4c0abd8d1a7220609648a0551783160724bd881172a2d616637487a483b7076c101582fb05e4812804d83d2281232e80488cb30b1439618490e4a31b0bcc87450eda1da0bb418190e6a1db43b417b918cb033008c9519818ac6b1a3cb1a5615883e126c06e9614b3830ee41ad92e6b37f01f404481af2ba5338e2c48ce2a7ef12849fb5401841a52aa946c54b0eb6062c2d1820f280215942b4856b0a4256849468202b37b083ccbe59bb8772161496c577b83fe5dea0dec1bd035a1482c25c1b5309566e614f97beb09700ec08b9828a98b17c414597268fe3163cc2547d38f3a163cc9387cf0fa61ca4a6287f0b36f14c49e159b586d621c2c6fc58b0792637acd9c35d19d966c60b89032acd7107cb3559af8c6e125cb2c59ada98a1b94a5f583787b60d9c93d53a98a964ea2a0dc35b28355fe6c1b88b8aa5714c41b296fe8ff30faca6d470b876a6692351c69332451986297952a8abb4c141fa447b89fe11ea0eac17d0a6e0dfc2cd83d90eaa621ca2c97f930d221e444085590aba157c0ea870b0e06499c9f787f9302a07dc1aa86a30cf20ad433059ab839e0f044235661acc221e2c25d84b2f7966a610794aab34f0f04cd2c367279d668e1e099a18f26662a104c3672781029e1078545014e0822ccfc37f2fe166761b8814d0772666e3ab999987b62e7accbc06704a566563ad9570b0971e743ad984b26aa1f22cc9c3d707de4b84cb359918eb6644a3d2d2f90f4a5682053c0a70409663e46293db278166361c1934eaaa364dc45c44fd90f213f447e933b09f25542a8ac1812a29662e1b29382b3131d441bf932ab30f476c881827f22dd66162c7869329c31e8c1e787cea5c70d6c97194e0a6af4d5c5ef59838b1a4d5cc1d55e387f6578a478c5f311e1660621a8406b2ff1134209597d8a8a16fa478c4d9255223c438f44ab8da211c4255597b8a1e0192cbcc29f064e08facbbc09b32eb1964138406584aa094c0328520b2e7073c4385971aa1a0fb27bfc0110012023a7b0c0110012022a7aecf611efe0a341418f5cb2df1b44bb0415b8266056acb6c78308ae194a019c5f5061a00cc11a596b8bd608d29b6c36526d965a6108967ab2cf038c0c281f6b2cb12eca765963842650029e9c53527a5612607f80713091658602b96b283b307641015917896a645acafc18d041a03a410155c1838a57040e0595d87c255a4a1b568b82b65a2c205595bb2b60c0417a9190b2b740ac1749022b2b3400c17a9088a32f465ccac901305e243aacacc30705de408a8cbd10320660bd48cb59579e3a10dc8e3595588461182ca9c325242565462fd87770e85653e009801901ed653647c93ef29cd4b06c1892c0b29716042c28beab293073c9a856598a5e5962ca3c52f2a355bf6b7e8108a5ef4bdc95b594587d60774ab592330a3e54ec1055943836a23da053c1c9038a015c01d80a6b28300f4c9fc5ff048564f61248c90b27713542678174afff164c2be56e18a7e059cbff541d8b225b84a0e87c8b0830ce4c20593980a200940808078b1ff179430884390daa18f2b87c1bb011557c624f98fea85f51740ab88ab107a07928d2c057011a465600480f6a31f121caf8443d89f6140421e47e98fd25c3c0c8820aa1eb14fca1750e9a1ea43a48ca82fb231d43d687a910105d2469287ac2e705de43d2c9bc8972676) (q (ReplayFast.packedGroup 6 0x699416d8ff31d563fec79d803d33720484047831b00b63fe41a38ff485b7699482c8223086610dc38f871b050a09e416d8819b3723a6c404c26f01a1188659a8825165d0b6e1118437085a1c7c38d828504f20cd416d8ecb0c423d5a16dc223086e10b438d828504f20b6c7608f4b0c4300f4d3442db89b21c7c18d8035044610cc21b85ef0e360a1416d9a5b1e910b6ea32826f824204a476242238e3e1c6c31f826f050a196411182791012206416682cf0c423d1430882b51e6e045c74d802b04c60b6a310d73d1e6e0af47aa86210dd6381c129481985660aec15c8f451eaa07b479b480984f2034413c8043048217141558327066618a420281210252070422f80d30022094c6558b4d1aa20dec760826320bd1fae09080d08c7f699482c42db85b6234444490cc85b7014c2f783fb0c7e63fc86695e3110e22443a787eb101201ec03c818105b60db40848351273a20623f9c8770c791c7e38d828321411c6ed32867704f2411c3f9842d253641d438d9071111a663c021871f047a0cb47fb488d8e3641c4d32904704f20c9cd31907b064e08f411f80070016011c01e85c50b9217fc7fb8ebf20ee2234646826304a6416a38dd29b20ea17bc3f9842d34ca411c33b827906b24aa483d88f30e3608f411f8047007a17fc7fb8ebf248641dc182826b032e2c0a479c67734ca411c3f9842d253641d42f792a920f609e4cc790730086396417f87b5048208f483b85c50ed61c7c7fb832120de1bdc38c88f3111e0d1c82d840700565d6c75f471f9cb241dc01a871ea55309e4d3186090e360904021998e8e371c6c19980351fed4a6ed3290471e8f09e4939471b86660cd47fb907b0e364aa23f9da5d1d7e6994823867704f249cc83a85ef00561fcc83b85ff275a3964120998f008e0cd47fb907b0e364a6a3f9da5d1d7e6994823827924e641d433b84370fe6011cb32823d20f60ccc196907320e21ed413587cb19591fced2e8ebf34ca411c13c927320ea10dc01585ef0cee3fdc38f998f1e8e64443f9800b0e365be411f907b0b92349c446c2f905c641ba38dc3350e351fce9399075047a36a438dd07b09b21c6a38fd27320ea17bc0219827047a41ec17284d9255222343f9871b20e61ed438f871d0ed61bdc838831520dd1c6e18d832720de1c6c8385a5db4ca411c13c977520ee179401e86772f7e5dcc304860b20f641d4d34998f1e8e0c6c199832734b969a609080cab4cf01640d7808a81973dfc065577982665de2d32c27f20f9698e13c96f8b4c32244404807ab31f663c7a68f4705063d4a157c6ef055d697e0da838eb4bb3fdc837907109b200c438d8884b4b71c6c2055a598a361e12d2bc107155d69563c2875905c5694e1998c06b4a30cbcb735a4f949202e456e5a4d832e13645aa4c0784f2301ad25c047048168fe83b82812135663ecc7907905024272cc7c28d050a41cac51d0c3217a1dac84a5793866a5be2a57cf5928cb09e40684da9866a598a3fbc1330dee0be43fb4a0b97ea511c6e28a0d141636a46dd83d72f2634d4c838b5f06ca52bca32579387ae0ee41ad94649b53511c6e2931f1b8e0f045068a0b2f262d7cc838d3506b636a2bc9d4471b8a4c7c6e383c106ca36a61eb94651b76645c6d494471b8a64246e095f18d8e1aa486054afa88e37145068a0b077234d4c838b5f331e4e92a32c58507e621e444093ef26ea16aca308249197120b60be853706fe18c42538071105a4f4aa23c35317e9511606e81cf0172042440a88172a0a4bc4a22435386ce0d4a9ebc0b91f150d4e1a9921d18d549ee10980e09b3b0f74c51435387ae36745af8bf506fe49ec6dd83531b8e4f5c43e939703025e4a9ebcd9d16be0dfc1fb443d887a4f4a9a3c18128c936765fa8d9d344a36ea6cec3531106371a1a9cbf50f5e36745af837f285236cca578353274536763d78d9d06ce68fca23435386a657c45af4353a68e36ec1bf83c103024f5c6d985390b1a0d4cd24c87d334952bea578dbab47f1c043869a3f1b6557c63d7988118d6083c6cecd9d1b7557360e795cc9b3b367465c54af9b8e4d1e6b68bf507820dfc9a383d71ad9517e0e783c10b0a62826cecdc71ada2fd46ce8c6b039e0f042c298a11ada36741ee8c6aa88749cc2794d9d97ea35b46e383c11b3a2af4a578b5f274a0deca214d9d9ada371c1e0945f1b8a0d8c1e08585141a282cc8283f91b8222049ba988b274a63cc90c85ad2be2148c5af8d9d1b6612546d4818b0c92691e21093ab301e55242069394a95f35b46e39a471b8a062c1e08a0d14160834c83934b1a6a0dbc1fc888126ea622c90c852d1b663674b85808929625364a579970b48f0f04a2f5a459b3a125c6d45a41a4be619aa23ccb90f5e511c02a8c6b07824b4cd2083d524f636ead20c75529320f5412483f110f221f49f788b52ac20d52a23d447041e620463554478782511c6dd5a3f9ada1634d1f92b7348231acd21c20f274569063d78055036646dad1fc7010e1e43d469a5a3d82d24adabc9c37f279a5e4c6d98143029a259c69a5a3b83020d4a23bc8491246211444d80dd0d4a11dad1cc541095a5844add44098bee1024aedd5db043d68de10e821903165472d1ac3d906ca5a02d19d5130a4167a61f099e8b463107c24d8478b45f518426f48ed8d5e23b2aa8d5512bf1268e3ad89a2ae43) (ReplayFast.packedGroup 6 0x58aa8cac531292942ce293871712313f5e1f497489eeb3d7c7ba827f1f1115ee2b5857a9e871aa46bc4e9b86f2559a703c53706f23a6a689c29f2f25343e2c893789a0b05f47eb4127824e034267fc0b915791a46348980899fb150c3c24cf38c1263c2674c28f2ee5336e01880c2976764a43c24ba982ea001c8ca4b2580ae3dfc07b4b2386da4faa546ca8d07fe5c6258dc69328412c66c4584f92a1d2a3629e8f42951733a49bb4a578c66295a544c03d0121295e24e9658948709248ac48d986ca4f023fec49d0d4a554238dd5fb1241119e67b8c2906a6084498f98f928f2163c0eb8ba919c20f5c23385b9092a33d4a239a7719e5119e1088ce103ae07743d1931f31f2645ca3c81ef0b1e1674283850f0a8a15f4a86846701ae1c6c6898d0f19fe42ca38dc7fd34fa672cccf8cfd083e4f621a9cc2919ee23644418ce1350e0d4c38d836703ae295c5468a891485295e1b39a8714ae4884287930094af075c5d498f90b1e0f54c438b2514ae5d34b278b1a8e3733840eb8a8b1a22628cc7c4353b50e33841078bb306a62c8c58c8d051c0e1c6a58cc7a30b1e1674267853901f65eecd3d8cdb1752344c1dc814d33310d4e10783531631334e9ed943a86a76a1c670820f176606041a9871b27121c04a3b8cee86a71e8c670858f0b3a133c29c80fb2f7669ec1a983db34fe334ad3dc1dd2bfa0facab887e533ae19ac9f34a8987b669fc54497bb271232345594b2190fa4f0252bd8f914862c8c5929a7b1641236667b8c2919c2236452b58878302621ac51cbb31646344c0c098a297670d941b38b2297531d5c3aa8d1291b3220cd438bb515aa0d9c0c09a8917664eec46c8ba9176e628e1ed98a2b5131b341685a87b50e4eec1685a87a63e083cd4384f115a9687e3d19a1eb50f06046709a8714ae2ea4c4383d507b6536c5db5a87830233842c78ceb0a6a2c74d434c29985233dc6708bab33824efc67a858f350f25ec6695a8583c63e2ad41c215350304bca7258d186ca496a38dc19507121c6ac51c3f719f24f4ac43c0710a6a0d94b0281a0ad870f6cbd99436aa8b4ceca784d118a8a4c02680c75506ce4ee492f988682bb1e740ae47fd9a22340431898a30ff9496e0e798d08e371c6c0b8902a9207107c24c86a52d86551221ec0710c62129c9dc89011206496c417843cb4ff0534d3ac75106e669d2d3eda7d15de0844c7c5a7d96422bbcd3b991709322c6ad3dc4a734ed69e6d0b9a21116317cc4584cff894e1264545991719fd69de1ef8860a1671a9c36687d52166084416850b385a2645c08f86c7216569d61dc8b9ea9d706043aa883f29d654b2d39c4bf0d3d69c60b484f2aa37036ca8d4477894211dad37c737256d5ece99d88970d4a1284bd95a6d839e0ee49c85a6b878233dad34c79333b569961ec9a5d830a66aa23bc3e108ed696e9f88ab2b31f1c0487a40a786b20f5405344778d4a11dc06e98f4b1f363e46755953a7fa1f6ac7cd8f90d9a59ec16a542986fe50a2c7cd58919e5636e0b89002b14711bcce586a91a21335e10899088e37335c38d568bad92202c2ac95deabff51f43c355b78a864f7c25c8649267e16343c3851b2b6d55ee1ee9680aaef037424d841f02fa55ec9e9525d896a67f28afd6d72cc53f5e29a80712aed2eb68998fd7056a457a46cc58f24ba2eb49dd8ba914ae126c56a837f03022362adbc45b33e6181caff554b8a361d64aa5556f86ca51d2a97d67b0c9d522e0e787bea9030034a0c983aa8fb539495b9119009253a29d8c64927614f760e795b725aa07ca9d8c54b2e66146c3c3845b08c61cbc39695fea5531d64c9550718b0e41c294dc6fb32a5490e2b48674a0d341a41339044a41f1d74320878c984f060461350cda0fe4f748455085807655ba04fc09f241d41ee01590cca0e7147c3ce994503ba0faca00951d1e4a1f941d983cd0d76653cbe34be1802e00840c98be0a0e3149c26f506f80ea520282dc3e3120d3fde2d09765307a15ccad04ff3807605ca7abc21332112e9e0da87fb08c11c6e38d8ba69eab14c4b054f498a623d160c098da9e875c64397859122d654ba483c58b078e241a311c2512eca188c3f34f3b8eae65ca79bc4af2b753bbe2fd87411d8b17443284ec1adce5be43e54cd7829a335a755c58931f1335e0a78cd69d37073c0be93b09c0f4e24646c70128e930969d1947d29c92ebe29996c8965f16443ce948a91e712e4a7248d980e24f4c06f8c2490331c8c9a9471fa4ba1aec2b495a08e37054c0a68bae8c7f4e649b64621883e671a18dc6631ddd0b6ec9680f884df17f4ac040cbb4ca41640658f472159032e38d828534ca09e438f80cb04de416419393ad05563d42137da6520b209bc065871f0e360a1431f8f5105b60ccc15542db84f2010c6d490bb211e00ac03584051ffe07040cb830509b20b6c842831b3146188216dc4d90bde0b6a31fc26f00561c7c2f7871b050a09e42ff88d910123d2c79d93ad032e0b9419a831b1eae18fc7a4480984f2396231fc4d905b704ccb45426f81961c6c14282790c7e09bc74d8e591d8d09be13c97751ea2088e090946481971c7c38d828534ca09e4111842d086e10cc06582db04de0c9c155823d007a3a6a137c8091e85032e40c8f431d7609bc02080ca90330ccc40c488d8a7e4de216dc223086e10b438f871b050a))))) (q (q (q (ReplayFast.packedGroup 6 0x2344a4894d0eaa24cc1b383db339102361ff837f011a25dc47f91190eaa5712046c75106fe5d32010c987003a005c01083eb277a547410880f68043261c0ee84d11206168c07e876530ae148c2a0853900420234910893b13c227444f283d516450236108892f127627844e889c312b201c4a04402181fa1d944c385a330ae14e42a08021042216d4481800f002e02344c381dd09a203f44bb85dd0eca172c3a089f507fe17642e986cb0d5e3ccc90691fd23ea10d44b9402181fa1d944c385a330ae14e42a0852303ba134448189f524420f5440583d503ba13444bb8367001e008400e801727d6250ccd188629017165c4a48a1b0eaa27c451e84cd03021abc20f880b123a67c2481c9870b4603f43b2818b120627a42a2985693d311e44fe490393d2261a44cc899123a240a50cc359291127ce3aa8181115913be9bc833909dd26fe357993688f311e44c3499f8b2263c223cc9cb08f203f4506983712c125de4f28a1d147a25dca14894c92e76a744f54953b46e5aaa23cc99f0f5257f42bf80fd0a5e0ffc2d588b9117a225c45a9397137e27cc23c895912e62f84c559867126655444a949f38f5257f42bf80fd0a5e16ac4df88bd116a267c0078021003a005c4ac89733162218a4dfc9f31432267c1f581dd003a005c4df8948943303f44f983eb03ba007400b8a190f5257f42bf852f0b5623149ed99a693e727cc3d495fd0afe03f429785ab118a4f6c45e9397116a22e444b899f07fe28d423c8be1a43e4c4ca8a447987d60774286850f0a764dfc10586a101ae11e251aca1b334e27424f9c7a92bfa15fc07e852f0b5622f49cb94ef07d6077400e801713e628664df893a93e71ea4afe857f01fa14bc2d588bd116a267c4f498af129127a61f581dd003a005c4dfc18b28026a2a4cfc7a907d60774ab8851f041657f42bf80fd0a5e16ac45e93970b22007400b896113f253bc4a0940101ed11e64fa979d08f2107c4f449998d5e551a23ac3df27e103f623a898701fa272a4cbc52b0b122104421923f272e51c4ce593cc89a3167420184d10b1e5592495c6c5322524a60e781f4924b0ef4a2248158b0e205207ec96113ea038c1ec8185039e48944229267109250cc43c892301fa0f0499b9231141a2814b1885430b3a27d42ec85d30eb6644c5f086a10d8a3d5cb12892b2c2a265a07eca0508ea249407e875b32261a84c98899e81fb007400b80fd13ea17642e986cb07da3f7c51e4925802e174c00e847501fa58c450289f507fe003c2ec80212e32163c4bd8175124a1b2c1f68fdf1f7269c40ab89be924b58c450297bd2b461bacd44481587764c8a360c3db078264322d7d3db07e911d623a89fd139628144fa89990b5e27cc107894112c266641b281810d8228649e6882726764cdcc7c8a348d836664b1289f903020d943ab8597099a14ac9e68827267622b499b841f31f227c22d7ca051332083cccc89cb0b5e27d42ec85d30d9a665436097490d4a2054559892512520f6c3ab8365030254f43ee48158d4a003c107802102de128482096c312660f6cbd98879102a0fd406f81e302115d26ccc8977143a2534ba4852b06ca4db49cb887d342663e451e4999939628144cc89f2ad870d94b61563188ea27f22d7c9cb08ea28142d79631042227f2b18c9fd13331f5498f8a0935520f6c49193db12c20f04d3f89988b5f16bc50647e7ac6221f22d7d995140911d650284750fce16ba500d93731d11f9e50087e6adab035cd004a0193ea1274bce9a7b14011f9e3f389f3b32a28323f3c9f50fce2804d3d89e913965c4445c889726761abcd5147e78fce360a4c8c0d7326d1f9e2bf858331e228222d7ca050b5e261c4fa8a01093a1aa4d5396d5141a038c3ad87e707aa13dccb345af88ea28144fa9a7b2f3a26444c389f30a5a6a9c2d749f3b4f66644d5389f29323261cd3d89e90a5a5e744fa85d90ba616bc3ea86ca8b5f28343ad87a92f4511d650289f5126267fc23a86a113ea16bc4c34475b55a11d4cc88990b55b127cd538986b50f0f6cbd959ff940a66545068a05355a0ffcb8c994b126227d424f85ad11726a1ccff5aad940a28244e589f51262160c24f99950b5a22e499d9aa8b557151c2305aa9a66e2832d53c0e30d5e0fa427b98f488eb127c1f18474b54b0f6ca9952d78d4a4b5a3d9c7b326b951a631a9468b54711cc2ad9334ae930534ba489beb54309247fa5a9f8782516e1b2945a9fbf1abc1f28fdeb53b1c344f85a9b8e1a4832d4cc20d03164fead4bc3ff001e008447f91190e7a05b2d4ac36527a56a4e88f8fb104fa461a7f8c0dd1fe16a4625f82110d3d6a3e47f966522316a3606f810ab51703dc105574987fe050c0a7974914396a26b6a95a2b50f1abc4fa57a1892e3bca7aed7a11eb943968749a8721ca43b2d43d0e905fe43b2ad2d5a52ba94c8e38b9322b4ff0d8c1f857af83165ebab12c4b92c4969f62c7854328fd69ee25e9624b4e30ffc50e97191479285e1ff8a292e32285ace5c70106b22322cccc3ff001e008447f91190e6e05b2c7cc58f31e31e8cafe58a38a560eec0ac5809a6764cdabd6c14f26d95e4e10b8054ae9314f439b84f297c355c45f054218e6e5082b15c53f09dd57f62d181dd2bf957ee3aa9626aacf1634bd655518e02508629f9a70a7b316241f49302a6ef14940a9818106be) (q (ReplayFast.packedGroup 6 0x1c34a50962696330fd443c888126764dd458c594787ae5f9a5f0d39717c2050c989593f8c62129c36e589fb13e0fbac9bc367311a1dcac86c2e905da448aa0bc171282e0cf28b8c2772bd607842be50db839e505249ec28b12793de68b88f7921b60a147b14f79851609fc7bc51719f36441c13e9170b1f30d8c58650d79eea0a1414590d6b1d30284963518f8a26463a243c487041553362a3875b2999635e1b783eeaa17162ca8558c7a2324ecc95b58b189665402c57c20f03166632c54c36526da4e5c5905451a8a20682a47c54b0706523aa04c3eb28115d863679760b0a317bc0188406b03f02a407b4b0db03e2c141b38b0cb03f0d941b68ca4b0374cfc2a3838506561e12c0ac6e90dd6118a62ec3df07ba3172c09c5eb04d24842bb6c05304b601e2724c5c52ed9382e72d8e0b050a09f472457c58e421bfab59c1132d6541e60658f5320f209f482957c38b1e5f12be0c53d0a415ece2ff864eaf4717fc326579d8e7e4df2bcdc0cf000e5acabc9c83309f66822ab6c0072ad93bae87b82eb21d51fde3fb8eeaad134184b44909aaf0f055c0a68b40aa7f0024a9f44938a7a5e1a00bc4010042356400b86bb09255e1eba487330f095dee297870f317a528abbcd94d250505662958158979f054c5e7576986f2054c3899028ae9317f42fd9378a29b14b48a65731a4ce22e4c80570f8016023a461c585118527462c289d107e95bce10b90a0ad9b1d6c2a188c90bf61e323fbc7f722755ade9fa81c2a57b14fc95e406180c25aeab0fd61f07f15a5ecb28214833f01d431a819ead23011cc9f56898c52098c12e87851d863a1482650c987ae46fa3fbc2692191009e01387f6acd317f4cbf5661b16e0312743ce1d1d221364743563f90624542b18c81110c958961e58ce0ac2b133cacd55fd899e1444283978530e600fc23155f7a50202faaf0c85732e9385e1a38e16abaf0d1c72955c7807e5e12ae2c42d01253fce0da8ff2ab4b04bc2db5595824a0872a44c6e50cc61b1272bc041327538fe3e194889bd737ac72482831c7d37ae144827b1cad065e70d81971bd555ee283981e8957041425555658a6661a2aaac3b9345155463539952aa7b43a46b65515b1e6365aa44c601323951c68ad920504c63cd200bc017003a03caa22c2b722b550a62b3848aa57710d4d2b50ed839e5652874d4471b8940c61fb92df0fb54046bbd811b03fe4aec10c98a707d9232e46590112e62402c1819030a1cb439487690e8a593240c10c52bb82360b4a8c6c013003203ca872d18d21c91b0e36192c925754046465973105f60bfc808521f885a4e121d0c3a307412286012810700f112ae90f843524ea22842555417827a05baa04c1dd2bc14fae06d95c6a7bb0f84b3048f18dd65a4227ec3e109f900d601a88f0a68f147ccbd5323805e5da2981c58926054b3629792cc92b300dc4ac53138a6e5452204c037081149962959a20a4b314e4cc1521f8bde660290ac12b2e1d480e06e9554a3f70a14504440b8bee102a67ec75b19f9454617c9778a1e3043cc2850d38a56685a37cc6f932a1431e2c7964e93fb100c4fe4ff18f5e01527efd15100413ee686980209de703b4be040ab8ae202aa742c03d325139661508e58855b0ab47424673815e19ca6ced5f700413566bcd802099cb1404c0a4ccf8042333a614c7a9318d2f860c09812833f14d40cf4bbb8ace4992002c3fb00092c8e2949258946b0d849a34a1d8ea25f0a50dc53f2bad282632c8ce493fb635c01049f5848e2f024f8c58f2d11102e01b840a93d71d7430d973293d31614ad249e1839e5b324ecd45907ee154c4e8c881130f4dd4b1f4977877a62a24b9c18527b925be59c814f178d25662fb9697043d2526901911f04d23cc24a1c047065a08f24a0c0452f0e5adc9c2493d926659a4a624933805e040c05f4931a1e2098c863492585ea0be489148638b4615f428a820490175bcc80946d18456002400e80a908c917762f8972a8b97152404381c288f33ea48fd828b2229079e86090b50da242fa0e6d3bd0a3e4dfa0aac3bd07e903f6109941681eb162405b815503cd0086010818513ea03f4010896108f203f401081cd12c2073c07a85cb0bba27844a4837f101655ec50d480b929214dc1ff88ff028636722eec0fd004207344b080f50b960ffc2ee893b101623fc88c81430e02606a405c93b13a21d06386880a8bbb03f4010988112c1172e0f7979313a903d607e8021039a258407a89d5310228a207ac9f501fa00840e6896103de1d942ee801d0b96005cab3874124f603d443189e113a224bc3868ff090c7620450445d387d235620e6c9cb0ba61ebc01081ef13ea218c4b081cd12061254cc28c29124a24c2481c58f0b7a5574268c5450429073607e80210ba6218c4b0858f09a207349dd84bf32c65394481944707c2250449e837f126525065dd8940926727acb40893c9207218c2e984bf2aba14342c787a309a2172ca5f93d5072a5a2418d87ce90c727f4010988501f9202e1b6940e8bb31434a5f45d381fa00844e585d30bb20d9c26881cd28b117669df896c8ba7008407e85d313b248544b745d3804203f429789f5093a6214779895888f3038cca3402188f200844fe408d81be3f72010c9cb13ea03f44c38903004205e42e981dd09a202322e9c987004216d628f9570811b) (ReplayFast.packedGroup 6 0x4f7c2b487e31986146c323836508c6116c1eb8057007e48548d64cef8ab2545463081ff041e2d542a68db117d6358ccd18db3314e03fc2168071234a0f5c790455997d656246cb855930922d522acd51518c2358c2ac8cafa95636ca2acc54d1b620f043c9938306c632ba2a6c54d2ab1155e2ab957c8a9b5a145aa918f1b66163cc768daf0fda2acc6b183db0a9a36b4b618da3310e61b46cb454da31e36ccc768daf1ac61d5cb428b5503020d943f68ab317d65ef42cc93bb0966365c6d1853527a6107cce38827105234ac45692f10d4615642a6897719dd63b6b428b55231e36ccc768dad28f24eec5598d971ac664161ed9886b1db463c6d9968516aa667c6b15685910655666309515b546358a8c7c79d0b1e358cd518c6122c307742d183eb2ae2463c91946618b4a45843308daea2c368946d54e39918a27469ed820891af0ee4cd246619b561614d518c6111ae34ac1ad83b90cc22accc828dad332a36cc1ed875731de63b46d8941b0abe21e443d888126764bc49ba87dd12ee54542d686a119de192424a86930de9235e6d58585354631844fc89f711ae36cc1ed8e391b6227441de8cef0d4636b49b18d8316aa12a4c838ab293a30f6cd518c6113f227dc4e8990722c22d524e8c3cd15662744677936f81a202e47cc49d18d4627446d64e399b560f6c1e08b188cc319846d88beb1b566a8c6308e391b660f5ca2487f91b5d38e65f583b906b636acd518c6107b61d5c9b78b9f16aa050cd00946b01da365caac8da28cc336ac71c8db30cc22faa71cdaa318c250045f58b55353e36aa46bdaa3332a3182330daa318c227e44fb83db0cc2668cc778daf16aa641c69540a7814e36cc46b8db10f2663bcd548d2a91af1d5c1ed9aa318c2645c6d187ed28f236bc6d688d725be5a12053daa318c208440538db125de1fb429185411b5e38e46cb40a7b54631840539401332a2d5429b8daeb5532facd518c6113f227dccd199db16aa641c6d740a7b5463184108967b3546318410880a71b66365c71c99951b5d38e6d518c61322e368c20f859704221d541b399a510f221f445a93b91b5a03f471c89f316a9534e04494d2b54f0f349d45aa397d64894933887907b2515c657587786ce61daa5dcdb335462acc053d4bb014d6a8ec8a8b5507be1e4cd519a691632654c1fa8daf1b561a9c35788791b5a368cab498b1041e3182d51c3c117d564561ef879331cb4cd41b2948ca9771a8435386af1b5a64546d140a78f2663946d5821117d60f04cc58b5529761f6c49193db13f227dc05358e597d61e4cc728b55274a22e499d83df0fb563965f583c10f2627e44fb820d29761f6c33089231b5e4f6cc8383f3195e0dbc69540a7b2a6029c1fc4f93b1ca3e4c87e828d1ec93e4e144828b1f2563967d59117050e4742774c25d1dd15a6633983a089df49fc277557d8aaa55f23dbc7930eae06141f393311236247498d939d0f6e1ef4c729698aaff55f42aa957ea8d314d403a94689ba31a9c3548dd0b53b0e6cd45c6730af9576e2a2820f0316070a205d5db08156a265898693166d4d8e9d288c527b64d8abc3cd25164e34748ca8d22a1af2cdc1e08ad69607435c5814bcfaf0e2f3c56c5a7b9e3a440c13491d6b4b33e648ed828522dd695e0769a009723652c2d54b03992e2c0c6448b91192245861b2936ea1af0d6c1af8b049eeb435c8b08f7504fa43cac8ac0ed096e123c4638579322927d64fa9216b46f404cb725a2984920d32d10c53f036a4d5acdfc53f099e5ad495951b7837e66fa8c8d1b7232243ac18191a09d8b1724762590da1860c3480151b7b21a43dc17b91b6b42f1a3cb8c93950092533c9c251fba17e3d6483e91fb21595a5602986112d2968363d183b0a1ff100c87f5a098ace15ac058597b8ad60ec2200c4010806122c0104cc1b2f63302cffc5d10c821d1aa17c0a3285d6726cc1848ab34f4e54a6759998a166962cc1d53b2bd61232cc0d5c708b5656eb298240b23f1dfc3284cc19982307c5ce968116111e7e2c8879f0e4e1f32bd5d1fd056e453a87fc40121fe0082bc8c00d003e05bcbc8562d8e6258b2b75c5772e2e521a809c019202550be01c80d2a2bf171c36547c1899e683237fc7c30f821bfa87fc4b709194336006801f02e91bfe37f9472836f06dcc9d97aaa163004c0038174a15714fc687c591298e457c6875093a2be4de2809c00b01a53baecad8eeb2025423e00496eaa10f06c40b6c03b02d90c16c8f908706060c148095087a0560c3487b5083817250ba840d0b7215610cc8585069868e420a82fc32f2df1412e825906920bd412e825908f04b24142825c25d04c2412a83fcf0304ba098c75d4ebd9d76097475e45d98bb24c02824c3812d013fe6005971e99671e8c15482930f9615ec1d8971f05e7006487f42ed85e60bb48408cb305f60bfc82498cb210d0bb617482ed05ce0bac84f904d31963ff2179d08b20fe433417882f31ff6632c8494cb3a0fe420417e8ff89077244c41d81e495032a042548cb2b2ff212449187eeb2f70f8c60f56df831a5b7a947c7a925f917b62f6928eb2cf0f9433059518f52330aa69c54929a5653625886c4ab87122c24686a101ae570c3ef4ba9b29e2ea23f6c211263d074e0e381c103160862036c1e503d2066401281d303a201bc03687eca943161c3c9837f0ea2))) (q (ReplayFast.packedGroup 6 0x1aacbca8a7134ca2aea355c75b0a960e0c3c696cd1192084ccfe9963096a15a42b587e125fa1aac0e09ab1064a493c1d844478a961d6c2d0818b251a083ccde886f32d212b42b2856b0a425934101844733de2ea4aed47a78f4e5682a83c14303c65e0cd01542b90f66762114c22905a541c61eb98a9058e50cc43f48bf86c60d6c6484229845241c445f5133a6e234ba838c481280214942c485ab1172499c9128c64917f08a4240940118ea22fc9b88d3e917f500463a83dd2f2a69746ec4229890208a429285890b5622fc47488c527b622ec91f854b0eb650043d4956b32260f54350907122660fdc1fa835907721e243c687010e5a18a497e88eb2c8a1aac36e8143080a1254251959f08ba349a838c75b291e41c2899c5250b1216ac46293db1172499c9128c41315141c6a0085250b1216ac46293db1172499cc5483c113370f5c9129457184108a62408229133530b62ba820293db15ac101499ba802266c4f683b91a5927b63d4990b2b425d9460f824922820c3e1e782ce845312042a5875b07061e2439a878d04521ea497e86ab0eb655ac1ea9913291e0c3c1e08c77243a0d8c662430f8d42523c187990b18ed0c3e1fa887f11d221ec98d854b07061e24380878d2a16541c0a181c702f266acd518c2c85b31c5c1eb835b07e250ac43c887b0cfa19e49f78869247e0c3c18884df20e2138416c803728c20934af1499bad72642ca0096b918765a6c63b42298706152cbd79439353217342ea8229133627b43278363049218d48995aa387965d7c60f8363049244baa83c67f0f72541c36c5923a8221ee2b4dc15706b6599e38b83f92a1621eaae6c15712f92bbe60f8c21183218fe0ab969a890318fc57784810a86665410a92ef2b6a0f545ae83c107ea21e49338af72b9a2922240d995042a495c2b585690aca54040a784d7200656842a1875b0b4205c4b8096673562148430f84810856493cb2683b1062e1e32a2ac36528a92bbe31f9637332a1624d5185250b5622e446288bf24ce4f6c4749ab72b9a2bec2549aa93152568c1de83b90d422bbc57886db0cee648ad54daa915fd6a8e57c81cf07ba6a8ad5bd22514816ad61e582d0b10f0f5cc435ab3ada6193ad58c33706522322d57c24905896ab62eb86c4b5530f04c54463fb32a18fa3d9c3c1029e14ac2c4818106ca4db4a3b882925e24c6c3d987bcab0b18d436e5469893251a231fd58529b60f5431f97bd09765a94d548af7186e14acb058cf928356aa6d1a99c1165518fed548af70a56053c31f8c62b553536c1ea81cf346a6a8e9a88b56ab0b561457b9a6516b9671e292998b8b5663b646293db31530f5c1fa56c7b3822cc2ac2c52b029e68d463483c12b0931061dc83c118815ae61dc83c11a855a962c795a30f3a1cc467e88f50f9118fe31f93a4ac6f14ac0a798a8ab0b686c1ea882b86ca20ac9b64b9189ae14945c888bd272e5eb286bc3b921ad03be07780f100454e463d7998508cd4c4e1e093908fe714dc1bf83d703021d54c4383f7328e61a443c887d27de22d49cb83552fb64db47a2824d0bce1fcc8a844b78d7612dc07696b8821701c424d810a9eab0f34b1b4ce581be20fe2cb85372b0a126c20f8827112e5b1c4f94145a74a22f49cb88b511724cec9f787510a6e0f940c0836d2d4a3d5441f93132a6a0d4450e86f70bce05143cd8ce48fe71fcc433481d903a0422c2fc0df3461612606b8952aff70924a3094b2af1f03a4034569787d6254ab20d6972c815aa63d1858f22c158fe1b997f09a574fbc6954d638b16358c4bb480186fe14dc0c0875527820f5c43c887d30d264dc9f793970c6618c41aa8351262654b4125814b00f258fc400557583de08547f8446988d219d2a83c7012a0d13fe27f9574a52700ec949808ead0b5aa4419566b830a59aab1cc4ad0b7d57463ad97132f1d55fe06e841f09365742abec7930a6a107c35287572afd556629a9638aa8b4cecc2f5515839e0ff61fe81cb30bd52ee30a878c8b6b14bc2da534d89524d329a2d34531394f960768020a77b02e4c5a53638bb6008a355c0890c9d17b635586570bd94c169f794608e97038c3a552e9a5d2619a937c3cb0599463e83995709faf4b7c3f74db387ae36be12483631b5e515a6d8c85724dd36be43c888127de4dd4a3085aa9b5b17fc304878a9b5702e4b7e4da387ba517a6cbc5851fad358e2af98de9a570d4416b940899df0f5c1a84cc387b64d8a323c3db0a620fcc323998a995f1d5c1ed941b2a8a21e2630c3d723592fae2548d8296ab4e542b385692e2e4d64bb185e093f36514792454d81720792053c0a71b5615345f549f781720f0c0f546618d4e57ca323c551260916d69f297fa8a9b19846b140a7aa2a31842a68db11ac6029ca5d951518c2029c2d9c5b52779029e2a68db12a2a318405385b30c8e2d546b18beb334636cc2acc7a922c1029e2ac951518c2029c10882d2814f15346d88d6317d60f042ac8dad0b7e42d42a08d97094e029c55946478a9a36c46b18beb07825454630886f0ad6083c0c5820507aa0fd443c933b266e32ba2acc54d1b6215645598beb1ac60f0405345598c8e54546308559041e2d542a68db117d6358ccd18db3314e368c06f83d707d63f82323d51518c215641078b550a9a36c45f58d63334636cc4fc89f703fe33bc6cb85410972) (q (ReplayFast.packedGroup 6 0x5e6c7ce8f8105663dca685d9c71a152b06ce38ac0a0e33d540c583eb2a3a120435080d728020f04838826d0e3e0b42085da3128ce042a7fdc4d70f5e1c5cc064f55802e58dc5ad474b89321d2a705c3cb237d358e978931b1ac533060a7852b28a9323e3d48f54991b16249e6930924c9322e02b981e966b053c59a4b4f879e57aa596c5b3043a2a6608d844694df3ff484c84d9213d24de10e85b2845308a49bf4919a97e1a349f3471f87963c92240c3eb2465111eab8822987d6147ca8e419387d607741d9401789ae08a400b8a9903261ea4ad084470b9a177c2408cfd0e921bacbde444784522a643d495a10d6e1c7ca448229002e2a6426b844703261ea4ad08b4f2eca1d6cb998cfd0e3e00843f886b70d4203f42d099190dd60b340dd95210aca15ac0de891919e60a7c14783b092331d6cb9983590e02686c1ea8589126e0ed41c983ef24aa21e443d926725e221a491f8b2d02ae2464671831103ca137c27081d10bee149cc41842b009e00145374b2da44a30da49bc75b2e660d643809a1b07aa135c49b845f080a608c158826d191616241f7887910f6499c42e923f09b6138427d81572baa6abc60c49378e02686c1ea87a90a961d6c2d089372e3e0ec41368b2d19170f0462093eb21d92cb659683ef10f22174d574b6180723dfc0664b2d8f522cb448c8c1c969f1c7c0109858965b306453e8c8f1916073cabf4a998452005c54c84d70326177c2e6893f0f52568435986bb34360f542a5875b0b4255c459687490dca2d3c1ca87c5079e0d642c484f1077a0fbc43d92f116c202ccc4f81e5039e57325b0c22b044e006c2368e0b0af92d3e2bd977e965b1ea4ad0875b0dd21e12577da7b190d2a6600b8229127e0d640c987a92b421aec01086a134360f542a5875b09021e149aa8aef25ca0ef41dc83c12d7234ec67b920305962a62577c229002e064c3d495a10d7600842a5875b127e12043c293552ae2686cbb286b70d4216846208aef165a5be414f82cb04325a22596caef1882152c3c2870106b20f5459683ef10f221ec42e923f169e31b453a8b5181be64c25a7d9f9186d2cb662082cb07a62cb45a78e2d236d2d3e83f9060965b0f4c62081bb34f5265e0dd90a0927f1ea4ad0875b0dd25cca49bc0130312574a3ffc2192b81064e3ad838309025cca00bc229002e150c0c987ff127e24dcd0d83d52e461c0448c8b2a927f1ffccca8af68fff064c3ff83590a863234b9147ff829e14ac464870121a622ac3ff936c83271c7c01085430eb62cb40f7947f0aca15a42b595a10fc61acc35b83d5132e064c49f499782fa265cb39493f8e3e00842a1893f29692cb638f80210a861d6ccc887a92ae21acc35b947f0aca15ac596819383260cacbbf935883271d6cab8871f0042150c2d08cfd2f6e4be400a801f0326333a596c71f0042150c4c294b4928b087484a440387b20d8c9a440178452135c00b8171128a07bc10b9677126e100a4a3c0e3092e561a49bc7a92b421aec01083b5077a0ee41e090d7351224dc9aa87ca880707bc10b84d702e25a344a3835909ae05c4d0d83d503de085cb3b8402928f135c0b881ef042e59dc3d495a10d761d6c99f8b4f26e22cc459697a11651251600b84d702e21d6cab882172006055c0a78af08e4b0d6c5984403a6922cc21a0c4d702e2085c1a08af102ae0d6c7fd4341829e0d947fd40178452100c1a087310e0207bc3ad84d7332255ac35d86b30d6e005c1ea9359128a5e441ac940f0e4a0f044a34945876a522c4a2945f128d0d06a668b4f03de1d6c26b99912ad630a4bdb86bb002e0f541a083592d021c941e0818516d22d445b2849713d11c969a4999316c10d061a094f288071c9411440178806005a637c6bb00412c2691d988a93170d8c5844341845a003400f822702de0d02392c75b332255c435d86b30d6e0084614872507822bfc63b8c6f131606041b29359294e533424b8c5a8e4b1d6cab8928f2ad60f543928359198130a6cc886bb00421ea43ad83cd0e6225ecb1a856b2efe30a2947c5250a562be2660d34909ae2be4660814f22674db449accf924611c96cc886bb00421d6cab583d52ae21adc359933f169e12043c39359126a1aae0a7882a89031ba4cc84229890208a439286ab22664a3a355c6ab251e5e549bd83c11b7d4a3e26b844718c91aae26b84470d5644cc63246ab8d562ada392c4810e4a08a248cc1cf12314a36b89928c8e4b1c944fec0ff05a52466671979312311c963928359243a27f2392d52f13fa1d6c39287a90fc21a842a584d711921e34314928f34ca591454c97bd092a1b74a2088e4ac8b681c92e9aad0e9154be4fe96cd06b2487254cd37115314a362c7872d0f9127f63ad87250f521f8426b844713fa4a34b228a792a5e4974b4dc5d135595916d0382d2aa5f152c3ad8a790e9267dc109952f19f94a362239a1b0eb61ea43f089fd07aa1ebc1e0964506b20fc443f88e92d361744946569b8d421d2467e86290dba1254cfe8a70ac8b1d6c3d487e1088e152c464878d0e924a3c946c5d70d8a497453849fd8b8a171c362925d05a51c962a584d7088e5e541c196cd11921c943ad878d0c521aac94689fd34360f54912926710f20614cd5959fa8ae32da4fec75b3226686c1ea8c690d420f041fa887f11d21b7424a84a113fa2614aec8c5ea51b) (ReplayFast.packedGroup 6 0x1ebc2c484dd07f627fc4584b0ba7ca4d5490c88c527b622f49cb87d919ea2c2a9f2d3551b694ef61f892dfa5be6a923f3c3710772053c5cf83f30a061f9a126c3b907be1f649cb887d2b2104de1ef87570fb20d94ab78181104e20a49cb8c8d27de4cec91f85f3324a0d441268136a6530f7c3f7835b26514d569aa921911724cec3f793550b1236cc00b8cb8a74f68049f29906a6db1a9c3ab87ef2be6248c60f9369a7b633d29adc7572be54d5600b8dbb0fde248c9ed8cf519610b1e136839f30920b1a9a8c7ef25be62a26a5c3b90a9a4bc443d93508c27184c09b4c7f98fe4dc46a5535187b65642984c0ff029e1f64979d3690a994b96c858c368fbf03fc0e783e10fbd3506ae788831a820ee4621921d06c6325a6a0c7a32b9e220c2c7931f0f5e4b940ab8d41079e53843e6903305461c84909935a9a83055c07f8d410a994b96c858c42a51f29ec5b38a9294f72a6c9b88a7aa4ab063403e81c8a36f1e8c3ac82e12f89191e1b28646a0ff4d7499a50738ae615d4a1848ef87c2055caaa47df98de4ef41a9471982ae1c623dfc5210c4a665a38cc3b90cc119769ae87d68ac316243df41378dee14ac2cc8589099a69e438c879b11de1f7c418865d05ba04dc2b04a3d8b3213340c0852b0eae1f6441388ad07b60d949f799250c2655bc1a886f7105248fc99d858916ce28f499a4de587b631bc1a983f5277a376643c855f274d37461ed8dcf8fb20d94b024dbf86f601bcd0a454d98de15341a9483b817220ecc6f48a7873e0ac23dfc7bf114e434a501c157140522c690c88bb247e149447588b109b93526bfc921892df055c4b742d985b20b4a685d3990fb133361b193829467053c3304a25b23652641ea8a251b7e28cc63bc3b91a6528ce6998cb70fde4b7cc6b4a258a960e0c4cdc1172b2d1ece43c887b27de48fcd17471f87c213ec27c81f3039653c2330c3df0f6662cc1fa44dfa97a137a16cc2d90cc2005c38f8a250eae2d9c4cd95f30d4e36fa4cdcfb9133628cc63e99071a912d9e0ab8a2987722d9a4cdc75707b628a43f7892112464bcc9ed899a9453084c2a19917323637443ee8923022e4f6cc0095968cc3005c16c871f144a0b641ed87570cc22dbcd1a87d918fa209cc8b933b2a66373a330c757002e0b6451486610cb528a63ab83db322e37443ee891d12464e5c9ed9457161e1f6629597ac8cb71d5c1ed85990b1213344c4898d15fe14ac0c0956f2f5a0d9483f882710520ee49f7933b115a48fcc9283510fb21f7430986f70cb669e2512d63716ee2894641921d06c63332512c2131bca645cc8d86c71ba25cf4666824920d51c7e16c86c1002e699463586ab8422282a16cc01705b20f041dc86ab144a149490c88b9117a499c99d9397145231dc91287ef0e3d31de2a59a01041a062c07686c720e643041c18dd11a9128f63cd9a7894530f6c3ab97ad0fba1a9c5b74a259a8637645128a290eae1fbc35389232be64f6c63b93c1320e0d945b446ab9a9e378451d8a3d0a4a486445c88bd24ce4e5c91297ad1906641c5bb42d98d56055c16c8b6786b6666a16cc1570b12342c6ed8de114560b62355d90b0d56162438f8b6707b6246463b87932aa12d9ece38c788e3f31d463f91b718f91aae38f86ab340a6804106973d01da1b1c850906d21820e4c15b907c8d571aac5b3523b8d4e0f7c901c79332a51aae35590ed2432060445c8b3930122cda876d0ed16722cdc59891b787b65cda876c36520fe243c1ed8d448e3f1c7c2a5818b340208341c19073822e072238fd07316cd1aae355871e9eab0f2c67b4b6787ae41fc5b78f5516cd41fe0a7852b105541ce8398d0b0d571ec4355852b16d141ce685871f8e3e1ece35383df32a51aae3d88de116d20f6c35547b18f262dac3d987b12add3d56292969f26920d945b849198a4a157238fd63716d5005e38f937112323d54cd4801718cd3506978942a8e3f1c7c00b8d3094430f3cb38491992320ee45108d0bb1da486248cc9190e3e005c61f83dd039e4d4451049199eaa342c6a0815712320ee438f84d72d2e0fac83f94f72ae21aec83983d717520f3c816507f92320fac7aa94ab1a1635040ab83b906b60f5c8d681b3205a37761e782d09a83005c38f8d41243223149ed88b910ba342c1eb891907ea0ed4b4b83eb1e4a035c13682c70d4253da685c0171a160ee41ad8e410772055cb338ddc9a171c7c00b85891a823534502c5250782662a501c7172a152466a008f548e771bc4168471f8e3e41fc7aa978d041e005c6858c6f0e761e741e689f11b791cee38f907f002e3d54bc685452aba083c6858c6f0f3a163c1e687cf27121cec24a867718ce280c50292251232211435096cea0ff005c83f90d78782370a83fd07f002e342a864c36325cd41fe7aa99a90e3d41c6c858c7a9a17642c6334c6f877a0f04233471f802e1c7c2c48c6f144133d61eb9456991f1ca4bdb4c6f8a4a16ac45c9267244a319a560c3d9039e0ef49de4a1f991e31bca7b471f944214942c485ab1172217450f8f5507ae062c1f5951d0e3e035c136964b058d288600b8db6943f2b047aa80170b12287c292998b077a33d250fca1f14423774a0083eb191e0b42560c3eb15820f2c1e090c89583162400b83c11eaa500483883eb03ba1ea43f48ac10316547468580b91ee70fac24099450d76)))) (q (q (ReplayFast.packedGroup 6 0x5c126834118d62a049b890c9192d061e64b83dd030d0d063d187310706523c66883cd12f619149e487cb0ad61a24376977f08024e52126cc6b34ca371a09bd3952e71043608682d901ea005c12681370682196cd3e85af34fa085c26e465b86b269f457c83db16ce4d2457883bd0d4613c21a0c14f05b203d41269a7d042e135cc6d84dd05b104ded3e813716022dac292894b26e20f640c28b39116227a209bda3518d5043616c80f5002e043409b9a7d042e137426b8171042e0d04b3b85afabea4dc459844dd8d460f3427883bd214104de6359a35129625349b88b390e6258b41e691b728e61f2a086c01701ea043409b9a3505934e4c5ae41378cb64e34cd1836315d9043663581cf1b8e0f6426e8185262503d616c8017026e03d408683590b5e0b2490c8cd311890b261ac82c90b1223ac0ab83b9197248c41eb82490f661c0443248eb870634d22d7c38306b20b2444185890b5e0f7c696815707720fbc43d92f103ca02e42788a2119621c0412487b290cb03fc3faca21059916be4418dba821b005c16c813701ea16bc2a582c9031621943fa9219118a4f6c40f83df02aa13c4510870111d6050c0ab81c700d60fd40f1810d092a12949d88d268feb03fc44183df117e1fd41e78d2d02ae0ee48d1908b204a07fc0d88cb31faa3c1c0808f8490cb16bc44183d710ca0d8c1ad8c9690cb36ec54093488feb03fc16642c9933616bc44182c910ca0d641ef8ab524324d2446283b90fe92196441854b241e094416683cf10ca25da3fad3db0fe925de5418a95117e09241dc912e90cb486446293db16ce1fd667a8a7c8593266c2d79a573402035cd0283d503ba657c0c5820d2696220c2a585a30fea0d6416584f1077a4d2427883bd06b20f5426b83ef10f22174164815712ee27ec43242c99a6e1abcc9e82c8933716bc4cd8abc93430f3c166499b83ba062c2a5820d340a6804d2b995f0fea0b2c27883bd049e4d2c0ee85a309ae13c469a815712ee21948669aa1134125de1c981a31d823ff4826909d346e0a2c7a6486580422194344868f272a25dc1c887c3287e1bfa4bbda0d1c5a3ff494d8cce90cb032c80092c7128641e23fac20d0a96266a2d7ccd107061cc43d181dd079a4f243e5977f0dda10049d440f5826e0b6426b80f50b5e062c107886f0ad6080ccde84b32b12335c5d48b252bb516be0c5820f10de15ac101958919ae152c1c198af2b2e015cbae418786c6092489840f5802e16bc06c921911724cec46293db266e0f6cacf40d98d8236e204ec24906c60f6c3ab82e50b1233d443c887b27de4cec97888c1069a4cd40c1818705ae157c2ad87910f3225dc07a813519ee21941e587f50762036405a826d013928161ed98b51bb20fd24ffc3df07e926ee1ed86218eae4ff4d5245af9b76371c1eb85250782622c2d788c486a70924663413785b2005c09b824d06a61ebc66b99852b9e2cac5af8a4902ae352a1a9c2d9026e093400b97bd09664eec66b95cf06a614ac4ff8599155e2a4c55887570c410d4e26b95cf02e21ebc66b998506a603440a78cff1e81184e32493aa849b09343098b5d160e26de1e087931999184e126801716bd093600b89b7334609341fdc5990a561334ab781810fb20d943ab83db191a209c4149397115a0fec2f993ef267648fcc9282210c260d424dbcdc7078214ac0a79133197126d6287851f0f0925be3248547275504de16c8137002e25bc4da8b57243222e499d88bb25e226dc4dd8157165526ee90c88bb25e222e499d93150e02288483f83b9077a2c4a4dbc1dd0f46135c39886a3079a58d4bbf87cb09e21a241de91e120fe13648e383ff334e104a4dacb91026e005c16c896f136a093469649b585b21a8c27883bd0c8e0ef465887d907b64e5c43e9a7e92df2d7c4b78cc1076a0ee41de8cdd163655ba4d9c365279d25be0ee87a3079a5dfc5af85890a5636ec68585a91163125439883cd0f961a24b1a897b141a4e545aa94cf348918fe0a79032826f04dc00b863f16ce22c44dd89b7147a2cda458c63f16ce0f6c3ab83c1334643b459884fb278518fe31f8b771bc2353c3d8c3712d1d18fe1e087b10c7e43b40c08b388f6335145b587b1314504de17280170b1222c409b86c116d236cc58748b18b1222c45bb8a0516d522c60c08365121e33041e08de0826f0604cd18365121e289c5118136914b0ef4d3544dd86ca0d8c58842d9802e0b6426e88a51162573c63f8b671a5d22c645282d909ba220c458801712de1ebc4d9824d16b126ce59989b3136a04da4b7d5cf12dd229616c84dd002e291453d8719114a573c53d86a716160f7cbde83ed23d661047f080db186d2c2ed03928e94f72294d0395cf1a8229ea452d7bd114a4c7a522c2d909ba5ef400b87ed116225bc441849514892a1671090410afa11f43634a458d4e163c3d7858916ce37443f78a45123e3794474953729c125be441896f09ae05c43f682d1079e40cc540c3b91a6927fe3d1858f0f5e55bc9848701342122c626e95cf05b1137626e93e5002e4d546e085250b1252dc63244dda7ca005c9aa8dc1243223149ed8b6719ea324c58582d9002e4d546e093e5243222e499d83df0eae1f7435693350f321e6c3c888c527b633d45b3818b103e14942c481dd079a5dfc9d3855d09ba2a14540950689bb486445d923f0a4a) (q (ReplayFast.packedGroup 6 0x1074cca8dc7332a34d40a6899c93631074cca8b5f1b8e1cdc95b8143133b0f046df8cb889df14f439b942481b313bc00b80d90f46029c2c8872f28f64cbc0a1846d87b611b41fa40d989de005c05380d9133a062c360899307b61614699835b283621e444093ef26ea16ac2a69460935b0f7c58c499d89de03644ce8cc316b9267636084ee93371abc5a849938e6e05a4a1083833406433c3c3497b8d7656824b5c53d0e6e05a4a1083832e0d252e867878a8e33506447545cd895e691a277c7190b0a66546d98cb8883b665455e440f8c3e14820b1c40f09e504e600b8163027208443f68cd7083a1b045128b5c883b1fb466b841d0fda1d5c1ed8365334613bc63b896b029a34ca277c2110b46335c2a187ed0b1a07744a5869f3136133c3ea8fb9322e1cdc277816b256e44642e68411028652c45cf9699076a31bc09482b0883b0d94cd187b31bad04e60b18017014e04e420e446d90f221ec99d92f120fd1076236899307720f044bd841d34ae325469d8cf50eae4b7a4bdc993078225ec2c283df1b5e2c3a4c9c97b133626741069a5725a600841ea818b041a4d2c4c989ad06b20d6c4dc9246935b1d5c2c283f3173e21e4440814327de4dd4a3585ab0a5a51841248cac93274e344db98ef06b2264c923499d933625ec2c283db133a2cdc587835b0fce506a4cec3db0faa4e344db8b02933725ec20e83df0e6e14f44cd8363160d266e3ab858507e64e345cf88791102050c99d937526fa6a943ee85ad0ace2d94350849501da123a4bdc97b07825ae420e8b6892f725ec4cd820d34ae4b4c45f83d507e621e499d8757266e1f743578dca93372da4392938c92f71074c878b6892ef0d943d9413982c6330c09c446d933e23ba04ac99f012904e60ee8195002e058c053853d099e168c4bd8977076a0ee41de96b9135a26c466c87a30b221cbc99797190afa1f44b5f953f00921a543468139270a4e54c07846c92ef266c053496b92d625da4cdc75707b60d94cd18b9f028605349978d4292f7005c0b180a712f60f0450b809506ca0f046628c271a0650ea4bdc0a70eae0f6c1b299a3173e050c9978db892ef4cac1f9850309f2518a0b1c1630fbe253610893a29297133cc62928a8fbf005c0534163802e66540b187de91df4cbcb8c80490b22133c04a88eb003e1ec4a0c48eba65e1cbc2c884cf0b4607743d19a1f0f9a1f241e79289342e13b20b1c7af34e236ec05384cf0b224cbcb8c804902c623660b087b1831608349a585a303ba1e8cd2b995f0afa4d8c23641638f6202563d181dd079a5dfc2d1859103ba133c3d1857d265e5c64024872f0a7a0f348db95a902c64e1494498c5272a178404a864300461e2c05783173419219668194608f6334d43d88b5e8fcf092443c93050ab91f7ecca87df1b76371c69a8a0b041a2d7c9d28371118a4f6cd0947df802e6654053841d0e32371cd4f8b5e8e3366546dd454d849232da26ec2b5228110760c5820d02d26632125c24b29e910369d28401918a4f6c46c43fb87960b3a126c40d09e505561b29622821b0ee41e08d4e81eb27b42dc4017821a005c47784dd01ea34c200bc7df0f5e137400b810d049a03d41fd840102ae10741ef81550e32153220ec883049910064418c3e87f71f7c3d784dd002e043412680f508020fec1ef871902aa1f9c20e47df89ba043407a8b670d8235322a6d98518f51376432858909ba093400b810d0a9a1f7ccc280f526b61a9c6de486589ba153407a921d06c6332a2a6c10d2726137607a854d09ba319c126801701fe2194cc282d290cb03d40ee8017021a28dc51c809d199518860a181e489bb0f0426e454d802e03fc086824d0b1237941268c6f09bb643c086415581fe119c2a6946d02a90fee08683fb0c41005e00b810d01ea2d9c698441db30a2db2200c1571669005e086824d01ea10041e08c6f002e2b2ccc28ac509ba2934353888326b629da00bc24d18de0f0408680f5002e219416582130a8a4c041098de324ba1a9c20e48b181d20b62432c24d18de0f04172810d049a03d4432998507f62dca432c2e5021a03d41fd98f916da1ece7eb943a8803642c200824d01ea1ecc53b820f0a8a0434980990f15951ece07a8c67049a084cd0092d307aa1eca16cc21303164d2cc8b802105b11ece1268545322e008408680f507ea21ec97887b326ba050c08b95da8f674e0c1ac8363133a50e2200c401021a0f84755862181ea2d6a200c2e5021a093407a840109ba2bf452683df322e51e45b18b730d5e480a26ec10d05ca0fea200c10d01ea10045268a3315891006086824d01ea0fec57e83df322e18845b143fbb3460fea16cd3f500460594aed424d849a486446293db19ea03d465a424d81ea36da086c01721d203d616c80f5021a093420084dd0f664dc43d98f5710ca1ebc2c4998508ce2b0454948658f6648944248923266e34ca3d9cf57186e1ecc3d7998502ae352c53847b3986e205463444dd849a03d420084dd10ca1ecc126486589ba4dc426e9225030a210c9ce8c91117e23023d9c3e132911bb61ef934889bb137463192190cb74da446245af811212f4cf944dd96ce3062200c10d049a03d416c8401068213741e0922510864e743ab8cb706c633b226ec34127260f84912926710f269fc65b4401868231a49c683631839093608680f505b2) (ReplayFast.packedGroup 6 0x11b6085821106ce1c8c108846c8e47198490e8afe8cc3042c2c68539347621f4104446d8216620457b810b0782163429c9a3b3491042e08587de823b1bc47ba410b8f6604743918539002e21bc2369301277661bc44d820f02163712236c86f0f66005c1eb846d077223f441a89e91b7a005c3ab8b5b06ca5234a78446d802e21bc3d987230b1a14e446c846d0286259c330820f0316576c0e293f3344111b600b846d1b891986330886f13d1236600b990b20e24d44640486f8f661e8c391858d2f7645844c747b38f661c8c2c6886f002e370c00b88d916b6005ccd18dc491b31ecc39188bf8b1a156218fc31d063e4ada3d9c01721ae04749bd88be823b1c8c2c68017023a253446c89b9159a1ecc526818b106a083cb708a971452050c9f9983a8f67005c46c89b9159a25343918365333a2a5c4b38143136228dc3d98ac49373253408e87230b1a1e748b048d9929a0474391858d0a72133c00b8ef3042200844dc818b106a5b8446c921a93731c8c08e9a91002e36f400b894d0e4614e408e821125de163477983d70b3a133c3d181dd0afa19cc4dc83b507620b5c5058b5b0eae0d940c097e6937325343918539023a084497793511415253608e87230b1a21bc08e87230b1a005c4a68acb149a668c2ac8acc929b2534391411d8e461634540811d106a658c4dc411d95021c8c00b8a77023a6344526411d802e1c8c5408a77184a0474c688b6c823b005c3918a8114ee6704c8583b5023a489442489232ca2073cc4a87ef06ca2dd208ec5390f3a4bbca7293d1096a047469c92172fed29de612853914ee31ec57e8365278221e499d87ef19026a049774a81917e005c86b990a94fb084cd394a7b86520cac95b4a458286259a51ed2f1263607a40a387b88c43162c978931b0c424bda51cc4b529c9198600b8661147227fc43c933b29e2140c27c8b5b163a34c251ccb6d029a351a330c0170cc236f2085c72328f2005c0858ab8946f28dc391410b8e4661bc9dd80171b4a005c35780df16b6042c6cc4a37876a31bc3d189f09137005c6e283df117e036c4948845113636646d286af30bd28cea7d8a0c88d31ad413a84689403127c3578a009373005c4dc4a2583ba1ea41f599d7133e509a391c7230b0a005c6d98cb4942f14b4c454a0d831608349a596b688f71abc23d9aa493f766b43788d9c93db0e248d649e9802e37124dcca7733822a5a4c7c8fd002e670463348fd802e34c2470c7a903262d3ca0448bf802e319a391c0171b6d1c7e1f58c608dcf0f449119422830f2a642d941558e5e1c7a06cc75b136e1c8c4c74017802e03640aa88bf11fa029c4de872f0e02262c0c386e711c231dc1f081cf25c634ca373c1870faa26f4397898b13d231a20c3c9bd0e661c8c39794e5096600844c5818707720f0408689b9131d061e2ce8543099e26f44f6983d039e5394259858d27be262c9d181870ef206cc0de983b000e10ac30f999113f5061e0e786e707da061c1ec92e293f70f5c9718d3493db539463587a90dd65682373c7a92b421b9cad349bda8fa679c3c3498fa6a6664247ecc25014d22fe0aa87df117e1634cb182d2917f1f7c0aa80d908191f9e0a69454881b6a0c9d1415581b210340aa87df265e050c39785910fce161447e88bf106a26f4cdd898e937b073c2c283e119aa25cc3c8947a931f124c9978143137a4b641da8a8c91fb4cbc0a188bf106a124c47e83b906b625f4ccd898e92fb5c6439783ff0e3f14f4a1f8591275e1c7c99748fd89264cbc0a18c4312fa30641ed8a8d0eae0d8c1da8b9e8fcf4cbc0a188bf106a124c3f348bfae320ffc29e872f287e16449d7932f2f76506438fda170f4650720aac0d9081a005c0aa80a7117e27b447e932f028666ec697978b039e1c7a47ec493039e1614997814307b266ec47e9457192d27b64f6932f028628a461b49ed892631aa45fc493265e050c3f3c7e7039e22fca2c47e7987628a463c4493ae320ffc997872f0b2214f426785a10eb6536cad1879d32422c5424987850f9a198c97e83912f8a1784a0c81a924a223d20aac7e713da029c4fd932f028620d40aa8585343a20d427e83e128ae2c1a0aac1cf0b0a0f640aa88fd28ae2c424fdd32f028620d40aa8af68fcf27b44fd8a0d039e20d43f39458941b31d49b68c7893f727b46e98c712c4237524f6c79d014e4cbc9e8832925a120663ad9991299a26dc40c49d987b2276209cc1392d8d252e1c1854b0e6e05a4a1081c12b5a252a4dbc53d0e6619143c249938cea159ca26937c93170e0c39b89928fcf0d944c545af8c9216ba38cc6bb3321103606c840d136e1f9c0e785850e320ee41e083dd11fa33d464a4719839e161438c49e998d663bc61b47e7986e31042c28c1d06b648c41eb87e6936f03642068c6334ca67046a1471987ba6282206c7df0e6e26dc06c8719081a073c2c28da325fe0f6447e9457161d10364f4840d15fd27a6d4f8af68e331f7c39b8719136e073cd328b69030a0d94c4a49b78706264e97689928e33036463146c18782542a09cc36525cd036600b80d90272029c2a6d32f11066a5cae78718883b0f6cc724139802e04e406c80a70b1a21bc20e86c116ba0f6c1b2818107ee21e49f7854d324926c63ab83db06ca2e7a4ced94f24511b06360841d883a083c99680a6883b66545af80a71362))) (q (ReplayFast.packedGroup 6 0xb42330c10b028e66a4366872707d607743d499d7314e0084ca8844701fe02d400b86610e021e541da8c6f1e4a08ecc0f838d2e020d123cac0ff0216005c1c6836724de469a393c7f3166d1986ab8874d314e111ccd480ff0b12042c294801704960ed46378f2504e6607c1c68367000e560c0669a8483fb07f408e417f8a8a062c10790c321424e2c3a2417bb11a1dc2002c10b06fe053c2c4852928a60fe4281817b02fe21ec43e958325e248fc9cb946f0e2207944f98199086e00120fec10b0a521c343aa83670f29051e0858373016a029c3aa9556823b029c05ac96703fa02d408e8835028e1634cb188d883fb051c05a811d106a07f41dc8c3683fb14e42c680b50b6e125407f810b028e0d9c0fe87af1256315cc368c5f01f2198406f8467079e3f72330c0b918be0f5cd1180df103907f60858367243a02d40fe93bb028e31920fec10b06ce487408e80b50f46286c3808661028e20d41eb81fc8cc3051c05a87a3023a20d43d785390b1a133c2ce8a7d30de661450d846718de343ccdf846d01722362236c7a31f323da43e18fb104fe6a747c041fd821630f462c941b0a6669020a3da43023b0474bdd80b4823b16340a396410cc204720a4d647075d04760858367029216342ac8b3902160474bf88b328293051c2c696410292042c2c685592c7e1eca0a4ca6b0b1a1564cce87b2828f042c3f2814906fe5fc40a381fd029202d429c858d08da1c9c085837f24b6310a236c1470fca07f4085814906fe02d429c821525de310c236882d1a51051e3f281fd02920474085837f2fe216342ac810b06fe59e40a38b208fcb047469781fd82920ee40a6810b0a6e51520a4cb2b03fa05243ea8caf10dd05260fe8149016a14e42c687b30e4f5694977414982160dcc05a8539042a4bbc0a48a4083fb2cac08e83b903fa1c9c9948b588e4f02d429c821125de1eca0fed481023a02d4d4b85390b1a133c528879d25de16dc07d84c5318e1c9caec87e10fca146c9f381fd03fe2352528ca6b021658fc5284a6b823a2d62528c10b06e60ee408e8b53152e2942236ca6b08da2a6a437c11d15f621bc5b84a41948221bc528414981fe085434f8495023a0ee40a4886f16a62a5e4958b7082131254084492b894e24aa54ac5390b1a68ea08ec10b06ce02d400b811c95070fcc92f99329503421492c411d8a7216342db986f260230943d784cf0b3a07743d197bb330a15f41c4812708ce343c339811c91fb15e447e4a778b8a67fa527c5e52ec112ae01584aa927b026449e473f85161cfa478c11f11e12936d12810a949714549a34a3784c663fa0c9c7a9032528a601498128f571eacbb14a0b854669424f9c58924c927a6a24810a815715b405549e1916e042a00bc765002d26e635b86b30d7600842f049b1ab461acc35b992f00424bd24c1c53729d524ce3ae954a837306e45d348fd8ae22eea06ace5701a9235e29b89f28e7f026449946c1878e42ca117c06b045d18ae24d8d048857162c4f040b5816a4e8a0a4cafb12562bd205ac73f0d82083c05a8a7d0c56042c1b3842b32ba1b040a4873e885710ac3d9473f82161cfc46b858d0a7268ec43e98f68e7f1b0421588d70e7e320c2c68539021668ec42192248e7f1b042158211159e042c46b873f0169235e3608b5c8e7f1b343f946c18856042c1e09a690f6511b60858537039e4c5c1f0870133ba48b2215c42b016a539425f88f3314e11b41078abb18d2042c3aa9225030a369c5d78d9a885702d4215846d0b1a43d439f98a700421cac29c88f302d22f7c006935326ae1b041e084cf000e629c2ce96993226147c3b081c704a60caccf646c1b14e008447985390b1a5e745ef800d32a110aed3280b5113a083c61b80b511e6042c44e98a70eca1c3c21581430d8221ec46b442b8b1a14e42ce84cf11fe4adc95e8bdf24fe57243af86fb000e3bac21581bc913b1ea42c69161184921be1f0810b06e669d444e9a6d028621f427d92b7116a489a05ac86f041e02d447e8c7d12cf4efc08548fd821602d4c40886f041e3192125d867120a4f6ccd240b590de02d4125810a816b02d447e492b8216163429c944e816b21bc10780b502164efc634479587ae61a2315c10b277e29e2125d3bf0293083c63440b5821621bc107858d016a43d4380988106ce042c1e083f910fa22d4c018c1c816b042c1e089670eca21bc3d4820f2ace16342ce84cf25ca1c3c46b887b0d82050c95b92bd30ba5724c15875f0df602d4026987d254605042be802308d624aa05ac10b0782162c97283730e1e587c3ca80b4816f0d9c08540b58782162c085876507f226c4b0f887910f621f42af879727de4bc498d88b503d61ee4ab0876f016a02dc33e862b0c621d54c4082210caa260c1eb814904960d524d8c3c10b16042c3b283f910f621f497886c1116a07a438781cf2db24ee461a496790de083c109810b310229c246cca93338229c20a3c8b52cae051c3b7486f821621bc23688d912ce263e3f98b6e92cf2364085866116ee0d9c4a6d7f10215236608583c111fa23643f9810a91fb0f04085923b288d2366d348b70913722fc10a486f821611b4d40886f149e2b1cccf8ace90df0f042369a81021621bc085846d35022924ccf87b290df292c56487df86fe50b23d9d44702151c8ea639a8e88db163423685590429) (q (ReplayFast.packedGroup 6 0x75c9de810b000a0d9c00b8d37141e555c23d8dc8844b042c002836707be0ef41f88879267654d42a886551409060e0c1814683af008407690ff1fbd060e0eb82e5000a042c35584f107a2042c00286ab07be0d9c085800507ee21e499d875106a6042c27880050d2632c41fb887d116a56ac43c933b2a6a1e643cd879133e21a849f787512e9a1ab4460824909f6060cab0834d24c61c042f3822505ba1f444338567119a27bc79b8a108d570f7c1b383f710f24ceca9a87990f3667c4a88887d116a4fbc3a88cc51446289c46082490d5a1aaa1a9d4f11b69075e085800506ce0f7c1fb81d709e21cec1dc83cf06a51cee1ef836707ee21e499d95350f321e6ccf8887d116a4fbc3a889af13563244356993d11821aaea3081352ac2498c43385e711990d4e00b838702160d9c8d341d7821600141ef8879267654446dc414783ae051c1a94685ae1663221a9c0ef06a650040eb827905a20d4c0eb81dd07d61ea413c8685000a5a5c3f48f728d0b001432ac0b9156916d613c82d089d709e4167435383ae03bc0ee8005146228b41de818b0216331c1be84eb03be10ec1069a0534024d2ccaf83d52e7a1d541a9802334464184b85887d079a375445a96271bc113ae0858005198e0df45188a2d077a062c00b8d4504625bd46ea843b041a4d2c23dc387248d10ee13c82cc83af29340eb42c7894e10ea0ebc0ef000a075c1069a572802373468682cb2be2376a162c6bb133a5c7a0fec3b9000a34b20ebc2d30216075c1b383d707ee00141e0810b06ce0ed443c93ef10ba07741eb81fd07d6502479282d7058e0d34350824929ee33120fec75510fa22d443c93ef10ba34345618cc706a63784ad58355069a1a4c3d18da12ac20b5c3809a0d0fa209b42b382c301ae037cabc41d783ae042c1b382cd01de07f400b83d7235a382c1c341fd83ba168c002810b07aa0fac1b38a2f145634343aa887d116a21e49f7885d198e0d4cad58355069a51846d0956105ae1bdcc9b85490e0207f43d78693079e1e8cd0687d104da1594162983d0d0a44f20fec3530eaa3784c5596271a8a37541e584cf2011051e4f088c527b6051a0ebd9a50215051e1de98a8823b0d9c2da40ef949a00145ab40b58b12029a04ec4b3120500164b3810b06ce00144a680ee800b02d404e80ef000a319204ec0ef000a02740a3998501fa31bc61b847b09d629c205ac0b5014e03bc002809d028e30dc0fe8af6800b027444180b5014e3744002810b312e2d62002c09d28f2047400281d70139001604e93bb016a029c0a38b29152226a4cc28c6f0009047608e809d28f2075e05a80a703ae07f6cf0956e83af02743d7998508ce31bcd27847a823b0274a3c80b5014e02743d7814702162a4c595824700e2053ccc292f3033103be04e858f01de658c085811d03ae1ecc04e858f01de659400b815d016a029c294814703fa053c1bf956f0e02649c32a903b23660ca40b84655a71219520fecaf127120f5c3b841d781de084404e81d70d5603ba08ec0ef013a4fe410984bf2aba1434a3c87b31ab252fc35b86b3023a4e244c29870823b629c05a80a7099a02749dd814702162bc461a8c390b2e107c46b88270fb104261f58a1e81df0f5c4378c6f01de02743d1858f02120f34441811d07da5e34964873b0f9d04760fe82d0821321bc63783f510fe206c04e87af08ce03bc08e810b0a521e8c2c7814702125e34cd492c90cc21c0439d87c8821315146218a9b041e646c05c85b901ae0422437c3d7013a0f3c085811d0a521eccc9387718e0219863aa836730d107f61e696cb0f5e119c50f8cff08f503be1eb811d03fa03ba23dc3cd05b303447cc41fd82160d9c1fb887d116a02741e6810b0a52619c3809927288d03be0a3810b002e0d9c1c580ef212a46b41f5821481df373c59c409d92ce027205bc5290e1a137a04ec86f013a084c33081fd021603bccb199fd2cf602dc24a8c5b34ee31f2077c86f01fa027205bc56b32be051c69981df140e0b6204ec2d303fa0f7c437866102161d440a380b5013a31cc4c4898d0a520d9c1fb986910f21c1438893ef267654d4cf8879b0d5a233443381350492308204ec0b703ba11ec63783b503fa1f54c8d8545023a005c2ce818b30ae042c3a881472e9a02740ee820f0a8a12cc2dc85692efe159cb8b9499021614a40c581fd07be1d440a383f730d221e4380933b33e21a84245851b1a66077c3d580ef0d22059411c95db06865b6c453409d957e34ec50a8a13013a32fa23dc0b72932042c0fe991b0a8a083c08e852901ae0f7c3a880b507e62e7c995887910fa050c2ad8897267622d4aed847b33e21dc402b86a109b2369c25985b90ace3cdcb8b952704a642648328393056e41d240ec7f316b9198608581fd016a0f0423a80a683fb042c437881d24f6042c33081fd103a073c3aa836710e22a1a40ec86f03fa19840858147103a66a453c80fd07ae0d9c63e820910f221f49f788b52ff6308240ecacf190628ec40e8d4e90df07f45ae9637023920b610885b2903b68040ef88b08cc3259c33047958cfe648c2154727a8060fe2330c11d0f6607f463486613352042c39383b52812263c16b810b0a521d541b387950fcb0604ca3479586ce4f0443e88b529662c3a393c3eb0cc266a407f810b028e0d9c1fc887d272e53bc59b83d71c16) (ReplayFast.packedGroup 6 0x5a3b8d54d10651c7602d904a82731d5409c46c984264cb232ec10d000a16669c98d6a82ff1c5c6718159a82205fa085cb4907ce042a036c19502b1005e0368017000a338432e8d1d1866001469281950b3205c468d814f079e40ca2ccc54d000a348429c858f000a66142cc465d800a33840368017032a053432e8c4d0d921c7400289d507120f3c47799b08e3b0d7c27846c9802e01b432e814d032a0874c6d801700da19740028c4d19c216440ca821d06be1e8c0ee83cf21160e2429e872f0d925b04ba990568cbb001432e8ce08e131c2453f807515391c26038806f19311a5635386af1ae519762c7814d032a1e8c1e7835f234e0e242f6c7cd20661cbc0b84355832a0de490b4149a49605220acc0a702e218fa036c01706aa051c0028d1700da0ef4086879302b2029a036c06d077b00146b5406d821a1e4c2c5814d000a0ef42dd89c513921d5c1af86a70fae246c48e92f1272e01b464d45bb800a359a1dec58d0d9a54849ef84b30f2605340028d51138a27246b085350eae0ef4b054355802e00142dd83551b0e34746c494971b0916ee0028c3318a63154a4b8c50890f1c3c0a6950b11f620a4ab14355832a00141c48355014e05c46be8745029e40a41b69216877b162c413882926764c6ca8587d70f7a1c242f64355877a14e42c681950712001424385bb06aa34842cccd1f347624743f74355829a06043ab835f07ca469c8d68599072607fc9ce91631fb20ad41aa4487877a14e42c680053522121c6918d210f260f94a9a8557b4762472243c557090d166641b891d344d155e0c0800507ca309c439939d105e2474ace8d91270e2aaa243c005194e525c65243bd800a34946ca8d9306be05343879642802f005c0a387af000a1674233858f077a150c98f8487110630cc4c0897f3416312c0d2c1570f460f3ca7087cd1d0240cc34a868d036606949ca8ce725e9121e0028af3000a24e45a58b2712765ef42c7859d330a1e8c0ee88eb168a05c45e786a715090ef61de80ee88631d443528599083e155a1dec7af08ce00144418c33000a31546288751330a313c35383bd1896055ca2e88a311564cec41e865c877b0014cc28c4f079e315462885450b1e121c2dc8495077a3124be184b5188a10c453643bd98aa313c353854508de1b1c73e8599188a626c1de8a6c8b331d442cc86311132107cade448784260b4a218c4a707ca21821dec46f01be03e43638fda83fb1c5c0bfc58b25b505de98792d682974e8c0534017802e051e0028d6482730d84aab4017802e001409c8af318a631546198c510eae162c1f2950f12364c6c50192db18961c044de413981de001468b9499021a0f540029a431ad6567448d8a03014d04360028d6c81df001459e40178eca00140778017041e4e8cbec817e802f00146298c55002e30ca085c58b0e1e4c82077c00516922c9c5a580178b161c3c1f29320800b03bcc68810b344a051c00b800503ba2784707810d079a22f49cb88b927de042c3aa814a821b043407788a528b5001600b83d7000a0434077810b06fe65141f581931e4a0c4c8d6400583ba03bc085837f02720ef41fc813905ca00120a5c7a3021a042c077837f03021f641eb80a706a21f0416b95eb0761001608580050eaa03bc43e88b532665f6c2f3939710f24fbc43d83bd0a6e0dfc0c094550fb20f5c0a5835122a21bdc433878f0e3a668c6ed8d631001052e36680ef021614dc1de9455029621f49cb952d030222d4c9997db0bce21e49f7837f07ae1fcc1aa82492d2a10c450e94468273042c00287551c1e0434077837f1a1a0f7ccd181811ba233dc05387a30f820f34af59a0d05ae0d449f7887931ed005e526848703fa03bc002810b002e04e461d99a507ae28d200bc01701de06541c4810b06fe029c0b8817682731ea40ee81390b4207f4077810b06fe1f0447083f905ae21e49f7871f8eaa0604677448783fa1c7a1dcc5a3090d043608683b901de5eecb1b80a687731dc43d98a4d07720ed4077810b06fe00143aa818107ae48741fb8c3b1a5621e23b8c7b3021a293408583b901de14dc1bf80051a8a0f7cbf88dd11a7e029c2c8877103051ece00b80ef032a0e24086810b06fe13c238fc0ef28b603bc002810b06fe0604cd283d710f228d49f78d4511823242086ca4d02190f061c691a6821b043409c80ef0216001400b871f076a0f041eb8195071a33145f0887d19e91c7e086813901de042c00b8195071a66941eb887d07962f8209cc0052d7203bc0858537032a005c09c87e7032a0e241bf871f18751aae1f591ac821b005c00280ef021606541c687b3076a0f041dc810d0d56278445e80ef02160f5c5f046ab8d563782086c0ef000a043466196b88f6700140778195002e042c1bf838d212a08748d38279023604bc092829f05220a9c7ec91b11f1643dc8b191b501321cfc3ccd28132e91cee3aa83670ee51ab6380870d21ea029a077ca4d01dd13c61e791a681df259c077447b843242521a9c1250242070a077c00501de318a112c4d9014d051e0028c6281df051c07798370215060e1e786930d9103be0a380ef030600141ef83bd02161f540c581dd06a6077c112820d2696695c0eb995f0ea20d9c1f893bd10fa32ec50788b52b56008c6cf81650b950d4e1ef83bd02161d443ea818b06ce0894106934b34ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219e04d809910ce45ba4f1c5a50996473c0838ab709462aba046c08d17d92786bb2914093ab180cac049bd887210d48eb826f238d26be09590a09357114480449a98dde475a4c0d1c7086a2f6a046c08d130204ac09681170b7e5404287950d1702263e6648bf0930302344c099692cf6046c7ee92391311263615e91de93132fa40718b809303023478e8981130b04bc8504981811a67f45ed8add12cf01d45cb493b970203745f4492ba50202ea46ac75102f5023604682cc9163440c1458aee811b02345f64861b4f6096c495485b857646fa046c2d304f21b347408e8311620234216854127be12e42c6885b0dca1bbc15482a32b8e477c8eb845b1f32440cb57825d10c1216e169808d0972473cac488b111aa0a4c7cc8bcb14ba040c7ee80572022607c8df98a707be2fd2046c8b105a62d847cc808d10b61bc4151893a811b22c41698093051e24ec259808d1916646a49dc0930a8a3dfccbe99bd0b6e06ecc26808d0ace2e5c19a848e91630b4c78e88b127be562425c91cf127622947cc494d854669ea49dcf1d05260a848b796bd20223f740828a55056a69ec495d75f228123becf591de91c3295456980711729236612e91d691ab10b446a96db007248e40668f613236023246ad16f23b609e47cc82b1013665d442c927530a2471cacd972529c923363bd806490b745bc8ed82790166026c158997524fe216c8e3881119b522c678e8a5d172e01cc5ed48a78132040405d48a5820e2972451c4dd1fb92266c618c4490df10b4261472586ca1c92433d7291fb9218628e851b0f7e4502400c3d907ce36223f3cadb00e62b4a3ecd95723ad1f5e2c798108f9b0a5435247b78a8258e22a6c6a70a991dc60708ae68e47291c59d807316091b2636480db01c62a82364ca6d01be312232ecbf334562fc2046c65d01191a9615e916e8cbb03e47ee80db01c6297a046cb8314a603e4046463f979e40ca2ddc2bd1fb9153660886a917f9149e13e8f9888db5d148a0437597de2fcc1aac67f17550cd68d391032f620994ba28f1c859313647d0417f866a0ccc27a4127800a162c6b540b58a8a01b60c5949a802f005c093810b016a01b40bb80051a39005e093810b0592005a093c017021602d40ca814d206605c40bf812702ee051a093c195029a40cc0b8953f04f2556c0938f990b2209e4a7285390e46440c145827d23b645bc37898c52f2d0b66065909c82ff05fc08580b5032a005c0028d1d059205dc0b8863f1a350b2613c800526de2a3a0bfc017016a0654085814d206605fc002814d206609e4650823106ea440c4a191a682ff54fc0b8827929ca1c8c88181772ab63e64145827d23b645bc378984e824f09e40028aa5043a02e47fe817f1e99042e05a8017000a049c1648d251a3a065413c8005021605c468d814f05b2197461987ed0fb22a3a16cc1951a420e241b6902a82171e8c2c7800505b21534997810b18650b669d18539000a16740ca82791a420e241b69a3b27c630cc1088a8f2dd24f5a164c01704f20f4a0bfd53f2ab5049e00b80b5028e09e41e9814d000a049c0bf87ed021a1974623417f824e05340ca8355071240ac0b88177b5024e8a093c27907a605340ca8127263e08542a6817101a21f447a04127832a0e241aa827901a21f447c540b5816a051a085c1430cb902d6086801702ee073c085812702fe02d42dd9a070fa21dc40f5417fb41616ea093c10b000a049c0fe80ee824f16d40f78127000a029c68b81cf000a50546b4412784f21c8c61293a329ca29f409387d108d9042e0e781ef04f200141e9810b100205fc41b82c905b200146b580b50f6d0b2613c83d310021b24164417f800a3d5c6128b27169205fc5a044e1827a5b9216cd3931a45042e002810b10c207f693d8d6882b30564215410b800a2d1c0858b2682ef043400b80050f9a0b640bb931f041e311a0bbc7e704f200141e981771866314c625858b0f26586438b81fd02ae13e4293890b1226311499d88a90fae13842028867189e1a9462497eb01120b52433cf57100105de4308f57322e00146b58d17014e359c6b0879302ee07f2430c27907a6200241bcd670cfe35aa400c27901a21f447cc47e7b41609e41e987e7265a001413c821326de29b23f3c58d041e495a16cc279000a2bcc59382d902e22f3c3f3931f07a640ca3f3c00504f2084452387d9817203447a042d98b1a153492b8211000a291c05c827907a60b623e6c0170f9a03ba3e8c0050fb11f363e887cd1a220014107821318663144536908318951f463e68279000a0f4c6be87450fa2427a3ecc0b9153d1f46002820f18663144629931918951f369d1820f0bdb0014623446d8a721e8c07d84cf0b1e16749dd986f08da631a00bc01709e3001467041a587d23aaa00bc017034a17b400284f1272619740a1814d029e348c3d9d32f1a3513c60ca800507124e4c3d98d231a420db427847b3829a19722f6c1a5032a005c0028d891a4a05343d98d9320b636542c787a3079e17b23d9c0051a4a0d7cb43465d839e0eacaa6883326b906960a38017034a19721d5c3e7075506963d781a508cd16ee98f97bd03de0014d3e8215168a4d6c25a86a5167d06962dd81a48f1f073c3b88ce28b776614b1085ba834b00145a58545000a27944f18d250b1e1674a9e931f341606946c0465d8cba) (ReplayFast.packedGroup 6 0xd601c86f100661814151831b011a16941aa98251c9200d4ac7850d297e00e4019860505460c6c8ef8bef0d4e2fd201ac7af2f664eb4bd1824124e610b417287650e62011c8e391e1006a40ca019cf1d0072440c01991cf088a3e64433846d23ae115c21680bb238e17dc4f3446d9e3a00cc8e784451f32041c01c8867220610e4358821f238e180c30744578dde17e49da9797228245bc15b88f523bd11160198039055203440898fdd088a115c22f80450c06034c18d80a30d49115e7ee91cf00724dcc8ef923708e22fa2222c033239e3c744de8bda80673c74881802900721bc40d68f9906aa10b405d91c70bee216c13c827d0c1e59bc8b786010bf25ca48f091d734f63f74c9c8803109a65ac01982e5273e484c819435580721bc404685a5130a132a10fc0292e9e28a20d6c12900f70aa4068405ba4fe260201cc07b135e00e47cc805b239e29740818fdd214240448df83d7179501ee78e81ad00f610b402d91cf00723e6408391db114a009410f91c724e609e414780c522de09be406809b2bc1087e2f789e701323f740dfc11b214106b68ed80391f32016c8e7808d13de2f6c2518bee80b700e47cc91db011a16940d6812d114e475c2f281bf220600f4b9291c70062256c5cb805b085a6144509888f04f20a14469977322de182494291e10f9645045f9861106aa19ec31c87032bc5016e049808f00b6450413088b0837f02342d281ad114e475c01c8f9923b60a2c0df842d089e284c8e341bf8b4a229c8eb812d110e1b3437591df037e099c4588092837f195c93841ad930a06b205ec5ef017906b601c8f991e3a06b47ee810114b906b678e81ad23ae06fc1318a04837f02342d288f123be06b48eb91db0bca087c21681bf00723e6440288d1111261448e3860b009609bc19ac279048109be10f81ad011a169447891df037e475c8ed85e5085a20144678857190e00e47cc91db051e65dc8b7421f80723e648ed808d0b4a1a0c26541ad837e3c7401c8f99011a3a0474186f32572278c8a0844508ae29745cb806f04be428456e91a7037a06b43bd8616837f00e47cc8f1d23b6023403d8683130a278a03dc0391f32476c21683351122471a01cd1db011a00e409481130242473c7ee8f1d00f60a8472c91d7087249cc22f8bda80f73c74881826f04f209fc8b780a324da034c8ef80450956471a01cd1db011a16940688293054245bc881807b2db600e40668b61014a06fc5cb821f23ae097423688b2843f473c0468449091a2fa424f8a5c837f06fc10f407b81a20a84881829322de09e42d28f1d04de00a48e788610bba214c403863d1fba014415e91df0dd6132c216807b032a0874850463d81a209e415091030bba215443b85f1052645bcb6e88f1238e477c31e82b70996450421692b9100a475a459c98d1fb922c64cb91a68dc71b8cac546a58d4a477a0dfc12100723a0474188a723ae099c12e91a72282699ca65805b037e5aea10fc0390242494c8b7827f0be2229c8eb88b1085a113c8e388a3043e477c42a8877100922c601c812124a645bcbe4808f1fba016c26e48a78de611644434861a2063c747408e8334f6096c13286f32282469ccb6983c900b1b3cba0463d8d9a1bcc37591d723be10dcba0426fa2063c747408e830c7a471c4029a7b04b626ac1374805808a12542f88f1d005217744298855100e237c43b880510c217142fe91d7087228dc03c9141009e094a430c0451e3a560420d842d0a7601e4027805100a63f748a092b9263a5aca402c0ff0952494c45986868c7b440c78e843510c2256205dd1031f323c740128603085a183c05d8107239e216c22685eb23ad183e8818f1d04f209f418d916f23be19a4b949797055e3f7436691d734f617ac30799392d2618f205dcf9910ce440c01280bb101e213c4028a2923ae229c7ee92b92eda4502453c6ef2f2e45bc8818f9932720af412d89e123bd0cd6881828b1e3a0094216808d0b4a0cd48e7844d23ae69ec51488531022229c7ee88f123be1b3cb574335a2060a2c2f88f1d004a3a047418107116203148ef880f109e4844d3d825b066a17f437492970c2a4504525877b24a1285630282a32ee5284ec28888f11ba17bc04685a51406293c04c91df11e23f72508c28f2a75283e08186b0940f0adc502d73d2281228e47897451145280e01899d3080d23be15188671e3a101421691cf08be279c37793ad0be66094bea873123c1216e04685a511de475c51488531022229c7ee88f12e5242848ef916f2022216a477c6f110ce02342d28e811d0617e4bcb916f11de02ec407884f2e56096c1329141234e4afc30d8a4b0ef65932477c0ff0202131c7ee8485257223ba4f3c107017922468818f1d006261441458959112269ec12d88132282229c95c8fdc916719648b746b188661ac2458c0c524f265ba443c12d09951ac62f480bc8d071b3478e808d0b4a27bc8e786f30dd6475c8ef868308de130c07f82cb023e3f7404c86b1238e49fc45846b18bca6742341c65723ae3c740468683238e49fc8819a7b24e11a0e32b860f0bca009421b991113ce221c44795e31166237446986b10d0618f431c87510b0609ac381965a93df041c4f78aaf059633ac655828b050a440c8b79285297127be08386cd004a10e421a91d7238e1ba493f91df2206195c14585f12cc1)) (q (ReplayFast.packedGroup 6 0x28f4af340b58f9a244c48888a9116a502c0a180b506b257ea51eccf92a5928ee1b48c9a946f0f3c2334a358b1628f2518c58d33f5272e4e5800512c128be4e3800512b928b66258005170928ae536800514a5289e54e800514b5288e2538d50935f2f0490b458983d607942c489ae943b0d8468b48938c6a224ca34442bad0a10aa509c5452b2d283e34a8f42940f0f9c5794a0587ce314a389caa915661c4c54745d382fa174a4f7c4a12a0a23e4ab089ef0edd121e2438c3293df1b3ca6a49e99afa1d140b8902893cf2f0c6098ae702a63fea4f1d27b16f92786a9d96aa937b05f40e78589029e4dac9e649af948a029a4d5c35b2fe526a61ec8185108d26660028b81311e2ef24cbc70d0e0200145c080a7347a55d24c6d63b25c25c52423c67f31c2211c2a9938e930b00145f749818ac22e024bac00524762fd24a6c39d351524363879538919f4d4446746df91ce1b7a43dd397116a00145e38c050e26054ca844861841e21823cbc0171795136e00b8bb9014e0d8426d47538ea61e4c26e87cd029e242caa28b7c8ea72f5c0d28c528e9f038462346818f261d4493493c689bf001456894a117091376294870d0b0e137a26dc793339a24343e6415186fe579c43e9397116a21ec98d923f0a6e1c342c393ed2c4e1f34ab087b909b605443a9874f0f2e4f4c34095e282f700144ba837f27da05442c3870d0a6e0fe426e817b10f621f43a9874f247e4c6c45a84db0f9a1dbc2f484370f2e578a469c37f000a305c4698b8c91eb00145748aeb15a267a456a48d382fa5272466c999154122861b58b0c90c31514aed83292b2d056638681588f9b161cc314561aad221e44ff4475800a29a45338475147d137629b837f02fa51420d6c1ad092111d6a508ab285ab3a74752827f1d3d06fe3868560835b123c28585670b7104160028be717c62f9423a8bdc80f347c4885827f22e5019e2c3870d0a52504a028c02904d210e4bb88a28806700cc0df82d280670b3c78e8033239e06b48eb84391fba0414028806704f20a8c8819a7b14525dbc03c41ad859e019c7ee829522de5d7c26e40339e3a3f740828033000a019c0d6898505aa253453f41ad9e3a019c7ee8105035a477c4c287cd05a906b6019800500ce234c16a8a7f05462182082c067020a04048e781ad1f3101e603388a100f23e6401482ad2205216e42d88cc91e317142e7869c91df19a414d860532b507660ec896891a7198c30a994d11e9233e6c58005181d043e08799608cf7459480c84d922d9119611584650cf665c2400c801189923368e48f15086e4702459c0933052151c01f845a83b300144e9418f831e0762451cf3d1f1e13647cb46178a2a071a255c4ab0c4d02ee01d861680cf228c05d928511465d94033447185163e62033d1df114602ec88191db119a22cc8ed91df0cae00cc0028ca300ce1bd42388ce1052649c47cc447184f20a2c16681291f31019e8ef8033000a4ae4baa86f31fba019c8e7849108e23272466c8a32ebe5d64d3d48b38d9e5d7c8eb40bb91465d9405d916e916309e413b48a7a2ce5c0c7c845dd8bba5ab451b4077805201dc2ee44cb885a132a02ec05900b91df601e98168eef1ddc3be94ad0b7522960a093f4914752e40198891800a326a447c1b52ada022a445d2910e7a566a443c23f047a171cb294877979e2c9a433cd2f17de359c4f48db48987130c37a4197832e39aa02fc61b00bd216e42d91c308723c4a42dc433086a3c5a406c80d23a1215676b8f1904fe3bda429c80721ce0bac805480785d20c0481047038e06472a120c251049e171400382408c77152c1c246118c2217ac31d96ad2e4d1fde40387f6909b0a2c7c6480f849e0944008977c901b43f413f9168900f201c12e82631dad201e87e8f1704b644ea401c4cf2f811fae286983c8e07459c13f90fa8d6309245d146a595d601c45f34699896a6aca341c0110012024233dc2732a2519965d9878c8c7b361c68e96131af518e60be9934818b151c062804b0a8e655401e80c5818a483a30dc5a334650316c94943e818318542ff86508003030400080c48c2f5344045460fab361134a7245bb811e024c2a599ce8957142c3c2446d9cfe39dc26c8e1a88af186c3c188cc888b10b420b43558456492a18dc5fb323d0aa6147866f32b50236337805b8526582201cd96f006e222c2034033807200cc50a80390066016c7cc886722060aa48e7808d088a0d548eb845704fa45bcb948fdd0206283c8e386030636477c91b8471135e297a22bc44517550d5615491cf011a10b488180390066016c7cc88670dde17e48679797238e45bc13e8354888b0aa48e7808d085a440c01c803300b63e6401788671d023a0c13c8295018645bc407884f06aa471c867803f08a6475c2f5972704ba099c8a091a72e8a477c15e8fdd022e4a54d33862486ab17dc501408d807200cc046939b238e2f6c251843313522fba154c0390de2440c154869b006602342d28887089e471c02d8f9906aa09f48b797970c02337c8f080a721421364819803b0362505cb80921486ab2eac154c033011a169401c829522de228c05dd1df140e16ea02dc2a90fd500d60dd821c806700e478e803305460ab47cc8035239e016c4779273238d00d601c80330c0a0a8c37898250d32199405d8985006902eeacd93d1298d) (q (ReplayFast.packedGroup 6 0x20a416e92f11062079442587d12ecd05ee033817f19ae150c25c95b70c920cacc0d943f0a36116c231803f2b8e22cc20d86f52472457a036cbf51796019c0bd806d0fda681c1da82c108b20f7c18f932688b30d941ad8ad6863f55345c042c180ce573c0bdcbf502f62f2a123c36900ea309cb0181a0846b3d5cc8486493036146c095967e82f701b411a8213274605ec1e5806d046a084c07e869b06ea42fa11ac3b517e6668456e414bb37a21840a598ae837f12ccc5885432b6e19240dd931c82ff29ec0adc7372bfd01c612e8ef480df065403788e080db01c40368bf515ba2f2c52e8883076a2602038c19500da163c033854314ba2fd40ad8bdb00e2573c5de817f2e321cbc54096c124fe3cd478282f71dc505fe0ca80a702e2054c0498eb882b729745e597bd277612b45f796c317d1052e19b8459190901b61da8bf31796643c5fa406780ce01b4099c0051ad102d626b8005029e21da033c06d0b4a0ed400b83cd2a7a019c1da806d026602d40ad82130295056e05394e5274612d41088793000a2cf46b085d3188d02d63c9800509ba053c0778213016a1d3a099c3bd00d9019e036800500ce2a7a036cbf10266019c0ad8a5d00da163ccb1953d17962ef45c097df15b901b61da80670266056c52e817f00da539425d953d0b4a0ed4123879680db1d145208235037e34f45c7927b00d908d64f1831e837f06fcb3d80e1058106fe1098587122505fe11a817e82b704cc0338a5d2a7a08449d1815b02f72fcc0538bbd102a2f2a0adc2112602143c9a5858f0b7a4e8c0ee87a32af660b4b5086670f9104ce5f881bf0266019c0ad93a30b1a29745e5996302f5056e0df813300ce0ed40ad847524f62e0223aca5314d2296451e8ab282b706fc3d78133076a137c0ad80e102f60c7e56c8bd90ea6029a0bdc3cb0f5e23d4097817a837f04cc03381bf079a08d6533927b14b506fe09983b5079a05fe4698bd682b7019c1da83cd02b504ce03381332746084452e4133903a019c1da8133337a5264c8d886107aa0464d2d8a6882670ed440e87af0265056e23a8a5882672a4c5e5406d82e22bacc69904280cf019c6b486a500cf019c6b6806700da04ca0acc0a71a2e436c62341338b4a02de1da879680db0f3403383b500da16943cb406d837e01b4a72858d09ae019c2a2817f14f60c7c0b488ff2f3a60e4172819501fe0f2c67080d117961f447b48f411d4e3e2c7c18029026609940ad8821104620c442882dd0b8208d2036c06d00ce16941da810b09b62f5a036c067037e2f2c07f83cb19c21f4406883b51eb2083c0538d6b02b2311a033d447037e019c05b806d106a4e8c10787a314361c040028b81177a0dccc3c406da746083ca7284b9095a01b205bc1bf00ce291405b42c1800a2dfc5bd85330d01091e0028bdb17022ef4299965c816f4e8c10783b50ac2296a033d447037e019c44183b5079a02dc2b08a2c816f00145c08a7d177901b60028b8117de11dc5f44067876a06fc002854517e6029c520870d016e019c988814306b201b45c041bf848e35a41238b3d048e16941da8797048e35b41e5824709fe1e4c07f8ce1076a2f2c0df87d1014e1884a72881712361254aa382c12a2113fe12385a5076a13fc0858bca89ff091c21ec3cd1ad5091e1238005087a1b34467443d848e0ed44ba824709fe00141da887b0b1e2b745f4986d087a2f6a43dc00515d2667c60b481d879a2fca123c2470d4b00145f84247876a091cd349446848f13fc00283b50d4a091c40e8aeb17fa30441fc986f10f621f240ec247000a0ed41fc887d116a2fbc5de8be930de673405346a5879a207227fc005076a1a9436684ff11aa0f3435283b5048e0fe443c9a87288d23563528005076a24445f88005048e0fe443c933b11aa557c5fa49118d4a1b3407f9ab491ab001457496c3182d1a9600283b515321a941e68bf1048e14cc3d1858f093610b423780ff288e235438083890f9246c437884c4921b03ecc6346a5876a2a5c0028a99076a244435289bb18291a96002842d103a26ec57586a5121a2f1a488c00517e20f2c4c28005153210b4237859d076a207454984cf184a05fc53d81dd129a2abc3c98aeb0d4a24445db4aaf81fe0344002836733b643dc7c5916304fa2eda54dc7f315d12a6600283b515322a6c4dd8be69537163c00293df1376304254cc3b5130a2a449ef8a978b1a2a4e0028bf317e22b745fa94a1014d2a460028bda93df4b84ac8455b8ab627ba543c0dd0b352a160d991b28b37107c299859b030a1d54b45926a94ff53fcb6893f694fb0dcc1f098993399161e05381bf0b0e1c3426f817d1d362f1ca508bb889bf2df426f8b8e8fbf0d94cc9417ba9ca0ed41e580a70e1a29f4a45817b0ea62f620bdc7df02f529f60df8b7d0fbe2e3a535cc13000a364252fcbfb000a35da52dcc53000a2e32528c8272879293e3ad854319fa0cac3c6443d80e214d41bf843c8b2f36446bb859718a5293653d92d090770ed42d2810a8ed31e4c41d96248c570db44de4597883e126c2cb853702fa0374abb862b24d61da4b4548cf876a13fe4678c14887b129c1fc843d0c6213fc43e4a4b8c521bd2522c793076a676a520c587014d28f61f093f08fbf1e4c0028a3d0fbe2b4251ec3e1331223d2469c8d315d1244e0028ae115ae0dcc033491186fe) (ReplayFast.packedGroup 6 0xf44aae996308ce12543e885891072206cb418a9e865307e405282c101ba00141da8d671ad61c3493d8327953e1e54b12431d800a18ac59e41f9814a0b041da83cd03f10b0605281f5046b17b4416806683eb0294002962501ba16d208cc1cf19c64b5449440dd846a04640f2806701fa629c05280051ac22a7c6238d6901ba073cd0d999107aa1a8464d885f03e908d611a811903ca019c07e80a5076a629c0028d61153e311c0ac80dd29ca23cc24a859b1aa10566002815883cb66a4033417f800a31445a392171379046611a8067314e008405280051a2e28bc59e81191ad21d6cd0d87f107aa35ac4839571188d04660528005167a019cc538d610232029c4798c25352207946a84119846a02940028d170eca046418f817e846b046405280052c4907e60e780051ad6501c59e41e599ca2a7a0bfc19509ae1d140b8838b2ed10466052806702fe09e41e9858f0ab24eecc538021000a345c5178d611aa2311c3f8818501c60f8c0e78d6903f21d5429988412d9248fc54f945d097e04620bfc1e5014a00140338a2f02fe35a411a8b3d2a8222740534235800a03f4cd48a9f0856311a0bfc067314e00842a1817f149d07960528005087905460f28d5c814b2f2c11a82c10b1e658c56e82350582163ccb1831d0fda054403387a92b425ef425a80a509262ef45c0845934360f543ad8543251a0ed41e7958b07de1f2443c870124ce238cc4480e317ed0c7603380a5046a0b042c7996502ba658c0a88389063a2f545dc8bc117a62f240bb863102e22f3c813431d846a0b042c79965014a658c1da8bef17e22b745ed87550a6e18c4c9b40a580ce629c16082350b1e658c58b947f0a1a4f540a887a90a0e1674a5f96990d6e12fcbde8d59063e0f3c1ca8391071655ec33680090036029437f87c92cc62f2c22c8f74858308d40a88067076a20b4160831d34360f541938bf3177a2f2c1ad8bef07e221e4933889706522b7492e814b17d21d2c5ed4329ac26624c0538a3913110c9e0338235105a2e0218ec82d17962fcc4cc8bf0858320b425f80fd29ca0b042a19a1b2e460f543808bbd063a2f2c05388e315b90c765c68a2d2c262b42160c17107120b0490b89e7180108d611a831f14ba019c0a8831d064e2ef45e589ab17010c9ecd499950ab2485c5738bc3182616340c0930b014d0c7611a831d063f1ebc51b431d82a2019c160c765177a2f2c5f9837313320f5c2d9820f07d627b211ac27914ba08d41608bf1179605440339a1b07aa2ef41da83d30ff22e0416ec9ef2bdd0b065f78bcb14ba05445de8067076a0dcc1e9858f0ab22e0448183d91a0212541f88bdb10f261b453f8be8846b25844ae827902a2019c11a8bf10fe20f4a11acbcb00ce629c5f48151177a09e41da837307a6163c2ac9993170107965558597169106961b18367174105ae29c873d121905460a88067076a25744b0816b0a86495c52795012b6a15a4314817f092a0f54ad08bef0d422f2cbfe83f482d70f345f8815117e6019c2d98b811fe22f2a0a8c06702a20844109816b17e206945f9858f2c825a920d2c15100ce25744b0816b17e2150c527817f17de2f2c1088b8104262b740be83b534360f2c1ea817b908e2eaa0b5c151042608445e583b5103a2b7429b837f17021d541ec882b1506050c380870d256e029a0a8c16b03de019c4ae8961042a05446179ab482a30f340a88bf10a6605ac0f78bcb17e6265c0bd416b82a2019c5c0820f15ba0f340b58199b32a2fc20bfd4b525f20cac189934282d714d4033816b02fe2fca0a8c06702a2293c5ed864905a505460a88bf114ba60fc5e5417f8e1a05ee5e583b50495054603383b502a229340538b81041e29745e58add0a562e5c49a8f4482a3019c0a88b8102d722fc05341519702019c1da820f17e22f6c5e58add0a5215041bf815117e6163c3ce955d277661b424a8bef17d20fe4125887f0e0223a43e48677268105465f88a5d12b60ed40a883cb17550466a7280a680db01bc470807315b5019e03680670232573c41d411980da001408c8d6c829712eccfe411980da16941da810b00da05ac1608067337a646c43098af0296015c08c975c82d701b40028b3d00ce01b40bd819902fe00140d2823503ca1cdc0b542c1800a16646234235800a65942c681e5945a4e4c6bf41a580da05ec1da81a4833300141da8c25033208d459e8005034a28b46aa817d270214d44218c9f272e07461b4985a834b00140d28c468333309400282152b12029c0cc8b3c82f701b4002806702f605fcc8b99690422540424a8b3d000a359c6a88d6b2afa35820bfc06d000a2cf4036806703ca07440bf80a702d7150c2c68a7b02d65d243c341e58e021cdc0f280a683a3019c0bf80a729ca29ec88c844d0f0d05fe036814f000a0ed454f8d670ed235aa0bdc06d000a019c0bd8b3d02fe335c0538199824e00140a781d103320cac19b80930e120b020ccc14f05ca00142a183b50f12024c384835906520c4c1938eb11d5a3adc37b85f5033107460e8870103cb434c455883d029e00141da81e50fa258920e8c14f05ca049c00283b501261c240e882c1063a0ccc0028709029e049c0028d6b147651d47808ed50e0e1c540cc42c194763aca0e8c14f05ca0ed41ac832906260c9c3bd8eb51d6e3ac475685e70dee0666a4f819903a2)))) (q (q (ReplayFast.packedGroup 6 0x27cc456842f033505ee1f0817a81bb0f7cce2400f801e058c06e414b8c8e2ba2013d6c52a5a486401340dd9ad6003e0a58067001e03740e2814b01ba003c0338d88829703741da990f0295037612580dd001e092c6b642c1971e001462a424b876a26b41258d971795092e1da89ad188e003c12582c1058f00145fa42c1801e35b4125c24b076a26b2125c1fd0796092c16681690a7e09360c5820d3402045c0e1424ba32a2cf211ad19515b107f606d80a683f3127c6b041e59f020a2c87141c5800a30320decc4d000a2e1a0bdc87909fa499c99d85530aa25e9208ccd95000a305a06ec005001e2fd206dc5252929005610b90a6801f036c007801501ba001403383b512d225b4617999533222b8c5c386bb0fbe2fe206ec015000a003c2758118801f036c3ad8015000a019c1da81bd01ba152c1c1817b001e64ac4c5933f066e1ffc6ac8c2f12c6253c201895082f706f400a800507962fcc00283b502fe0f745f78583000a157427d817a82ff00145c040dd837a036c00a8005076a0374cc89a1b0d7607941ea817f171a2ba43ef8a5e82ff00141da858302fe2464570417f8a62622c46293db26cd037600a8005037a0ed406e8b8d2a462ba206ec015037a00141da80dd15ca548c5c440dd82fe14c4c4588c527b603720bfc005076a2b444d4817e837b665406d4163800a2fca06ec3b51365036e00a800501ba036c1e58bb4802b0fec0b18067037a152c1c1875b32564cfc19b8015001e1ffc6ac89c7185d003e006800f185d00563ad8383267e152c0c597af038a071c617820d002a003404741f58a4a5d420f4c22d0456064a0d0c5831611058e0de816303d2019c6268b4319420da41da8bd1137a35ec0f283fa82c72cf46b5853100ce07a410b81bd311622f49cb816303ca07d45c9818106d2068484a8075065653345e441f58a62622c45c926734360f54b3980a7253e306a0f2c75b0e6e14f44db92d1299a524c18981e482c707a4298988b11764c6c45c92670b060ed40b18b7d17a60f2c670867f0f7a157c67d416383d214c4c4588bb263622e493383cb19c207d4c6f816283eb157c67d8c4683d714f43c241e9b32a06f20f2c4f307fe105c00689a2837b0374b12416397a652a4627411980ce06f206dc11900ce058c002876501b606f61e58bb082c71d9406d81631ea905fe1e58ad482c7627446293db0e1604663b280db2c49037606e8a6b01b703740b1811901b606f4a00817e81b703740b18119030e001403380db171904660b180dd023206f42978005076a0d9c12583d726921c042ae8c030afe43d20dec0dd02c600140338c0a82ff00141da987f1719046608c816301ba00145748a672fc22e320b1cd6b01bb058c06e8bf082d712946a8416382c6627446293db01ba0ed4cd28bca82c703740338bec82b3125c4c180d70aaa54a2093d34507f10466033893681bb00146b4811900ce0ed4093815928025a5c06e989d11764c6c97880d72802162c00287d1153e07ac2af92fb0f9a1c0405390f50ace5bf424f84a51ac208cc6a8415981ba0014c608c468297019c6b2412784f20464093940105a1049e06e8c310bd9046600280670232049c5968c50824f001408c8067168e585c6c241198232049c0338b2c824f019c06d85ec82330374033821d186216cc2f640dd80ce051a06dc1ef0ecd034629d8162816b032c85f40a58a760932033c0a500ce0ed40b580b501a2036c3f69a070926001459e8c470582029a06dc0dd1bba02d2068c0a5016a03440f2858f32c61514aae8495000a2a7c62381cf063e1f4406d83e311290346052806702d60ed40688177014e20b40bf8005063a311a068c0b50b1e05ac052800500ce0c7c1e78559135e0e243e880d1042a3d2a05ac0a500ce05ac3d48005076a04644168159343656841ea86a1016a49740a599fd092a311c0e78d612cd6354205ada1b07aa049c0bb8235037a02d40028b4120b6346a05ac1cf016a07a4af68832837b00146918b49260635fa0acc82d000a05640fe8c4682b320b400289af071207d405394e5097605640e781bd1a4229ac5a395591ab506f60028d17167a381c6b54159800a3144579848714b5046603380a502d61ea406e859d076a05643b285430eb6686cad09995072a07e42f68119099e53949d1858d0afa19ac23e84c50d8a190c21181bd0f190466d0d83d5000a345c54f80a701b604620fcc005042a4e8c11a81f91682346c82d8d7e846b00145798a5b1866584c5164159814a05ac06e8067076a08d40f282350a8a049c0028d171ace35a46b58a9f143a311c3878159030a53942c683271ac212b46a882c7108657ba193d4e5092a073caef8a7f1082242c51a855b0f7508d600289af071207d4053889b274507d600284d7016a27a20b5c16b01ba0294033823503ea658c0a585690266293c1c195a12d9a4a6211ac067046a0c9c52680a6864f02940b58132846b029411a816b000a019c1da8133167a0b064de99cb291508d6160823501490b060b580a500ce0ed416081ef042a4e8c05381f983de08540028b3d1ad23aac1ea95b482d7019c16081ef03f2029c2c683270f3a20d4b20816a864f07e405393a329ca04bc06e80a503f2029c9d182c103de08542c690f50e0200141da8d67064e35aa0fcc0a50582073c00283b503f2151419487af0b1e) (q (ReplayFast.packedGroup 6 0x35c47640fb828a001407d9a57044103ee3ea81450b0a00140ce80fb139a270449689d7027668042438991117103ee12684ad0b2205142678005033a169407d9719265e01240b0838b044103ee3d1853f099e00840c585a307fe03ec54e8aa709922aa4c2a983484432a741108aa6895b00140ce87d5028a062c2c281f9139a270449689d713ba04ec106958d117109363ea8145000a075c4e689cf125a275cb6a87fc83af05140eb824d09fa695c25644fd800a2acc5478713266512b60a284ad070e6a62256c005095a2aa45598a8f0b1613f2256c1450b0a0014d009a0501ae0f5405384ad0b0e153c09c8d14849b165c12643138ac21a9c99e424d8b3217340a2800534026814126808901ae0f5405383130ffa174c6b34313993a0c4c2e9c4bd2b250c4e6b9869506261fba2e6c585000a3544b908d60849b152c12641d78b2e075a2d3c6292599165e0a29a570b31075e0a280db03ae0014010859702be2aa455087510f5e2a8c1f286af0e361f722cbc585000a12b43a88d512aa63582256cd752e42356a0ebc0db0f5e051400281d7125e2a8cd538d49154d08862c297f90b4d036e11080db2a7908860028d6b01b6659c09941f981b6051400281f9044227941ff8aac844307e406d8145000a08842e683ff83ba062c106934b2e16491ccaf802303be0e1a0fcc0db028a062c2c2800504420ffc6c98aad1b0207e40ee820d2696657c6bc8755027234940af81df1abe4fd4011849702ca165c0e043ff828a001425683ff34ae1736554996715550ffe0a28005014e0ffc5358aab02be04e469143ff828a001438d83fe895b051400281f5095a695ca4a8aaa895b161400284ad14d63574d168d76895b00140a283ff0e36029a1ffc3ff119a2aa21ffda0507aa56720fcda571559036e0028d6d0ba600140fc80db014e35ac00281450a96062c1ff84ad0c921732256c4ad0bcb00146a844ad8a5a52521ffc3ff292a14b430989c281b7001406d8d6a83f307e406fc58501be0c9e0028d6083f307e42e98145000a08841938d95155a349410684ad078e32a46c0835d02ae1c5cb2488ab10da0c4411889548b37695c54f4327800a08840fc8145064e083454f4327864e051400280a7153e12b60ee995f03164d2ca8681170d090c9e0028d6b0a4a0014b0c8d1683f30c9c2e981f9021909d60399a8c83f305141c1800f0a96062c2d18585000a07f4267816912d61cdca1099fb0b3612b4d0180a50e9a1d641a283ff24e6159c2b4856b0d22113c9ca8933029209d41ea86750d421f74490937503f216b20fec00503fa35aa06fc0df1401174e0028d6d0ba616942f283e510cd17960cd8005153e00140a2854b03160834d2b84dd0d8e17946c78ca9090e290a2f2c6c7028a083400286952181174e0a281d705a50c9e002814503ae262c5598aab01b62ab20ebc3830a96075ca1c424b81fe029c0028ce325e222ec12541c5864e50d40e245c1a94a326a2cdc16907061cdca10927f068916660028a9e8b2f0d64b2c86371951162ebe88d528abb326c1b58d51193635843aa99ae82bf0224a358549031608349a5816502be15722c4c49d1ac1161e00281391a3115862548a9e8abb137401192ab2f1d156e12490e089ff169c2518635254113f60ab951889e75bbc84444df8eee412a26ec5a32e7a30b4c1e44ad8eba535a0cdc58517d505160a285a5165905160778531274a22f49cb960b033603bc29893a5117a4e5c25684df000a269c4d284dd028a348226ec00509ba33c464444df89be677c07744df83361694002978689bb00140a1814f0f6512b6002960b1a4907163ab83e5341d066e0cd80ef274a22f49cb84df038a1fe42568c8f07d6077400787a32efe168c4cf87c10dce23f43b086bf26fd07160cd84df01de4e9445e9397038a1a8cbdd84ad89ba029a0e2c4df01de4e9445e939711724cec00284f32f76029c0e287ef095913ce26f80ef274a22e499d8005012a12b43f78d6689bf169459684de89b752544ee44ad800a13ca167c38d067d066e256819a8443075c497419b833603bc26d80051ada14c41679195274a22e49f7875703020db4110800513be0512167d49514d5066e0ee82cf001e001426f87310f4602543e5977f0d122cf40cd84f39b024a7c654419ba74a22e49f780050eae066c6138c9e833706049d288bd272e22ec91f88b90a621654002814f121e066c6788359132a3264c6a933e89bf00140778d6d000a46546b544dd800a53bc6b444dba74a22f49cb80052f76029c0a78cf129de3292262c79d2f7112b600789f8839b07344f08f2480df03fc03744878d9a283a23bc25d0c2111d603391d688d3003c9564467801e2a2a06ac00f01a911660028458887b0bec403410b801e042a217c5e5100910ae307927e88371eb42344403801e583a1fdc20f14250fe641a90aa87eb003cb1a43f180ce27c21a1c00f06850cfe007833e868b003c1a2433d801e0cf219dc00f06750f4e00783d287df003c71f43d1801e395a1e6c00f33710f2e03399268557003c155438bb1e21ec219bc5c713250cce10695168657003cc30432984c65a520dbc03b036d0c9e1f2899a863f267c47541a5800a069218ec36b34510c4ea1a993083235cf412781912a39003e1e6800e85a31924668424b953e230c6a841c5a9de362a0cdc4cd029e) (ReplayFast.packedGroup 6 0xb864e582e08f7b272c0da88a484ef0ac416582768d470b9435143c5878a0edc5eb47bba4da0ac23d9c17f188d1ec6216864e8f5b48a4b8f47618ec239d23cdd21323211dee10c877b21291e5e1ad835d17251e56bda8d5715491dee10c84f28ed3019c1da8b7917262e945d1932517391d9e73a8e4f05d239a23b0ce4f06063a622add0950ab641623a9d18b203a13648bb4519a24609f47da4201ad56218c10092208a13142428c87888e9f317444c474bad3a0e44a7d45278e9609ec293474ba2060a047b4447188e2440c7b4828d223d11c63a5847123b51d2e14482871f611cf603393648e37458c8da82851f151c5613e90f68d271a4c27845318a620dc4b844713a0fa416413e8f588e23455c15b92088e17416484482f721851c1ec42894e8e0b098c76846ff8de20ac2066c0cd05611bf6492880a85cf0b9c42946f78b8a5b4a373c9cb04565872365c005177918860c283d90c41009e0c0836d004d1a8e1e180168d2b0f7ca8846918d4613c2346c8c506e20eeca2542b185623d7427846858a5e4ba4c4e4681897a6372336c1812c1919aecac90588c5f0eec8d344f189e22eaa1c5c249071518ae0be898c8c4314944849456839763640e598f48aaf155c99b46138886114c2904611b30e184488f828321c5184613d8289230d183e6b2800517d9162624e85890bcb00145f445d593a6007c4ab45d38456591a2e6cf2d04b6454a2e1ce4f1d1e09a46f745c1983600145bc422f845e3c9a2cdc01f002d165e7538f6904d23eb22c5cdfb1bed0dbe1b783731741161e5ec83e916f9158672e8e4e8abf393c74a8e0c8abb032c840455b8606430a2a7c0a92bd619c42be44fda98e424a27ad059217e0a2c7ac40d18f2603420e8c53503a1091e0c08246887b062cadc42e7a03e10f417e82e7200d136e3ae94ba899317bc50144ad8a7e4a44b6b981711190eae2a883aa88ff27ac12843b9b2fe57ba1c5d1371dea099486a434d9d2e3a2426c8e20867b0d1409e833c868360f4b7643318eba151cc73419d86ba0672193d2990f19042e1da810a864b073c189c75533690b863d492a3075d0b363a8870d317e5442126c68d24464e54c7d424b865a13d2110c5412f9507f6128975f307a17143ae991d0f0907e65e28bc334562f1a0fad3e72ad507a62e482e283bf1bf4c1941d784a2093c2e8801305c5068661383e510ea56720cec1cf10e252a427c9730833760f483141838f264cc43ab891d273a33b200ec01d0022002400c810882ab0b8c872414587925f8a07dc34501f60cfa09acec31d961ed47644109ad96606207dc3212885037e37e833e81b714c40be951a81a314c40d040a580265c3a010c6af2679007e00f8155000a037c5128d6b000a008409a977b1a2d00860a2801f02aa20d406d80210d761202010c01f028a20d406d85a528025a5c0078f25281200142c281350aba00840c1981e8043168c0a2801f106a036ca0081e90b4a5a5c06b818b07d603ec193849f03be003c79280a90042502417081dd02d203440528023254a1d840a4819c81f7007c0a288350335007e0aa814503ae042400f879d03ba463c1f59401090228841e782c50759007e08480fb003e00146c98d8124823492084c1d702aa037c0f4810883af029c09a88b7117a22d429780051ad6001438685c08337036ca00859883070c9418c96de82ab00142c28d07026b04cc07dc01f000a66546b640df803e0432026c0890ba651aa00fc01f009a037c07f80fb0b22267c2c28005138e05546b4852f2dc622f445a85c10e02060c16640fb8faa036e00289c701b5037e00f814501f6001406f819b153d01362c2800509b6007c267814501f607740c585a30b0a169400280df0f4616443e0804d026a066c5538aa90ac21a9c297875106260f54a8e83b923fa11fc263419b8b220134267820d011253641c541358b22133c997816107162a9c2b08d8281bf1f5400289c703f1007e0539219117a22d445d923f11724cec9f7852501f6037c210814503fa00144e289c9003e359c2578c9b033635a43a8945d0b820f94124836b25061c143889535026a18bc3cd85c28337001464d864905a267cc9d88d172eb206d42ad401f8336007a06fc0df003f03ec0ee87d5028a062c00281d7045a1754006801f0456176c49689cf041a695ca3593fb139a1b2c0ba83310d5e003c1c19a0d13b66a6c4ee40fb83ea092c2c88145106a267c07d800502d6179429685850b5a22f445a88bb25e222e499d89c71a2e2fac6b381551ad20f94a5195350e02157c0c1822084971f5400285e50a5a09320fac0fb028a00140fa816b0b16062ca8e83d50bca13f425685850b5622f445a87572c5e4cf42af8587014e00140b5858503ea16ac45d92f111724fbc0a283410a9e345c26482bf27fe092c17f834c8b17001407d816b09fa12b42c281f50b5622f445a80d70bca153c00285879ad256ac64d454f828a0d040ce8a210e02132405344fd81f6161400284db97d6359a264c00529fa055c68b44ad800a07d43ea824d89b6036a110c9f719c106762c280051b56338207dc145000a166c0a28585000a03ec4e689c1125a125c09d9a011172035c4df40fb833a008407d87d5028a161400281d702aa0ffc5548a9d345a2a820cec7d5028a00140fc89cd138224b44ee8497083e6814d00879307aa))) (q (ReplayFast.packedGroup 6 0x4cdc48f9433058609245d0469593be1a5400298a7182a1e4c20e8ae68d2b277cc539917000a278451f8a6906fe0f7c34a9a2b123a2a5455949e193be629c36683672fea00143f98aea93bf645c00286cd14d6299c54d84b33379276e0028a5b14d6305c5d1987b17c9275e5138a5514ca29a453385330c6e1e4c930465d8cba54f209bc383026d273e8f291e31e424aec7ce49cb8922123c2859610915b02a44564915803e2e4a436c11705a51ee65ea801f1b09185e2838616898b185443641cd87d60732249c4c509251c9e48a87b90daa1c9a48ad44b1229155e3ea85570ea20dfc0028b8d07be68accdb80a7274606f22abc37f032a00145c682c1042e272c05385390b1a155a4e5c3df34550dc6002837306e22b9a4d9c0671365271e4a1977b1ad11da63b48005194e306c9c98ca880ef014c03b49c3ae3e4a6ccfa49c195e62d2c6cb8b4881a3019c1da8ad917a22f640688bd6937b019c1da800507e606f456882c101a22e32298ce251c560ba471444f389e642520a5c14b0b0626f41eb8530937f250c0338c0b31de30324dec94331de2baa4ddd8ef1749258e4c48963000a329c60d8d97195126a688489a923cd18ee3c3863b0f0926de0dd896c936706c410e49af900a644a4d5d191128526a68a384771f39269e7758942934b2f6456c8bd7232a2f424d1c6fd1285267e4a187c30df9266e88d903b061a48124ccd74f2421265e871901d061a462a4cac13f07320e4410249939312055c0028c9e932322444c4498d876a258c4c480051dc2306a4c4cb7907e62e4a4c2d121233e0bdc906466da9be4e64336498383661c2a462c1b3042d1bf637e90eb118a46824c0d1ed22120c3481a4975928625b6c86905892d744548ff830d2071231618690228943019c25083f3118a12a424e8a7292c7019c60f83f3194112864b18d7109422a924b1c4a9093a2a82462c963094223124b1c06718da0fcc6b848c580ce29d41f98aa481970a9400780cb00b60e5c2e388c512c319ac4a1413996fa04e4628495d92ba437c1458f7c92bb09fc1428f6486df00141b7416182c2008a27cc24933c90fce002806717da0f644a1835b076a0fcc43c93ef076a250cb1e84f912860d6c0028ced172d255e7228e47307a432a4aac0670c1d25463448862929f038cc98494d846615dc4bd4943801e345c00786ca8c9754043db864a917f22fc792445988b22b641af8bb88c7b18f45a148618a962182401c851100508d65e8823517b1052e0a58c16926b001400f8d8692673e0c7a082f91f69120e26a994f0906186a07dc53d0e6e03ea13cc27920bd1eee13c87ba8fbf09e4b7b45d384f21f7a2a7c2790a9d13c62e984f089fb09e427e40fb84f203ea00ec01d09e1042608484f091e309e447841cd84f20732443c279110d24be13c942e925309e4725424184f20902407c279101d119623284f087f309e41fc492584f2556a371c2790dc50dd613c83748837106c2784149829213c2490ca2109e1068e13c81a2923709e4cad491984f24aca489c279346d244613c9012921f09e4958490d84f2660a485c2793391242613c98e8920f09e4d4748fd84f245c2361c6c309e123d613c894291db09e4c8148eb84f236a2471c2791d81235613c918e855f09e4157446984f211a2469c2792a49233e13c9772919b09e49d648c584f257a2461d4e109e122fe13c9944917709e4af548ad84f259521f8c3f109e1091613c82449047208c27848ab84f25f3a452c2792bb9227613c97748adf15bc278489b84f249b2067c279019d226613c97be912b09e4b7347a184f25992233c27908cd1e7e13c92b48d3b09e4965467184f219c2151c2a309e108e611c84f0854f0a9c278429f853e13c21e7c3cf09e10a8615084f0854b0a94278429b853613c214bc29709e10a3e14784f0852b0a542784293852613c2148c29109e108fe13c823e847b09e411e468b8d1613c2165c2cb09e11a6e13c869a89db09e434e40d384f2034a11dc23b09e10f4e13c83d2818f031c27840c9819213c2139c27309e109362c6853900ce4cbc39797190f3e1ce439e87cb00921e849c2824d09d91ce6033916b0e724462446c9851acd21ee1ad954d286d0b761eb82dc83b7076c01148779e3a3bfc1408ea690eb032c829434ba01a401c1a5900490db19bc2f045d39396174a21ec9cb087909364e5824c90cf272c51941f5939607d20afc9cb02bd04264e5810887ff272c1ff405f9396017a431c9cb290511964e5846486ab272c1aa461b9396186a3d3c9cb0f4d04de4e581368293272c0a448619396283240cc9cb103103664e580d889df272c277485f93965ce2429c9cb2dd521464e59394908f272cca84841939624ca41ec9cb165d20ee4e589a29073272cc2c47f193961fc2419c9cb354d1e964e587a48fa7272c3e9433393960cca418c9cb276d20a64e598069047272cbeb482193964a8a40ec9cb2961206e4e58c2e902f272ca43481593964d62405c9cb25e9201e4e592f8900b272c9f347ff9396492a3fec9cb249917864e585e08047272c01141e5b5265f7413f81e48fdb0fa482446a38d46302212fc28d21e6434412f8ede84cb0a241328f0d04b23bc2132c26504b644d23efcdad34951f363e682891d4a09947c447cd9d3a3d6c12f8f5e8f931f2488b827b23011f26144828321bd) (q (ReplayFast.packedGroup 6 0x195632a8bec901b305400f8dde8f9b1dac88d47c98012068a3d5c771067a04f4872854c8f3b2f6c2528a5c8ee705a4b154771868a232c2a6465d8cba426a3b1cfd11f9e1b4c7e64671a20e3e6c14391ba840322ec368867104011c8ebc093eb14f100ae21b907b00566982164c2c91e7d1c26851828d1e9d1c0e848908b051a3d2a1a4c34920d1044628a851109aa0442370c7030dc20a0c14490dc8dc345ec13d91108d833b441418ede8d7b3e94140917a8d17181402383348cbb68fc83b8f5104f60ab482846438c863df414691808c870a0c1408faa8a4f149c8b145e780ce163cbcf45e18f9220322efc0750139174e334860509d9065ea328e01032e693a2c3c765114109961418fb0847f1b2c5dc41e9847a08fc00581e884bf1f34132825e8aaf3afc13d8eba8a9f25bc32484af0a8e4c7401f8a8d319d15363658d1686a309a47264027830200141fb866110f221f444093ef116a4e5c9ba83510ee6622c2f380268a07428485f828920b113861bd906e89a338e4c4e44c587d65aaa255d5a3162a136c35e880a893712cca7281628393177c0e4443d8eba12aa20ec8f50ba5106e3f3858684eb126c13a43c589362a1a123c535048d031632180c486cb0f0c1e241d18302074211bc20d087900de01b8236858708ac26242778d16106a0ffc22d0df617820e5c79d25ba26c441d95a10eb61b820dfc49911250526b65814882ff15344464163800a2b740b18105000a64145ed416382fe06fc0e581ff02c505fe08280ff2b1206fc0bf821483ff1e4c002841d15bd06fe0e593bb000a029c5f481bf0585072e0b1958903fe083c3c987d5000a1f9c0e58b8083ff001456e875706ca5d320b1d3bb02c505fe9ef8567246a01542b585692b12019c0ff83ae820b001452e80fd020a150c66b947f02fe01543ea806707da5af20bfc7d519ae1f9c25f97bd01fa05fc0b18793000a072cc8a8ade8397038c35781ca82ff335c0bf41058faa001403384d110be12fc07e94e509c2140c58b82110ad616fc28799692696080c13b854f17e6045c08283bf0595041608291cf086a3c7213bd8732b3656bc20985c704ed153e10890ac8a0700142818ad089c351e43d944d190be1a9448b800501fa2b721fec8170f9d0fa62b4997a858700145f98bf10faa1514161820f17020f841b3865c85873fc43d9818b07b60b0a13fc8a131f209fc58642db84ba3bb2036c0ff01e60014036427f86d22d1a136c00507920f0c691411180d2008a07ac12b012503ce3848722819337ac72d8e7b04fe390a04ecf1d1e6a1ed4798406f80be01bc02a98a7013a345a054cbcb078e35aa04ecd6b17960f1c2cd406f896603d202fd8a700aa027402f8c47179635ac6b69515153d017e02f8055096635a498380a680bf01bc02a80a900be06fc6b4405f81520324037805f00aa12ccc538d69188e2f2c6b68d512a42073c3c983e90ace1b0468b99ef0eae0614ae140c9813a01546b540a9813a01546b58055314e35b454f8c4707fa073c5e5406f80aa0854c588d6900aa12cc04e98a7042a1a7c053806f1ad61c346238bcb26722cf2037caad155629b452c8a4707d2053c98640638a1616fa02fc4b30dd2272c0fc80a90ace0b6a02ac4b300de04440fc805504da12cc03780a90222159c374992c80ab134413684b300de02a408880f300c6552445897ef231a613406498a70fce019c2ce822b2fda13842b285670ad215ac2c69717082a01542a1805f051e1d6442097470c1a20541714055813a00142a78bf100aa1eca2a7d7ed096640444e744e18966548413680a900de0444c2697ed013a629c0028b97000a54f43f384e10f662fc41be995c89c30014532837d13ad134613680a9096601bc08880f300c65524458829483f316dc26885bc8223044416541c9902a1eaa088c26d096622ec485850b023616fa075c37d06f62b9a064c4b304da01bc054912b02224fe4c5890f1314e03ac06480411176242c615854e81d712cc136806f015244ac088869f27f262c4075829921e2629c3f3800500ce1b9c2a785450312070ca4881c909c21d141ac905703f22efa2a7c0050ee2263c281c0050aae0b02136c54f000a2fcc037826d096622ec2478503314e1f9c3508793077e654a281d8a7058d09b6459851d0a16146c2ce85110f7e0a4c14782cb0842153c03798a70d9a247c374826d0eca0fb41eb89a884db1a8413681a50fce00141fb89d70a0621e4160885d0ec5247e25989ca8a07276c00283f713ae21e4933933b2a1e54442819361171522ce259848d0ace22cc2db47718ee22b422abc557171522ce2a284b3091a159c037964f059608523f3c3dd0fb70f7c1604695800a2b722a7c4b32aba272c285890d272101be259806f01eb557486385070a1603d4246857711760fc207ac58f0b3a07ec2a7939080df645c07a98b1041e1f6c0ff869510be0f5c002809300de1f9c790406f812601bc790485f800a29723edc163096603d4a9085670ad6150cc53822b091e1234350866f0a3a146c10583d5000a2fd43c987db12464f6c00289ff20620eec1ac885f17791a562598649084222ccbf640f58966629c4ef86950a8a083c2dc869f0ad6537407a83d5041e1514053800503162fd4161da2b14324c3207ac20f096615142dc856b29ba0f540c580f501ae0014c53826d182a) (ReplayFast.packedGroup 6 0x150c033817929ca54042db812b023604942b385690ad656840cf95312d361bdc3a4822d0f1a0b0c1588cf3076108b6033877f065e59fc15884eb084613c20cfc54302f216dc2b495a133fa0894517819f045a0b741978384845b0d64a7285430b6e15a4ad092dd07aa540410899fd0d7e08b216ec0672a020494158866f33fa20541c2419f8eb605e42a185b70ad2568400696cd064d05e6006875b0a86019c094812f097612d492b85692b425a6c37b81790f1a136c16197b3056105e6112800d096a04bc92b85692b425a6c9d186f70e92159425d8129092a1d6c2a180670b420cbc158924f0c3e14840bc8225001a5a6c37b874907060d64350819f000a2fbc0028add172e2f6c0df8be8833f2f2c0068d67167a029c64d8d511ac2053c0cf4225801a150c67e81e3044a15a4ad092fd05ba16fcb3d869885bb08942b488c925ba0f542c6856700ce078c2a1800d079657441ac812b0426046c10882dd2a6208b619c8bcb167a08b405343398d2a00145c0862b17d10b7616e800515222b740028bf3000a259c04e42dd85ba2f245eb8ad90bbe2e4a16ecb3d045a327c6aa85df1afd08b6b4087b2844b078c2a195a524ad078e00682d283930494b3d411192e200144ee401b8e460eec364400d80360034066c85f153d003600699910a8603f41c286e92b4d00362a18067019a08b4115811107d2003407e947e8223006c66b8927000a24b2066c75b33221adc35988150392201c67e401b81fe006c0668111077600343654111803600145f98a2f0fe1033600d800501fe6654006854d05ba2e0200dd99501fe006c006d9910d6e1acc37286e90a86019c67e800d2b4d006e07f98a70d9203e42a6801b0f5e019c0548fdc8037150c51781cb1ad5003619788150036003411580cc8217042c4a183b510be297400f811103c628ac555923d07ce2acc9af897283c7042c42f8a5d003e28aca718aa88223042c52e801f272629c2085c0670faa042c530410982fa14d43ab835f27d22942013c37f0a5e0f5c01340cb9126078c065811107de133c084927d0699078e06582a30672002402181a30222032c151860503c6133c084927d0aea15cc26985130a0e396c1d8822506461d1c466878c844b11b41408e03044a37c219cc0cb0546181419a430b824a5192088c0cb0d160a8a065c4cf09aa032c08880cb099e042493e830b06460d32185c4cf021249f40f183390aca0c2c2b980cb0f9e33ca185c46d0616153219cc0cb09a6135400782e2844b13647044111808e0c840ba40cb9d26032c2ba857302224a1472d83b112860a7cd298d13050a0892088c4cf09aa0d1c0238111001e05d2088c5750ae60ce40f180cb02210d1e06585750ae60d1c1e684c90c1233a41d843d1972e0d8c5e54347819615d42b98347051e0a7c1d8434783c6185c267810924fa04440078943119a0d1c7368de91c3239bc21b815316990d1e1af834705d6385a1a3c4cf021249f47308de71cc610dc5a6411182220f441a38dff051a39aa1e8ce5f051a37f2088ce51051a37e2065c1e3044e15d42b9804305420f443b5850501960ec494280a311a60442282c3d1099e042493e98271d0d0f461508043044e15d42b984d50a2214541e883b10a0a4a1405185c70046233c46980688ed70a84c13833f1131032e0f18067079a032c30b959483c7078c15582a10fbe0c5402183350b8e14162ba857300b60ec20f1c76b108214144a1829f1a26301c0f1883b1286134c26a82e30449078e26984d505c6078a41dc5050ed60a7c11e800932f2171c14288b11cb514163b58841099e135441d8505114120ee2b985650c1220ea450c76b1082134c26a82e30991210644a82a28ed715d42b9800f065a0c5419784c911de0ec2264c575099e042493e857309920ce20cbd63122a1048e0518022821358540848123032e0c8400785750ae60ce614783b0824704240cb832106720cb428885071166118450a85070212065c1968339064222cc289878b001e2104091828d050a39fc7358e791cb61dac9428cb504c23942091c1090246003c73d88a1122e4a1472d48b38bfe119a450c109032e0cb473883212bae3992420c109032e003c0918321065a38046fe8dff122e396c94283471bf1048e28885071cb2118422d812328c9065e084800f0aea15cc420832311ea065c45988411196141c288845d08c2182437985b5025e37cc14688a11c69245e14182811c09065e459810910820cbc28a88cb248a141c288845d001e065c0978e2c91eb0a641d848cb9082182446788b391660a3c72d48b38212003c420832320e52286bcb82a30502396a264c89308da3a1c264828d1c11224e26780a6899311b4743828d1be21364701430b8616387c17e8e7286170bfc1858e18844b37c470482f91bf9078e70e8e9105f23992084c4cf09aa141444985110a0e0424230845d0de6233414f828f0546396c0f1812f05a5078e2168df31c6a38c47168e110136078c2644109912610b42888507007a650444c83cd08b60a3c121812d1cb6178c08482251be638c47168e110136078c501422591420872084c03d079a15cc449857511320a3c113857109aa020401180b1044a404408442258efa0892450c4b905a5224e28885071cb20a8444c84609083133c1a680a690771f3cc8e4225899e38c471b82251c21))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc1ac870112860ed40a181b5035242c4127802104620c4443588a9009a0774d0299c3072609aa026c06707da0b6c17c88012c92029a010c00f145e077c033866f13621cbc1da898d340a695c026859b07aa2e545d28b9b173214b43ab8581092e00820d3c47f034e077c2a58d13145e250c4d38143066626341c5812b09e5069e2a582d3241e09444d081df00ce152c0d381d331960c2c4a18067076a0b543bd41a7801e077c3be854b05a6483cbad89a7007664ec0d881a70616250c21d83cf069a258c29884de869b10ec1e7830b001e077c3be854b05a6483cbad89a7007664ec0d881a700ce0ed42d184df0ae50c2e49f82d285ab0e2c2b941df85aa077c3a489431306464216ac1df0e92268a0efc74905aa152c0078391343613a43c3863b34aa1d740ef801304a610241859a051286260417c97890b9204ac4b6430b83be250c0078067076a029418582190b3617241a689bb0c9917264a185d11335102600784e90c761d742a59a550026094c3c381df05aa0e44d0d87490b92250c03383b51336102496980350ae6174619c9471061a09a475c45c9801e13a431d854b0f0e6664044830b025e118a274c2d5001e638c1e982a70a9613a4446878f242617242e885d70eb2193c3c481b30352530c36281e71c7a59323c7c9430e920e444c08397132e003c0eb82b3202e4354186915a8577019c40085850e9e0aec27f44e98c920b541e982cb09d2003c1c89a1b0de61d244a183b5081225ac2cd8bcb0f3a26fa274c00f03ae0b541c89a1b07321d242a592130eb21e240d981b529ba23dc4b144099286019c10c896c87570ed4007859b111a019c20484e907551d9e033821923f51d2616a83d3053d0c9e018809b2bee65da16ac2d5061d0be61f987da85ab003c1e782f90d121a3c15782d485f3003c517897d079e0be42a581cb12860c9ca3289131222218437e839113021d9c20d4327879e0be42a5943f0e92250c0f28397072610ec37e9a0504a226440d9994285f3250c00782ab079e22540f48c0705f2221c1934767800a250c1da80a70f661e3c6b647498a96003c4a1992b0f0e4bb43ac87492d221e6a3a4d5ad038e0f3c095843a8df31f1c94446cfa2ea136480d464d9746007c66244779c4e38cc71284771be9154e77c82851d4109ae118826a829726fc1da800f0b36250c033814b1349098676e826704c106764a1819d132113a67208b9b180613962c18db2893f16245f48bef093e0b2c52e447d87e600144a183b526522e3a224c157014d10264a18067076a2f449948c0c875722340538bd11a922f621bcc37917a907d65e7800503e90e561ca86d50da644721cad1110d9e444a0fac3f30e922b420f0d6070aa60eaa05acad9003e2d0a057c125016902860f080a10afa02bc0f24065879e01920dbc94300ce0dbc1a3416784920d1a032c06703ea250c032919107220e5c3ea800f076a484c0db81670b36254c3b59163235a4ae41599136836f17442e482cb0c99059e10c855a80cb1f5400785fb258664743a295c90df24a1c3a184e500ca10220b0c16702c101964a1876709ae3b143ea8943001e019c216835d00ca0e541c58449036e1f5a204c00f2b924a721cad0f7081246ba0fac7d5001e28bc4a185a10f524bf43ef87f1232217ec961874530561be4ae5874309d213940fa89af2ae25a6c1ca980f084220c4b96847d08b91fc60078a2f0fe217ecc1586e9135d201610b84f28fe31f543d489ab0fbf003c09e83912f8e1f8a3eac9430faa0c123ebc2cb13ea25123eac5fb054e003c4d392870f8a230a185c1df2b61042e085800506151d260a980a686f3250c03380a70e922f621b8c37117aa0de456c47d194560fcc54f426f84de00023b5c35b06c22f523a4d2eb17a11a16033800507e62e2c0de868514b51c8e0338bd1138e2f5a384c0671b0a271c5354705a4520862365c1c702564d3a360c24913191a968168f11237a69348dc426d8d4a35a211fc26d06ca08fa34cc2f9064d042e0858a688d2b11dc836466f994200145ce440f8cde13c4428840e89930e0cd01889d06890b6e16d84c88a3314648c54375906e00141ba46718cc62012315c7d117950cee2a688e306c90a2603680f31492289c002807511c1033e02180ce844b089419d854c84f72154360828904f63bf230fc0751491149e1c6827f0a4d040e7e181031eb115ce2b983468c2f28146ca41558f5605542a645df84c643122bad1b5051a3e2a283c5470a0d15ce0028ba3321e2e9229ac535224a096c77d453584d2097477242db85b6450c12d8f1e85b709a416d45078f0a602c40a450584d2097477844db9de2097479444c989924412269c2632089132686582631db111b62b3924287df1c2484b43e78ce20f9c14682891ec50f9e42690f886bf24a405189250ee104de2a5813686bb0d6c1ae836119490d3610c8347922a32820b5c16b1ac90ce688d90d504c63b8a17cc933050a482c8ce82f9207d0c9e8ae901d05f2462a185c10b15590b5651788510c7509ae17382d512ba0a1438290c484c309841358ece85cf434488b82631dbd0b567b28f5b04c60b5216ec8d1111241ea161c30b0b7d08b605180d283c704a4a32400d801a078a112c2e7203d067e03387d682f351dc053400d8a8600340bc95d1263e04bcbde417980ce1f5c112800d0eb6) (q (ReplayFast.packedGroup 6 0x3f2a135c3cd005e0b4c37986cd04d60af48fe426b8cb20af489085f1316e1cfa0fac2a700b6461c90482bd1fd900be0fa83cd005e09f40959058846b0e140fec013070d00be0fa802f054e045c7f682bd24125d1415a915683eb00bc1e680b300b6461c153812b0e2500be1e680b300b619dc0f28117025a0b2c0fa802f21c63f4c8bf85f1127a1cfc40988df32de4624ba2912904ba46142fe8455253100be04d83cd00b602cc33b81e50f320f3402d80b30cee079409580ff017e00bc82c41f5879a045c09581f500b602cc33b81e501fe0c9c83e41f580b645dc7f282bd056a47d4ba2914a83bf36d400f8bd282af26144a1405b80b60a42050c02f1331016e02d846902ad016e0ab839d07360e4c00788bb00b623ac3048009113622c491985d7016e1d0c3a387c52af613f202dc8bb073a0e6c1c9800f07a61f1405d957b0142028c02d96a12d6a034a050c39307a602ec3e288bb073a0e6c1cb800f0abe1f04b5088b1211e250c71181df0141055e1c980bb02ae0a5c007888682af0e5c4a186fd2322003c4c183888177686c05b408b8026003c0ab40598076004c007808b012602ec02c92a50eb602da0efc9430297399c72682f51c4102de05b80d103be07d40028013029507d6517831e816f034405b801f145e077c18f8bd700ce004c11a40b7801e02da0efc0d10026003c03383b50b3607d40fe826b06b209cc14181df18090a0e00783b50b36019c2958283181a0f6c4154283876a3902139cae315c21bb4575426b8026003c0b881f5076a03442cd8459205508be007838483fb003c1da80d10b36004c4a18067016a029c9bb8bd083eb250c0098bcf001e0ed4068859b00ce07d45718ae115d611641da86ec83eb003c1da859b1286019c0a998d303bf191c5ff40d18026250c0078067042e03440b881f5200503460ef80670026085c4a181fd07a60a7c82c822f20060c344de80d083bf077c009800f045e5a44c658156845f019c0098943001e08bc94d8385100908be0338013042e250c00783850ab507f629e80131286003c39785912e325b04948870a83bf019c0098217128659f4009932f000a019c4e08b4283af13ac15141a78a1a56fa0bbc1772f7a1bc42f3417782ee10ea0cec00502c62fd20bbc19d0a9a003466b81771eae0d940d381d7000a058c6028aeb0c720b020ebc54d00ce18fa0d3ca5b0232058c6bf8bd727b22d220cec43b02ee3d5c0b84157870a1e1a0a0c0670b1e0ff2058c287067101de45386bd051a0a0c7bd4021994e0f245c9401993f61f2a009c0190042077c2a58943001e4a6cb8f98e3072e0e44009800b0312686cc0b80770f8626841e786cb0efe0d4c7bc858b05f25aecbc4823104d604ac43a407783be003c010971f0016605c1c89a1b0312004c1cb98e325360064380854b00ee0f4c3b480b106b21dfc0a081c301120b2c446847d02ae2df45ec818317ad055e853874f057618d48c2414187a60b2c1e982a7025622344a497cd0b865aec19c811b025e14d411782b305721b547e440b1ae3e062494d854b138604ac0e3407783be003c010801900ce01dc3bf8219138501de0ef800f00425c7c0c4800b31c64a6c00c854b00ce08644e181c30ef20294a6180b1111a38f42508077216902c6007802103ae1b341e982a500ce006410c83d303be003c010971f0016605c3b2847703be003c010801900ce08644e187792e3e0624c71854b2536070c05283d3054e0e5c30987668033077c010854b001e28bc05881412e3e638c1c887ad0032002c1e982a702ae1de43bf861b05a6653c24184890de9055e0a081df001e00841c8854b2e3e4a6ccca80b11286019c0e980a502ae63ac303819d05aa1e5c1d5419d92de26720abc18b0162077c2d1800f0042638cb8f800b00ce152c94d839103a61ddc9e2814107a628bc399880305a609dc4ce4141934202c601081df001e08344ca89c28043077c689894302ae19ac058894302ae077c0d3877f079e152c0078e2303fa008403383b5037608640a099950ae5055e05883cf034e055c0ce86cd036641641398f5885ab003c1da99950b3509ce0ef877f0a96003c3b28e3d217a07f434a414192860ce4773814105ea097481d419d80420b4a0abc2a50163008421d4077a83e16ea010c1df1a260082026c09b1b6209c2010c1a70a96003c517804d10ce01dc1f681df0e0200843b483d301621dfc4a18e23233207f419c82910a6a0acc0a040778a9628bc026886700ce01dc33785c1033a262203bc1df034e01340588a2f0a96219c3bf8ff7128601dc19c82f51dcd050677382f5202a09a475740b18a9628bc02688670042077c0d38779010601f40d7882102821ef41e9882304e60b2c08b80b1341215c42b6857708d60eccbf487e107d9013601081a7036a077cc6581430efe1de42a5804d1fee55c44c680778d820ce477a826922a501361e981a9036a06cc0ef98cb0efe152c02681df0e021da40da81b331961dfc2a5800f0b8607f447b404d854e03fc0ca800f076a695c26e82cb0d8e166c0bf912122b23ccc9048b1f00ed00860078a2f03be0c3c4d881a70e5e152c4a183cf34c601344338157132600820abc359128608c416a830b000a055c6c08f3b18950c2e1f6841b0492255a16ac3ed1c263854c1e834a809b003c0ef83cf34c628bc4d887c30efe) (ReplayFast.packedGroup 6 0x3c3d595e50ee100860078a2f00ce1ba43d286410c8a1ffc01082b1073e0342010c6450041034623395b302a9030e8a2828d1ed5019e03380bf801e11c2033c645145e211c010c335008e003c02d86410c8a0d547a38825119a383c44e8649019610ec3e588bb00ce0cfc976839f074a13242be802119ae164a010c825016e067400787cb0042308c057874e8043003c05d86a500420da459e40bb801e3e1c8d1828d235502de00787cb0b2502be00787cb0c2e027403a8a071695019e007805b117619143e58f4708761bcc065864106aa20944668e0f07061e0c18a806707da50342db821721420fbc3f3808b88360f2430b406799ae0774bff405b801e0ac446682270bfe13ac320883900b60c54032c00f0ffa0ea40ee83ec80b301648c3828d1f01016e0078f47119a03ecd2c80590ea6029a02cc28104c90136071922e8077125c336402f83660872009c26100250096877913104ba46a2009cedd00263ba476a401384d224c2007c01300b6003c4a18065004a0dc41c48058804b00940a18013007600bc106804d0381019601280130076003c517894300ce0ed4002859b029a112405d823701690096009802500b7665405b405980b200ec07f802f00b63c3c8b182a5053e3e2c03290f70136087c8d940258116016c4a1800f0ed602bc05f838922c60164153803b01fe00bc8da8f0f004a0a947c540bf802601641e7803b001e28bc1ff9a0534ae1d141c880bf059605fa05fc05900760a7c16586c702ad009604d8025125665da057c08b12861dac009803b00b6003c3d4940103260e243ef902a8117004c02d8943001e019c1da80050b361ea404587b906c202ec81580af07aa1f8c3af9213032502ee009800f007650041c440af9286004c033800f076a166c002808b0f720d84355408b85aa004e00780670116004c068875b042e1ea43f080af200655b4a7c86c120d902be033808b0026085c05d83912112250c175804d2129022e02c83cf011603744a180af16fa296c3878684815f016404583f3079e1c8a045c955000a01644e3808b079e296a045cc3100b200141e7870880b3016c4a1800f07a6016404580c301aa02bc05f87c3048a15840fa919106060e641c88e4d0df202ec15787cd026603765c583f317a902fe045805900b602fa06ac08b00b2016c05f80670116030c462805900b6003c12287128187022c02c83d30076003c5178943076a030c10681710b220c7c2ac859b06e20e2405740c3811601644a1800f076a16cc05b859b0ed6013405740bfb4a60792057c05b001e1c6c7c59163048a1c52045c3d301161f0c4a180af009a0c12057c00f1129022e045805900b6003c0f481e4811701641e987a300b6022c0f28d1300b61a644a1408b801e1f1c455899e80b3016401d805b015d01661e98943001e019cb2f87c300b203542d18761118a38f202cc03b024a0f4c007965f0f8625d201dc0590076016c0078067076a087410c80130116166c05f83d3018603741bc83f903ca1f0c9f081b30c563e2a06ec05900ce086410e8013001e0ed4045859b0ed6250a061c0c30116003c1da805900ce08642cd821d00262fc2061c08b288e030c1da80dc818702fc1e9805900ce086400783b50116166c10e80130076016c4a186a317a230341b997e50ea221f445a896517fe0fe40f287c327c206cc32a8f8a817f0f3c00783b500b2019c10c808b0b36087400989430ed602fc00783b500b2019c10c808b0b36087400980c3001e0ed402c80670432022c2cd821d0026040408c80dd17ad04061da8127138d030e5ea880d135a29aa05fc067137e2f42045c05900ce08643d4821d031600bc02d81932ae21f7c286804d038d016601d802f00b63d6483e8ecd00b204047e1808b0e26416415390bf32ee216442794c5145223dc95c90bc811710ec14f4059821616cc3e8403ba8ca0a92017c02f054a00bc0909465005f0f34017803b1f16250c0078f6906020ba47a08f83027a421c7ac404d801e08d201dc04d0242003c045803b072202ec1c7403b809a0164155803b12c1022e00781fc80b3019c01a404d805e08bc0dd8f58807706d4117402f801e00bc026803b1366697c71e8058807700ec1e6804d005e250c0078067043219ac1c880bb070d00ee026802f001e022c01d888e811701340458067005e00d44ca83cd12c1013601783cd1286013477589b309e5013606183cf018600bc03380bf0116087400986fb136605d400787430c0e06dc153805b128646d48b191af2056196402641b7928606dc1b783770e1105d60338218817f022c06180bf005e0f34007806704b209ac01d813d249205d423d84d7217a42b482c8267081509aeb8d894284b3022c007971f25361d2a045c3cd017e250c00782590116697c4db838e84b300bc1e68943060a26cc2ad41f580b61462061c02f087502fe017843b005e02fc37482d2817f00bc0fa8057017e00fc22a808e817f016c15383cd04d61bcc36681f52572250c00780bf230e438c8c4912922fe45dc2f7865732de49c446d825924ea458cc288885309610b426b899714ee0c6a05fd7ab054e019c06187110136196405f40c3a3ea0adc8a540bf8bde00c434388db11ba49d44089851017e030c252814684d700bc16941f580b607d4bab827304d6462415f912884e7016c7e98fef056e))) (q (ReplayFast.packedGroup 6 0x66545358bd50f7202e49c8410187d604ec08081590f72536c10f4159801a5aa4535413b96925aa405a4101a58a077cb548d8c81e7061c09d815901e6217c24081870276056407983fd033214cc35081010c6264fc4738167916a1cea080c1870276056407999a903320d9c3d481dd07d61fa4006831b07fa059cc53884706f2111c080823b234a0ecc1c686e90c6e3b720b3c7f316b103ceab885130a3e0faca8e85a10a1a0184cd4800d076603cc1c6827f012653220acc3eb02b255c4919851f0a265a5c2d0850d00c22a7c06b83fd0d42059c6b89a31113e0ecc40f827482cf1aec242879502ce453a114c073076505660cc835505ae0f5c104887927de0c741d9413b8b4a04ec2c183fd07d648cc350815903be13fc1a3415989a2066209dc13b07fa66542048a9f31fa007c45e88b517aa1694ad583468277160c00f83fd332a500420c813b15ba22e445e88b5272e102444b841f003e16545ea81590d4211cc2aa88d682b3225c2ca8159045110661f584b7003e2f34204c19907fa627445e83b3116a56aa0ccc00503310ffe346986a84ef09dc40a43fd952235421fcc739318d0fceb51882085bf0f7c16f43ef830a54aa1f4c81b00350ece4488b96861f0604d4a421f926a2f5a0e5c07301b33c1475c82f102ad00ee10e81e4803728bc01d81cb0eb600342a688390f0a1e3438c999101b26654187823f0596086407c801b043e4a6c6798fb7060e3ef2187c6e5061e0b2c1b7c21903c90c3e13c80fa843f03e400d8fbf05e20bbc7db98cb1f7907f60fe82ef060e097486c929b1ffd07f682282ef060e417494d8ff4807728bc1f7803b076600342a68db9077600ec1d9854b0a7a00342a68725043e1e040fe8717014d00ee38c99950f5214f405392dd07aa0ecc2a3854b0a7a148c006854d145e00ec4d8830f07d205c410b83b706dd00ee1f983bb1b3616045ae803b1b4d0fce1ad93488767151c2a5853d0a461d6c006854d332a1ea44bd83f3076618f41fc8d551aba584c59d43f987f21ea41fe8d6f128e312a1fec3c72c262b621fccb491b0e35fc6bb858100750fce51783ef936200621f4c6931362028a1f3d4cd0d6e1acc40a43db87be1a9c1fb9031110215444c3418983120b8a1e9cbcb070f007c307435d8a9a0e1c1ae90f680cf049403343cf997a128c548402b80a600aa1e6c73700410e9e2ba821e874b01642c983a511760e9a1e0c7870dde0082007c00f10b500660078018876b003c37f43b3801e5bca19dc00f06750ec600797a8875f003c3fb4225801e08921d6c00f0a4d01de00780768757003c2a7427b801e09ea04ec00f01390ea600783e6873b003c381439b801e19721ccc00f0bc10e5e00786e08727003c4564391801e0fa21c4c00f0fb10de600788be86ef003c43b4375801e19ea1b9c00f0f750b8600782e0826b003c09a401d801e00721b8c00f11450b6600782d886df003c5374149801e05221b6c00f1f250d960079a0c85db003c176435f801e1b0a1aac00f28110d4e007857a869b003c471434b801e20f219bc00f2f310cce00791dc864f003c8cb431f801e566218dc00f2d950c3e0079846861b003c414430b801e15ba181c00f2d790c06007961a85f3003c9cf42f5801e5032175c00f201d0ba600787fc85ab003c87e42bb801e44fa15cc00f22710ad600791c48567003c8e342b1801e3c4a157c00f23850aae00787ce854f003c8e642a5801e474a14fc00f23bd0a5e00782b08523003c8c9428b801e3a0a141c00f1d0109f600783ae84e7003c1d6426b801e4752132c00f1e350986007902e84b3003c1d84245801e0ea211bc00f1f3108d600791ce845f003c8eb421f801e469a0fec00f23c107d60078fdc83d3003c8df41e5801e428202cc00f00b269620e6d17f05023ea2013c755004d06de10b87128367001400f8d70834b06240114033801e00ca0cec1250327003c7bb417d801e3c92075c00501d500ae131802a82f3003c3bf87ca82eb46141408fac82e706943dc836b068d055e0078f1c82ab003c0aa410f801e043a0aac8d92205043e0878057303e0ac20a8c00f2281053600791028267003c13f83c0824f66f40494123885a1062085c00f23b5036e0078d7d0e8a47647cb828b220102e62da80db0172001446a862b043252ba06dc00f017215142c7955d30221bc42da40b9801e1ea406d80b903de0854085858f0e7a240c2ec98110c021b8a085c00f017207bc10a80db001a0014315946502163d34c53958907920542085c37528ca1a6c7a940b98172003c45f82148173003c08581cd1456296c05c83c928ca3d32085c00f01b6003400287a90e7a22fc380821515e631449d1836d030205e206dc00f000a08740e68c47000a2cf40a380db0b32292410e8a590b6628ac1ee817d000a54ac5304101801e15341c4862e81f7003c308869d08e10376007909a81ab048472c8f4708bd03461e489348193519405f40a3801e1f2a033c00f0a05008601087868083003c3084021801e0084404877100821eac51786490c82191497680670a7a4b3c28d88510ffe519437488d30242094419b80690245019e007802110121dc402087ab145e190432286e90192019c05180232bca003c2a5835f024a4952064c00f0f561dc40aa92a902e5019e00780c90a121dc45178067026e11b43ff890880cf) (q (ReplayFast.packedGroup 6 0x30406683b300e6038404e80e7877a2fca070c0430b1a03842c7856b0ad233cc12c40e1848e030602183b301fa159cc8b809101a60ff4060858d2b36163c0a098a709660b2c07085b10236123c24686e90a36003c03b805511360aa400486090cca09b405380e70232296c5eb87ed1691039e04e83c900ea2b62070c2cb0122034c1fe80c100861634acd81410966049c09886e9142201da048c0430ace12cc070848d08520242070c057012300f4069809101fa023a069c0430b1a566c2b384b30842150479b86e908b5033ec5880d304d9030606082990086645c2b58569314e0452060d4650541010e0678043044e050425980a307e2182442940438182050425980430de902ae10798908087039c02184b32a42052407880ab0b7a61b4cde901101ea0cdc0a540ab808602ac35c86b501ce033c2ce80e100dd00d6259952104da0ecc2de986d337a00d407a963307f9052625981f881cf033c16540e1844e08ec11c88211061034e07087b2819f010c06780e701a6033c02180c1028212cc08b811b1e8e5fb42dc83fd0a1601dcaa4879e819f12cc0a080c10086033c0a486f480ef003c03b8643086610e42a98f228293284402c4043818212cca9093df07fa010c16580cd04da0ecc31b807303f2646c049838d04fe3c2a021c43b008612ccc53814927be49fc1fe80cb018254840a0859d322e05ac004803d001e09b41d986370c86226c45d848e82d7089c19a823d0b8e23f4195857907e5010e2598149019616740218919054105262bb816a818312cca9093df029217fc32880c10c3212420b5d51f091905260a493df0bfe12cca90814129ca16f42db86510a8a5c5c07a81f11dde052e0a098a705120274a9e849b1ad50526259814881a7010c0694149823616f20a0c4b30dca272cb9481270236404418185b703f2142c0fd848b0aee09f2093c5bf0b7a142ca14411587da09f2062c4b329ca1bd4062860d290a045414b812116c10456259810f024e017a087c2cb01fa1a0c44d40c589665394a93803f0f6e48e408a96db00ae0a5c3739215067a01ba052cf0304d2134a043d0591d9a23dc13497552179020618f91fe807714743df403587fa01cc30f402f805e1a442a682cb2722087413a803a805f0b2c3498691145e152c051872d0e4207c4017810f02921de40bc803525220314c6e88171016091c3758674806b4eec2a6869301460d4c1858297028200d412b983d0372052a01ac4f108466054313402f8d261a44517802f0766028c3968721003615343be8297014a19249dd83ab0102021cc0f9759039600d40d7846532e20dbc3f381fd209d029634980a30d221df49c880a482931a4c051872d0d220d4c087877902f205ac121800b255e05241b2416b8d26043c0bc80a30ef20a5c0a4d3910d26230c2b280a30e5a1c84278854b0d22006c51783530616050417a83ed031614842078427098505069098148821f152c34980a30e5e1cb43488a2f241e0ecc0a081d3319642c4129838a805f0b2c9c88691153e0ecc2a5869301461cb4390854d06a60c2c0db8297021e0ff403980a5005e074c3bc81790292052cc1e816a82930e7c0c482e331c605240e18521084e653c382416b875e5e9c76982f11d5900be0db8693052e043c05283b30d222a7c1fe80730a96028c39787210a9a42c40b581a902f200bcc19824f075e5e9c75d41a9a41e3c9c12986f30025029634980a30e5e1a4405292930a961a4c051872d0e421a442a681a9241e13c20d4c0a3006a4abc335410f8d220ecc34980a30e5a1c842a68a2f06a619241d581a92eb2043c0e583d3006a0dbc36481fd1f79072e19884f0835328bc1d583b30e5e15340e5929b21622ea412783af00265e9c0d4802f04061b247de41cb8a96074c1e98219038604fc33541b78a961a4434980a30e5a632c121877d03a605e40db92912d4e0f4c10c85ca836f152c34980a331961a443be81d30e5a090c00592af07662a7c2a681cb07f903ee9dd82cb01f6153416882c5044e08ac2ea890f036d03ee25e86490a8e28bc4be80fb0d121a3c43184233302118a07dc2e5059612f432486f5069a03ea162c6490a8e1cc41d883f5287e2542155cbd9003e3622044c08907f909d61c2909505f60bfc17e90592186632c801424788760a3a10fc45f07f907c62b385770555077e5fa824715b906660e7858509ee07c427d85012c5216a20c3c53b010a553a0acd5bb07f904ee3d182aa82032f2c05c85ed017204ec61280fd020104eec5380b907fa04ec6238d61019a00341e28d6882772f2c05c80a7188e03f40068d69145e2cf4684854d0fa61d046b54101b14e35840068d6907fa0f1406640f3945e0d2a05cc10101e602e41bc93910c1d02e607996a9020202e40cc83fd1b6a1d541b393b913a22412079c1010172066400280f307fa302c4168a67000a66a4574835505ae0c3c41393ef030d040608080b903320ff400280f302b204ec53341598b4a05620c3c37f0e3d04062d2810102b350045964101817206642d283fd0a660014080815914c618c4251971102cf059c45e410187d60c6c080893682b30ff405c8199027738e4c7940b981722a7c41683d2817303cc1fe80b933520f4a080c35507d6287c46a94f7058a248205cc0ff020224dc07f80b9314e1564223858f01ae2d2441f8a5e8173) (ReplayFast.packedGroup 6 0x32c1658f470d020ff405b811500b601da08ac5a311760e8410040b7904a335c05b410f80ca0b2c01e80cb0b46043c66b8403079a5bc41d28593117607741d08392821f00f408b80470382019416580f584fe0e9a032c2cb007a045c08f8f47044e1bbcb94860508be0ff4087806501ea100cb0088f10646077417440f581ea0eca087c3b3274e03d2032c31500ca00f207ac26d0c6e0e6a032ca0b022e047c1658f470dde117c05c86052e521b94113973d071a10f4032403d807a1bc450a8130807b089c1658115065e053409688cf007a171c08780db01d603d4544414d82621bcca869a01136a0e3208ac047059604542e388cf02620704379950d0a1e147c3c6827f0739045616581150c12246cb784115808e089c165833f029a0cd42ff810f02290536165800911625bc208ac81d01b603ac287851f0f160e7c13f871a821f0534165404785963d1c603868b06420cb402387a1066a22cc2e38115021e053600888b100b1043e0c78047180e0cb43458f47044e036c075850f0a3e05bc20e8907021d045608f81170f3e117c03b83fc821f05cc1d340f58a3a143c7a3889d08b502b609881170242168c37886ef0596543428785150a3a062c0c986691176068c00480ad0da21a0c1d1857d08b61dd4b7d84ec80f76aac1fe4029805201ec07a8e5903c6003a07ac43b00f600cc07a806680f713ac03d80bf01eb00a4087407b805201ec07a810f8de21bbc00740f583ae01ee019802901ea003c375810b022a055c03d810f056608bc14f82dd085d03d602c81150bfe10ec1548151053e0afc07a81f4822b4a1421d8115029a04bc16c414d805222940074115805213ac45286f1001d00a60148f47022a01141168040822b3d1c01480be807705fc0028486805300cc0a686f10dde57f401481152b36064a014c6f10dde00a4117828b046a055c21c83fd034e14ec01d8462829b053401986f10dde25020a6c9d5084a108c220843f0066094c014414b88c20ff20a4c5890c1d05066b8800517f102d605a8af282770cbc12541278ba60a6a014c07b00520ff41178157087208d203dc22f02ae098c0a84029885a003c366807b01fe0b2c7a3822f029a055c014815080f710ec066822f02ae054411a8107046e0a8403d814d0bba042a08ac7c92f09043e216927f071100a62f58029065103d608d81e481df42341a4906281d7062c06d40e184c20abc26c826a801f117c00783fc81b7063c0ed40b381a602cc7a382af05020a348b991f1142a5ca409840d381a610ec7a38fad02520484092845f07fa036c070843521510386069843b1f5a04a409290ae81b7034c21d8fad0242049476340d385423eb2067c2bd1e71032621083fc818b003413640abb10a09b2054d99f04d9027e2a083fc8127067c33b83cb0e0261a41fb874d10fa21fca5f88b511d21a843b786db0c621254048d4ed07f902366248005170501e632494cd0eb6151c7fb83e70e6a141c2e787a680df22341bc82ca80db067c1e5860127aa19c4a7b405f81de2b72021c0430256017a031cbfd000a35e202fc4bf2a0259eccbe805f0dea0b2c34197d31161017e25f997d2cf60a5434181a2808704ac021405584da03ac1c08b3c808759ec087403580aa033416584b300aa03340a08043006a017c45d890b0256018a02fc121052d015602a83fd00be1ba4d1c405f8282010c01a986f00aa0ff42a084210966116ca4286070189015607f842d00da015402f406d806a010c0a08b61052d017e21680ff00be0654049803480bf10b407f8035008605042598b3d16c20a5ccde805e806b00d42858090806b027c1fe806d0d721ad4c37803500aa08ac0218141314e12cc048851d0912023437485b72aba15ac03780a90596017c03c83b304160f546b58d6d0156205404e40ab84da14cc31b82cd014d02a61fe837306da11e40048439086610541588edb050e3a82037c4b300da557401a808d30de0154021814100de0b2c0bb823f01b5024603684b3006a243435c9391013e1ad4c37805504560504165806f00f235ac04e88150121027e03684210a826052036c03500da0324c3784b32a42015404f805f0156029c1368141314e54f43a88d6b14821c3452580a88193050409d406d806a027c02f986f00aa629c25985670ad6163c2458f370a3a0ff403698b104da08141ea8d6b0a66029ca9e82cd018318dc1d9406d8ace3cdc25997170b1e15fc01a809f00be01bc066986f00aa08ac0a0820f0dea18a46b580c100da10ec13b809c8183029c136870d014e09b43aa80a996462cf40a78bca813f12cc04f8567091e046cc8b80ce813f12cc01a809f11760b2a04fc48b091e142c08d85b8806b12cca72804302820a5c25980352b5e0114210822080f3033411483fc806b010c0a08297096601e407381f10b1e5574863850b0a8a049424582150dd200d203cc0792fd60ff40218141052e12cc3d7809f072e09ec16184390a863bbc1cc409f80f25fac1fe804302820a5c25982cb019a0ecc03980912a42159cb8b80a90dd217ec3bf891f08da07fc04f822481531ebc00786f50d6a28bc40a854d077602a2048c3b30f5e0ff41368eef2c6501e6bf583fd0282028c073809d00f20b2c11480cc80f3010c0a08297096603241cb8113024a10e421a81ad0dd201e2021c1410086163c06983fd0122)))) (q (q (ReplayFast.packedGroup 6 0x2de00b80b700eb01d406640b7a74a22f49cb8f49076502ce010888c815b09b418983b28157005c03ac01511190136136954100bd005e026801700ea09b405385290f6663341d94077945e01b2026c075009a001400687b300ee02ac066407780ee01341098075001a0fb405186cd000a02b4c4884b5090e1b1c85240ad80ea013400680a307da150c1d9824900ee084c2ce8565033502ae1dc8d6c80ef01340068075000a01dc57982c10fde022e48e939d184e0eca03bc075009a00340518005011659cc424892300ed022e00680052c422d2a00bc017009a01d4206401781160ff402685390b1a135c03a86cd000a005c13687550c6214cc056911911fe1dcc38081431a2e1db41b088b5016602ac977815d150902ce13683fd0a661d5431887010eda23ec98d886911f24fbc1b086cd01ce572c1e38145055e0c443d999b30815005e2d28005001a682c518801701ce0f1c68b40ad809a16340569963019902b6045927f080a0ff403a804d000a288c05680e7106a345c39c83f92766105c7fc8326815b18c405994c1108602b2059c58d000a1ab43878d168117022c03a804d001a02c613680af8eaa0ecc1b599730f6502b6a5487b2811701342c68075000a022a055c843123a52a43f782c081470f941f182c081171b34cb2986d01f21b2424386c71fdd01d603a86cd05a501d60269969009a645c1fe80b9000a121c02d800500ea239499d80778fde35b203ac4992b0a0eca037c6cd006501361c3800500ea16843d983e3028e16149a6914d00de4e84ca480cd07fa52a493388b9116e16b4c80805f1ac2029c517826d092a01342918421099e061c3ad852130fa069203ac7b3000a58846b6406f893a1aa40718198807700ec4464067808e0a8c44580a2809b0134c02814880cb0084136405b8bca358202cc4a50c1d01361e7860e808f10ec00a84ea8087084c066403db07e09b2017d39730ca0b3a010c025005e0084398854d0e5e005415082f32dca5c7c19340298d26009600a843a804300543fa401b89b60b9a00cc3832455005616583b3004a005400c854d069a006c118835c803300540148005004a008401e804300321c1c4b44019804200a40028025002a03cc021804707660df41fa8019143e1c0439483d5137252fc3a69868808f14bc2948bfe802b00a41658025004200f41f687e703d20edc2a68047000a0ecc00a81d9181a06141b19877118209b443982c5106620bc1fe84e115c500561f680ab0fce100c1c18014808f00f43d94029807a00a46234043985209b2014c3e3030a0b2c0238bcb078615340e783b303e6210c9cb939d0052539c1364029804a0ecc07d840307fa0e0c0e8805e804b0ecc01e82cb004a00a402387a9008601340c283e300b207dc1f18843108a4e74a1994e7326209b4350999080b3035c0718bcd0d766294463404d8792073c67d831307c62114136943333221c64350894f14bd010e52d83c916f900a61658047007a0fb4012802107660b2c11f808b063600a41e48d9518a6361c0e7938129c606141248757108609b4438939d06b20da41ab83c116920b5c39a813708fe09140778669024a030a014c3ed07662f645eb8b7d0492451c0c182412eb25d7c1a7402580420ecc01e82cb000a00941f687e703d20efc08c8a5b181605ec67a4025804200f41658047000a08fc1df8a5b18160444358988504da664438c83e900f21bacbb28a5f042e0ff424b906680430ecc01e82cb01fe03f401a804d00420014012800d04da04cc1df8a5b14be2ba41ee80e329ce59b4c49402587660fb43f3805b049200a4bac82b88043013425f859d076600f416580252a0254840bb8543001a04ac09285650ad215ac1f68029307a022c19582730086049c18a83230041010e1d486ef05b5009602684bf01fa16741d9803d05960e3413f80432b1207242a093df025615942b4856b005260f4012805904be3d1c22f845d0dd2146cc8940598dde069cc3a4025847e0ecc1f6832b011602ec37788ef0049010e07e827f071a09b4026803d184a0ecc16583fd020218dc02c8121022e010cbac83ad113a2eb202cc3ed04da0ecc1fe863704fe0e34014805900ea3c2c78486ef1dde02ba026c035097e03f401e83b3059603fc9fc955d27765ef4095852307fa00a4517804d000a04141db854d0fa62fd2026cbcb0f66015459e8d61039e01d4026405b800a04141df8c1680b32b641e48b48808f00a409581e4807b01641658f47008e00f40958029076608441068125025e1b34037805b04f20e3405198dd07fa03440ef405b870e00a407a802100b6698c39889a480b70edc1df854d07622fca02cc047007a049405f82ca808f00f41d9812502560b2c377804711de203c01480b10b2d011e37782cb007a04ac0148125025e011c7a3845f07fa05d40e6843906ed011e165819d007b0b2c01e80470dca1bbc02c805b0446044c01483b30aae0194134839a80cb3ef482a82bd208d016e02c803d0e260b2a02cc0470de200f416588ed053a02b2023c2cb007a13d403382ca807b0b2c7a3803d02520ab472c829901aa15741fe403d859600f444c833b005100f61658227076600f408f811700520194087804704da01643cf838d02be0ff4be986370166034c14691f7086a3ca202cc0590595011e087832f00ca00f408b811f008e) (q (ReplayFast.packedGroup 6 0x154147898b00960174b92802480bb05a40b281c08097566c02a898b04da019c07383b302760a3c305804b088a02b402e80df02520054446863302cd037e0b4818b02ca071a02ed59b00aa0a8c305804b088a02b47079615044e433cb9281bb0356022402e815d13fa05a406f898b0546187437a40df8e56037a0aec75f13fa26e437a413b80aa0eccacd816934de09b42c6813b06d605720b3c1671aca311c297977882cf059c0de94e71a0633d20b3c52f02ce627202ac13900aa019c0ad80e682cb0c541c8813a82b70ecc02f860f0cb661aa02ac0552b36163409d815a82bf04e41bd805e82bb566c2c6860b009611142158065111a18cc8d94055ab36182c02584452c2a0e3405683b300aa383c1a083b281b7004406d414f8766039c1368633305d005e00b9776829b005cbb540a1802e0282082c0170209051e00b83d0828b005c49d40bd802e02f20a1c0172645000600b8000826f04a485a4107836a04aa081c035111903ce36689fc8033063403e801881770e0ccf1802302ca020c0e040b79e5e1b5479540798dd600a202cd0552172097483540398a1e147407140298766009401480ab1c7a38ecc5c4029804a540485a805902862232012c079111a00a40128e3d1c7642d437786e9076642fc86080f320b2040c01c90ad016e02ecc1e88f6807317c401c410380f2223402cd0b5076600540398ecd025665f402c40f3911a1bbc85f801505420a3c7ac810320fa041c5048ecd215a00fc02b808f016d00a603c888d04da42d402383b301e6039c01495030dea183c00b849f17961aec1be80fb85be03ea079c3b304da005c5e5837d2fea3fc4a9e85b30f6501e61368079217a18cc1d9407980f2540c02386cd216a04dc0a48145257e03cc15180c90766124443688f6828b01e43668301252d04de03c83010d9a051a03cc6cd04da039c0a2813700f2051e94b81e680f3039c1368145026e1b34b8e86970cce01e2079c6cd01e5051685a90bd0daa18cc3698631217e4304366971d008e6094301905912b242b203cc26d01ce01e485a814909160514064413783ca17e42fd8136828b09b403c90b50287128c3074079a16a1a7c2de85bf0ace142c04f8631093242f402d80a709161c3430a90c30bf601e20a0c269076504e600b8bca826f42fc3da90c2812304f40da831702d90196032809081ff027c07f405d80ba148404780b881cb10dc0a540db81ca036a099c0c901c503fe00f85b8807b003401e408f81fe023a098c0ff10dd04be07f84ca825b03fc26340f781fe03da095c0ff2b8904a607f8218819b03fc10e40c381860332042c085019901fe03f80cc811302240664127896a0332092c12f0199047e08f80cc824304a4066411b8236033208cc12b0199045e25f80cc822b04b4066411382420332088c211019903a607480cc81db03b406640e581ca0332063c0c7019901f603e80cc821f0834066408381060332086c1170199005600a80cc814b0f641f7406b80d60292082c28504dd040618d82e081fb25f412640fba88e35b2047c42d011d03e6216841281eb10b420a40f3885a194a077c46307f9038e22d83fc81ab11341fe40d1889e0ff2061c4b107f902ee22883fc810b02141fe40b988860ff205bc45507f902c622583fc815f114c1fe407f80fe0ff2056c53b07f902ae2a383fc811b0b1c6b64005938a00144ad408b939200144af4079806a192a038c4990861018e19c85cd04d201c2026d31f2f7a12d410a401f87fa12ec0664017800a013400b801f00c6040400684b904da66f40574063809a007c031801701fa03340028d6d00f207141d9406589720ff200fc065028e007c3d9406580ca02ac066406580c6038c0f7846f01fe0864c564017802e2232031c017111a02b41fe808b016202dc0a081b300c60234bc58d970a5e019407340b7809a02e40f781cf07da07bc1d9831304920f8c05b826c817301341d9859f0a9200141248387189a0fb416080a3016e09b41b580b90b4e534a05cc21920c638bcc1e40b7884212bc32485af33e60864bac90628163022c02680ad07fa0014058894d0466159c1d980b707a609b40028c4d12fe14bc45b830d017622f4073854d116a62eca52998f014d02de1d9894d064a09b2058c08b009a00140a081b3139a02341f494a92e0a09b2056c017016202b405b888d006a018a05bc0ad085a005c0028101111902b6058804d002e001405c80ad0a6614b413689d307d236d2056c0b1017210b405b804d002e00140618c4d13a636d40e783e90159030e2c280b1017210b405b804d002e00142d588b9117a499c45a94a9189e25fc1f4826d2b560eca05dc26d000a04e4bbd80a701e6039a05cc42d016e00146c482c10a5a4f2a05bc00501720aaa058c0b1070e1eccba581468163005c446808b800a02da03cc7910f26039c02383f0809b005c44680790162022c05c800d277623cc073804d014d022e0868079070e00140458017111a02de01a8d608117022c02f40b5808e4e42045c3e50d5e1d5c04587dc81630e1c03cc017016201e40068543111a51fc2c780e70f6600149c98d6c80f302c400b80050166039c03c8b59016a2d0c49c83e3272652a4ca48b4b24ce029c45c8819142e0ff203cc0e7002e001405b8db513a631349c9905b295236242a68843272e328403c81d107f9) (ReplayFast.packedGroup 6 0x153204eca2f005e1ecc09b81e10242036406e808d06b202ac255406d8c1e00f601e809d001a28bc07387b304da01b42c7888306ce0f5402f853701250276046803d01ce1ecc441813500bd00f61ec803d01ce0234c3b887b04da573c2a6401d813a0072022c04500390046008801c827f053c00e40df81be007206ec0dd0039036606c801c816f02dc00e403b80760072079c0f30039024e049801c8277052400e413592ee007208ec11d003904c61ed801c825f0e5400e412d8ec60072095c4f900390346068801c8253295c00e406f80de0072038c07100390336066801c82475cd400e40c7818e0072090c9d90039047e9ee801c822f0ccc00e40bb81760072083c1d50039040ea78801c816302c400e40fb9b06007204bc0970039023e047801c81eb1b5c00e4087810e0072039c073003903c6b9d801c81ab4ee400e40b58c5a0072059c633003902a633f801c813f19e400e4079a54e007203ac6d5003901ae369801c80d31b6400e40658c6a0072030c4a30039017636e801c80af667c00e402f803a12a425384950272183c04f805d00be0184006955d04da039c1bf853700ae15343aa818104120f5c33087e510fa1c0416b802e80c3007402e805f02720234054801d0952183c24a808d00ba017c09c97bd322a039a02ec01d0952183c083820f0f6601741dc808c80bb0074254860f007a04e202bc01d07761c3c39340358a2237b474480e51d19007609c80570c1e007404680b501ce01849d1858d29ca019402e8069008e00d2034c3df223201a4c77854c80d31c0439b826d0b0e1d44ab2405d8b1a040c03a805d077e0eec00387730a9901861ef810300ea007406a8061028a5d0c1f68fe080c315142ce820f0316646c71d806101e241b202bc3b300ae09b405984e501cd015e1b380fb003b01e403a83790766111c0be83eb0f52120400e8a1100d201ac02b80f480f31ecc08b813900ea04a43d4983f04da01e4ad04117801a09b409c87b3307e01d2083c495005103e638783bb0ede62f46b240f784aa5d6c0a540f5aeca018a078c2490765037e36687b081bb1b3409740d98d9a04b201dc6cd00750196032888c80f301e444640d582c6223205ac0b5111903463669844819b1b3494b40c78d9a0d7a05dc6cd0d2d02c636692c0812f1b34c18408f8d9a614a043c6cd303901ce366982080d71ba444640698d762232033d82f045d006600c80ba809305540a8404584da18cc117403f8fd6644a019d75f2242456412d8f32804344548a7825d23f1005609f83190a421de41c740118d523582003c3b3000e035406880250022018a009c5351da2177c86f4011804a001c05880d101aa170cc1e8e8d06a237b2005cf0300d63af2003c00b024a004c07a800700260044012966901f2171404b40138022019c00580cd0252062c2d18025099e14fc0098007025e1bcc1d980970c4a018a009c01100ce002c0668129031604c4222808f08521714078825100d100460058067019a009401f81b10376045c18283450a99002e012800b007e001c04383b28017002c13694e9280a0eca005c011004a002c00a8045076a004a00ad21f052e5cfc0904013911a01240058025000e011401f82970c0603e499783b3306218d412987b11e05002e02480250026181c22280f900161cdcb8f80dc8027004c0128049002a0ecc01080e700e625b414a86f30a9a04d4642812a8027031c01f8007111a00941d98635002659a407c85c504a63c0a009c067025e009402480c7008a047c14a84c1002600fc446932f0822039c06f80d9014600cc8f4903522123e747f0867d01ed036629e84cf0b3e48cc35f87b101b1037e1cf80dc8027031c0338107002603b4260401383ba00fc0038049004a081ccea839f0766093c06e966901f2004c303834307090376193854d0e6e0d0a063c88d004a383c1d9863513fa045407a84cf0a7a60f4a748f02812f037c1d94011809200940048097243e00444468123018e0ecc31a94e91ea2414485b8fff01ba0c1c0a141238022041e033812e813b59d4136401180120042024c049013900460088015011f11142e294e9004a0ecc04780df84a6018a024c04909ce03d204ec049243e048c012957301ce53a406f83b300e60274083871d011d037e02480f509c653a40338025002a133c260859f01b3223408a83b30c6a60f4781406780ce223401a8495080a036433b8603088a03e4024932f256e09b438080de822f181c22240f7860e053206cc5e70069019e9c8803580ce223408b803501ce009437886f3076601cc07b8045076a19cc06c40f7888a03d4303858d0a724e8c04e937d036204aa06cc22b01ce16740038009007e012404e860701f2133c2c680d909de58cc13640d98a9a686406c405780ae03da033c067007e012407981270275037e318970d0dbd019e03380e7088a03d4303858d0a724df409c83bb0a9a05a406f988700bd037e01284450c06037c03380e702720eec30385e329d2049408f83b30c6a055c3da90ba82af3eac88b814d1fcd037e079812080cf019c09380df088a00fc024813b876618d402d89790d521ecc0df95db00bd037e36685fd00b60ecc37b86350d520a92056c26d001a0232033c3b30c6a01cc0ab90cf08e9017610781452e8607d202ac3bb02710096012929080970eec0f24025ab36))) (q (ReplayFast.packedGroup 6 0x24bc4a4400f8016039c008800f04d900060008138802702ac03280668003000400880e70766004c136870d0035004e1d980110016039c07980673332019403d80ab022a038a000c01100160054008800b0002183407380470766004c1dd854d062e029c09f853d26f215a41c895b309e21d740f540138002039c0088359014e133c88c80450c1e14f49bc856300265ac402f4013836a60f41d7400181ce011c0058011002e08ec2a683bb0002004c05380332232183c1ff805f036a01ba000c0e70016011c00b823b0a9a0eec00884d700021c5c7ca81712162045c15a826504d60654a7c802b0575005e00b98430003002c073801101e60ecc010826d008e0a84147800102160eec2a6831524161b3c164809b003a136481f401d821640dc8cd8197005900060658047051e03cc15083b3013e022c002801d00ca02d4055802906e20dd4000809b102202f445782b480530ecc07987b51c1e60f41248f71020a449a00ec047051e038406987b500390086023870d0166480414780d3003b04148c1401780160044c2180158066004e13680e7001f0ecc05980668017011c1518029003a021c04b8047001e002c00a80070c0601e4334801705aa01cc0108012802f005430180790cd2011c0078007001600a400e809700e603cc00b83090025005e86f82bd1f8a046c828401381e60ecc35085f500263df4067810d252a3a8c12d8f6c8027053400b809b025a043494a801280430bac17b98330521005600a801d010e039c0088034802b01cc0238295003a00a4005802101e6003c04b8014804317d42f9910a802b00548858f9f005e45ca00ac0211eca437c04d80312bee0052010c0371096215c8c280158cbe0adc15e827101363ce494a8f6c8017002c13680b30765002e707800f00d600a402383b300ca02ac00580072bfa60f4010400b87660194055809701ee03cc032806b002a0454092800a806b1c3c136871705f260cc019c825014d003e007860301e200a404b8251076603cc58f811900b1003e0798139008e0ecc03982950052007404b867701ce0044019800f0072087c03f8085006a04041eb80c723d500e603080650c1e01a488c88e5014e4cec3869337015900d610f808900fe02140868119071a00e410f972f01c665c4064800d027500ce1d98029012e045409282510015003e1d98029003a025c07380330a9a1c3c1dd800f04da0a9c03280ab02665222019c073008e0a5400e82e5006603c48f7911322fa3e9c2f9802e80670b9402383b300e60a5401485e30066019400ac015043d00ce8bc8fa3221e00be04d8016801f0154175800f05aa024417b8290805301cc05d86670cc619a42ed85f9003a025c02380b101be1e9c15180f3005200bc01d91891f660a7c89091f5013617dc1848016805f030c0ac40298766001c8678159007600ca00ec3b30022007405d80b10cd2198c74c8e97241a462c22b9444803b011c008803f240a456c151825d2245006e13680b3240900463808359002218a400d826d0ede23e499d801d04da039caa1808c803b006c00880d10bf6033404789ae8023007400d835901ce0ecc13680b3005e00d42a6801101f201ba008c029003600741d983590e0203cc01780350e8a1534073826d01661dbc48088e90086163434f84ad092a049c1d7805d0776004201ac32f00c500be380835901ce006c13683b301661dbc47c933b005e0f54a888035011900fe04b8250806b006c707976504da0ecc0598e8d007d00be311801b04da0ecc05991e70322028a014c01b0719007600d80f3071a006c04481bb0039006e00d832f0efe383c3c0802f00520eccc1e8062805303cc08c8115005100be00d832f0efe393401783b31d1a393412e97591ca900be74681411bd9006e00d854d01ce0154037401b803600bc742877f0f020ecc2a680e702720eec145983d009100be7428e4d05063884183854c80371dfc3c087fb005e006c26a84cf1fe600d2017c02f043638f2017ce8f1d16145c0728dee80371e04c65877f307a0ecc03181b50709005608c90b4800702540178093008e0a4c14780b700ea000c7d0910d0bd6005408697451fc6452404c825d0141005603a84950c5202747914003808e024c149828f016e01d40018f67002a3a94028804f00a653e47b74015808e0a3c149807500063d9c04980b72e8a3dbc12e83b28007011c0498293051e02dc09180750216000c04c801b0bd602840a6806504ba099c18482ef01b25d1405c80af0112394c89a9155002a44b206cd7650a09006e023828f00ea447a001c04701260a4c14780b700ea18a40018fc7021a07b417383b28007011c0498293051e02dc03a810b00060c1c184801b021a07b428283b280373eec3fd8fea800717ac023809305260a3c05b8075002e000c028801b1d5204647e0401b80ea18a408681ed00360eca05bc06b00ea125431491f31f5e04bc01785eb01b2053400b8fe90006043402880b681b3042c1838309207a1fec903409d8872087a049c047012a18a420284950866087c2f4806b00ea024c149828f1f5e3d9cba28f6f04ba256204ac0470529024e0178031080e49dc00040778b1e003413685870a6e024c1ea807680db678ccfa813d05da153201ec06d007a0f5c08e826c807b039c036803d005e02743fc808d026203ec1ad994b012a) (q (ReplayFast.packedGroup 4 0x16c00f84cd02a60422003c0f3000a017c000807701cd001600080e70b1e010cc48854501fe4c7cbc6812704da0234038805a80071ecc05280030f660f74046817b000d000e00080e70f66017c1ec8185310a09b42499795014e1534292835b2dfd000600187b3000a022c00081390016003402f8217020e0312006c0030f66061409c83dd01e60004021860f0766051ca2b824910ca5bfa005c1390006002c3d94003827203cc0008111021e056a000c003032a04e41d9815f001a1ecc3d78001001e0924b9e83d7034244c41f5808c801f000c26281a10119003609c8ff104da003c006808d000606541d9815f023d003e09c80030c1e1004c35400380be000c09c87af000203cc517860f001e09b47f887b307f6020c03e810d01d5003e001860f145e03cc3d78001001e1ecc1fd8009010601f40368022801f003409c800b811a0f84aa68879000f515c1d940038272000c0798a2f00be001c2a6894b0032029c00487b30c420eca004c0090316036a003c04b0271000e2c1813901e6017c13683670eaa3fc41d981290f66016c0ee80ed33a9000600083b30016039c008975f049205448ad87b522ad0006079800100063d1c01240038022039c005800f0766004c00080673332019400a8007010203bc0018113052d00560548041017e) (ReplayFast.packedGroup 3 0x139000200f4001800101ce28bc003805f021e062c004800b01d2001429f883502c24cbc90d40058006002c076805b000a04ec1eb80d70c1e029cafc88b910ba04ac1d9400b8006001c02f818b021e5432003c135011a001c1368005004e183a003c00101ce1fe400140058002002c00680f3000a039c02f858f06fe03fc0608007011a1d4406a88f92676040a006c00b0002039c98f826c8017000c000803d0221000e00187b2800f067c1e595030bb219dc38084950d4203d2001c0030002039c0798a2f0c1e001402f8007011a015c13695cf01fa0134bde854d014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38654 : (runProg 6 (evenMask 217) (s38654,get4 s38654 0) p38654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h38 h64 h78 h84 h87 h88 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7184 u16 16),(R u1 Z4 1)⟩,⟨Z761,(R (R Z4636 u38 38) u102 102),Z7844,Z761⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z6066,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3618,(R Z7344 u16 16),Z176⟩,⟨Z1103,(R (R (R Z4791 u38 38) u84 84) u102 102),Z1103,Z1103⟩,⟨Z2028,Z5311,Z2028,Z2028⟩,⟨Z2752,(R (R Z6598 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨Z354,Z3862,Z7459,Z354⟩,⟨Z1321,Z4936,Z1321,Z1321⟩,⟨(R u43 Z2223 43),Z5493,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z6829,Z2946,Z2946⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4216 u96 96),Z7623,(R u43 (R u27 Z522 27) 43)⟩,⟨Z1433,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1433,Z1433⟩,⟨(R u45 Z2330 45),(R Z5778 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3094,(R (R Z6970 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z7239,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4700,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5206 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3691,(R (R (R Z7369 u16 16) u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u88 Z1133 88),(R Z4861 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2059,(R (R Z5377 u84 84) u96 96),Z2059,Z2059⟩,⟨Z2787,Z6724,Z2787,Z2787⟩⟩,⟨⟨(R u88 Z391 88),Z3885,(R (R Z7487 u64 64) u128 128),(R u88 Z391 88)⟩,⟨Z1341,Z4962,Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R Z5614 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R (R Z6862 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z590 u16 16),(R Z4310 u84 84),(R (R Z7732 u64 64) u128 128),(R Z590 u16 16)⟩,⟨(R u93 Z1506 93),(R (R Z5085 u78 78) u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5810,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),Z7018,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R (R Z7291 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4734,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1866,Z5245,Z1866,Z1866⟩,⟨Z2659,Z6300,Z2659,Z2659⟩⟩,⟨⟨(R Z271 u38 38),Z3762,(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z271 u38 38)⟩,⟨(R u23 Z1168 23),Z4895,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2096 u102 102),(R Z5403 u84 84),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2834,(R Z6769 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z455,(R (R Z4092 u38 38) u102 102),(R (R Z7538 u64 64) u128 128),Z455⟩,⟨Z1357,(R Z5015 u96 96),Z1357,Z1357⟩,⟨(R u107 Z2273 107),Z5644,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2993,(R (R Z6916 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z612,(R Z4554 u96 96),Z7776,Z612⟩,⟨Z1535,(R Z5122 u78 78),Z1535,Z1535⟩,⟨(R u49 Z2492 49),(R (R Z5834 u38 38) u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3193,(R Z7064 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R Z7311 u16 16),(R u65 Z126 65)⟩,⟨Z998,(R Z4763 u78 78),Z998,Z998⟩,⟨Z1887,(R (R Z5286 u38 38) u102 102),Z1887,Z1887⟩,⟨Z2705,Z6506,Z2705,Z2705⟩⟩,⟨⟨(R u23 Z317 23),Z3818,Z7419,(R u23 Z317 23)⟩,⟨(R u93 Z1287 93),(R Z4915 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R (R (R Z5465 u38 38) u96 96) u102 102),Z2180,Z2180⟩,⟨Z2867,Z6790,Z2867,Z2867⟩⟩,⟨⟨Z489,(R (R (R Z4160 u38 38) u78 78) u102 102),Z7593,Z489⟩,⟨(R u27 Z1417 27),Z5037,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2312 45),(R (R (R Z5761 u38 38) u96 96) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),Z6937,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4584 u96 96),(R (R Z7796 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1582,(R Z5161 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2521 113),Z5868,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3258 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7192,(R u65 Z20 65)⟩,⟨Z775,(R (R Z4644 u38 38) u102 102),(R (R Z7850 u64 64) u128 128),Z775⟩,⟨Z1755,(R Z5184 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6094,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3633,(R (R (R Z7352 u16 16) u64 64) u128 128),Z185⟩,⟨Z1113,Z4800,Z1113,Z1113⟩,⟨Z2041,(R (R Z5342 u84 84) u96 96),Z2041,Z2041⟩,⟨Z2762,(R (R Z6650 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3868,(R (R Z7467 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1325,(R Z4947 u84 84),Z1325,Z1325⟩,⟨(R u107 Z2227 107),Z5499,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2953,Z6840,Z2953,Z2953⟩⟩,⟨⟨(R u107 Z542 107),Z4245,(R (R Z7631 u64 64) u128 128),(R u107 Z542 107)⟩,⟨(R (R Z1462 u91 91) u96 96),(R Z5069 u78 78),(R (R Z1462 u91 91) u96 96),(R (R Z1462 u91 91) u96 96)⟩,⟨(R u45 Z2336 45),(R Z5782 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3101 u128 128),Z6997,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7255,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4704,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5214 u38 38) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z6252 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3713,(R Z7378 u16 16),(R u65 Z232 65)⟩,⟨(R u88 Z1137 88),(R Z4865 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2069,(R (R Z5381 u84 84) u96 96),Z2069,Z2069⟩,⟨(R u23 Z2797 23),Z6744,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u88 Z395 88),(R Z3980 u78 78),(R (R Z7500 u64 64) u128 128),(R u88 Z395 88)⟩,⟨Z1345,Z4982,Z1345,Z1345⟩,⟨(R u43 Z2245 43),Z5624,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2979,Z6874,Z2979,Z2979⟩⟩,⟨⟨Z594,Z4433,Z7743,Z594⟩,⟨(R u93 Z1513 93),(R Z5093 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2457 u16 16),(R (R Z5822 u38 38) u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7026 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7296 u16 16),(R u65 Z70 65)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R Z4743 u38 38) u102 102),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1873,(R Z5270 u96 96),Z1873,Z1873⟩,⟨Z2671,Z6334,Z2671,Z2671⟩⟩,⟨⟨Z285,Z3771,Z7402,Z285⟩,⟨(R (R u23 Z1173 23) u24 24),Z4900,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2100,(R Z5414 u84 84),Z2100,Z2100⟩,⟨(R Z2838 u87 87),(R Z6775 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z465,Z4116,Z7548,Z465⟩,⟨(R u27 Z1365 27),(R Z5019 u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2277 107),Z5648,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2997,(R Z6921 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z616,(R (R (R Z4559 u38 38) u96 96) u102 102),Z7782,Z616⟩,⟨Z1539,(R (R Z5148 u78 78) u96 96),Z1539,Z1539⟩,⟨(R u113 Z2508 113),Z5838,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),Z7090,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R Z7315 u16 16),Z139⟩,⟨Z1005,(R Z4767 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R Z5290 u38 38) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z3829,Z7442,Z331⟩,⟨Z1309,(R Z4919 u78 78),Z1309,Z1309⟩,⟨Z2200,(R Z5472 u96 96),Z2200,Z2200⟩,⟨(R u88 Z2873 88),Z6796,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z501,(R Z4170 u78 78),Z7600,Z501⟩,⟨(R u27 Z1421 27),Z5049,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2316 109),(R (R (R Z5765 u38 38) u96 96) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,(R (R Z6945 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4592 u38 38) u102 102),(R (R Z7814 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u23 Z1592 23),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2525 49),Z5990,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3263,Z7167,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z7200,(R u65 Z24 65)⟩,⟨Z812,Z4655,Z812,Z812⟩,⟨Z1777,(R Z5189 u78 78),Z1777,Z1777⟩,⟨(R u49 Z2579 49),(R Z6170 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3641,(R Z7358 u16 16),(R Z191 u84 84)⟩,⟨(R u88 Z1123 88),Z4829,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2047,(R Z5347 u84 84),Z2047,Z2047⟩,⟨Z2773,Z6694,Z2773,Z2773⟩⟩,⟨⟨Z381,Z3876,Z7475,Z381⟩,⟨Z1333,(R Z4951 u84 84),Z1333,Z1333⟩,⟨(R u107 Z2232 107),Z5505,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,Z6848,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z556 107),Z4252,(R (R Z7696 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R u93 Z1493 93),(R (R Z5075 u78 78) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R Z5786 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,Z7003,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z7263,(R u1 Z42 1)⟩,⟨Z894,Z4708,Z894,Z894⟩,⟨Z1847,Z5221,Z1847,Z1847⟩,⟨Z2645,(R Z6266 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z244,Z3722,(R Z7384 u16 16),Z244⟩,⟨Z1146,(R (R Z4876 u38 38) u102 102),Z1146,Z1146⟩,⟨Z2082,(R (R (R Z5392 u38 38) u84 84) u102 102),Z2082,Z2082⟩,⟨Z2808,Z6753,Z2808,Z2808⟩⟩,⟨⟨Z401,(R (R Z4020 u38 38) u102 102),Z7523,Z401⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨(R u43 Z2249 43),(R (R Z5629 u38 38) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2985,(R (R Z6880 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z602,Z4452,(R (R Z7758 u64 64) u128 128),Z602⟩,⟨(R u93 Z1517 93),(R Z5097 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2474,(R (R Z5826 u38 38) u102 102),Z2474,Z2474⟩,⟨Z3163,(R (R Z7033 u64 64) u128 128),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R Z7302 u16 16),(R u1 Z89 1)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z4750,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1877,(R Z5274 u96 96),Z1877,Z1877⟩,⟨(R Z2678 u84 84),Z6366,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3794,Z7407,(R (R Z297 u78 78) u102 102)⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u96 96),(R Z4904 u78 78),(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R u88 (R Z1251 u87 87) 88) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5434,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,Z6780,Z2843,Z2843⟩⟩,⟨⟨Z474,(R (R Z4126 u78 78) u84 84),Z7558,Z474⟩,⟨(R u27 Z1383 27),Z5027,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2300 45),(R (R (R Z5753 u38 38) u96 96) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),(R Z6927 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4568 u96 96),Z7787,(R u45 Z625 45)⟩,⟨Z1563,(R (R Z5152 u78 78) u96 96),Z1563,Z1563⟩,⟨(R u113 Z2512 113),Z5852,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,Z7104,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z159,Z3575,(R Z7322 u16 16),Z159⟩,⟨(R Z1067 u29 29),(R (R Z4776 u38 38) u102 102),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2006,Z5298,Z2006,Z2006⟩,⟨(R u113 Z2725 113),Z6554,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z3847,Z7448,Z344⟩,⟨Z1313,Z4924,Z1313,Z1313⟩,⟨Z2204,(R (R Z5483 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u88 Z2882 88),Z6802,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4182 u78 78),Z7608,(R Z508 u78 78)⟩,⟨Z1425,Z5053,Z1425,Z1425⟩,⟨(R u109 Z2322 109),(R Z5769 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),Z6957,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4616,Z7823,(R Z746 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R (R Z5169 u38 38) u78 78) u102 102),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z6034,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,(R (R Z7172 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3394,Z7218,(R u65 Z28 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4680,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1781,(R Z5195 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6194,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R Z7363 u16 16),(R u1 Z195 1)⟩,⟨Z1127,Z4836,Z1127,Z1127⟩,⟨Z2055,(R (R Z5373 u84 84) u96 96),Z2055,Z2055⟩,⟨(R Z2783 u102 102),(R (R Z6712 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z386,Z3881,Z7480,Z386⟩,⟨Z1337,(R (R Z4958 u38 38) u102 102),Z1337,Z1337⟩,⟨(R u107 Z2236 107),(R Z5610 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,Z6852,Z2968,Z2968⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4284 u38 38) u84 84) u102 102),(R (R Z7711 u64 64) u128 128),(R Z586 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5081 u78 78) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5793 u38 38) u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3117 45),(R (R Z7008 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z7282 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z926,Z4723,Z926,Z926⟩,⟨Z1856,Z5240,Z1856,Z1856⟩,⟨Z2649,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z261,Z3758,(R Z7389 u16 16),Z261⟩,⟨(R u23 Z1162 23),(R (R Z4880 u38 38) u102 102),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2092,(R (R (R Z5396 u38 38) u84 84) u102 102),Z2092,Z2092⟩,⟨Z2819,(R (R Z6763 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),(R Z4082 u96 96),Z7531,(R u65 Z434 65)⟩,⟨Z1353,Z4990,Z1353,Z1353⟩,⟨(R u107 Z2269 107),Z5635,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,Z6896,Z2989,Z2989⟩⟩,⟨⟨Z607,Z4462,Z7769,Z607⟩,⟨Z1531,(R (R Z5117 u78 78) u96 96),Z1531,Z1531⟩,⟨Z2483,(R (R Z5830 u38 38) u102 102),Z2483,Z2483⟩,⟨(R Z3180 u64 64),Z7045,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z991,(R (R Z4758 u78 78) u96 96),Z991,Z991⟩,⟨Z1882,Z5281,Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z6436,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z303 23),Z3810,Z7414,(R u23 Z303 23)⟩,⟨(R u27 Z1258 27),(R (R Z4911 u78 78) u96 96),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2175,Z5438,Z2175,Z2175⟩,⟨(R (R Z2862 u24 24) u64 64),Z6785,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4152 u78 78) u96 96),(R (R Z7565 u64 64) u128 128),Z480⟩,⟨Z1413,(R (R Z5032 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z5757 u96 96),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3028 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4576 u96 96),Z7792,(R u109 Z657 109)⟩,⟨(R u27 Z1578 27),(R (R Z5156 u78 78) u96 96),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2516 113),Z5864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),(R (R Z7136 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3614,(R Z7328 u16 16),Z164⟩,⟨Z1095,Z4782,Z1095,Z1095⟩,⟨Z2021,Z5306,Z2021,Z2021⟩,⟨Z2736,Z6582,Z2736,Z2736⟩⟩,⟨⟨(R Z350 u87 87),Z3858,Z7453,(R Z350 u87 87)⟩,⟨Z1317,Z4932,Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R (R Z5487 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),Z6811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4194,Z7618,Z512⟩,⟨Z1429,(R (R Z5057 u78 78) u84 84),Z1429,Z1429⟩,⟨(R u109 Z2326 109),(R Z5773 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,Z6963,Z3082,Z3082⟩⟩,⟨⟨Z750,(R (R Z4628 u38 38) u102 102),(R (R Z7836 u64 64) u128 128),Z750⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z5173 u78 78),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,(R Z7177 u16 16),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z772,(R (R Z4638 u38 38) u102 102),(R (R Z7845 u64 64) u128 128),Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z6074,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3619,(R Z7345 u16 16),Z178⟩,⟨Z1104,(R Z4794 u84 84),Z1104,Z1104⟩,⟨Z2029,Z5312,Z2029,Z2029⟩,⟨(R Z2755 u38 38),(R (R Z6600 u64 64) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z357,Z3863,(R (R Z7460 u64 64) u128 128),Z357⟩,⟨Z1322,(R Z4939 u84 84),Z1322,Z1322⟩,⟨(R u43 Z2224 43),Z5494,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,Z6834,Z2947,Z2947⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4219,Z7625,(R u43 (R u27 Z528 27) 43)⟩,⟨Z1455,(R Z5066 u78 78),Z1455,Z1455⟩,⟨(R u45 Z2332 45),(R Z5779 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3098,(R (R Z6991 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R (R Z7247 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4701,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5207 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R Z7373 u16 16),(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),(R Z4862 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2066,(R (R Z5378 u84 84) u96 96),Z2066,Z2066⟩,⟨(R u23 Z2791 23),Z6726,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z392,Z3886,(R (R Z7488 u64 64) u128 128),Z392⟩,⟨Z1342,Z4963,Z1342,Z1342⟩,⟨Z2242,(R Z5615 u96 96),Z2242,Z2242⟩,⟨Z2975,Z6865,Z2975,Z2975⟩⟩,⟨⟨(R Z591 u16 16),(R Z4330 u96 96),Z7733,(R Z591 u16 16)⟩,⟨(R u93 Z1507 93),(R (R Z5086 u78 78) u84 84),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5817 u38 38) u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7022,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R (R Z7292 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4736,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1867,Z5246,Z1867,Z1867⟩,⟨Z2662,Z6314,Z2662,Z2662⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z272 u38 38)⟩,⟨(R (R u23 Z1169 23) u24 24),Z4897,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R Z2097 u102 102),(R Z5408 u84 84),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2835 u87 87),(R Z6770 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z459,Z4100,Z7541,Z459⟩,⟨Z1358,(R Z5016 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2274 107),Z5645,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2994,(R Z6917 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z613,(R Z4556 u96 96),Z7777,Z613⟩,⟨Z1536,(R Z5124 u78 78),Z1536,Z1536⟩,⟨(R u49 Z2505 49),(R (R Z5835 u38 38) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z7312 u16 16),(R u65 Z127 65)⟩,⟨Z999,(R Z4764 u78 78),Z999,Z999⟩,⟨Z1888,(R (R Z5287 u38 38) u102 102),Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6514,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3823,(R (R Z7422 u64 64) u128 128),(R u23 Z320 23)⟩,⟨(R Z1304 u91 91),(R Z4916 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2196,(R Z5467 u96 96),Z2196,Z2196⟩,⟨Z2869,(R (R Z6792 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z495,(R Z4166 u78 78),(R (R Z7596 u64 64) u128 128),Z495⟩,⟨(R u27 Z1418 27),Z5039,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2313 109),(R (R (R Z5762 u38 38) u96 96) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u91 91),Z6938,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z688,(R Z4586 u96 96),(R (R Z7802 u64 64) u128 128),Z688⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z5162 u78 78),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨Z2522,Z5869,Z2522,Z2522⟩,⟨(R Z3260 u128 128),Z7154,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3363,Z7193,(R u65 Z21 65)⟩,⟨Z776,(R (R Z4646 u38 38) u102 102),(R (R Z7851 u64 64) u128 128),Z776⟩,⟨(R Z1756 u38 38),(R Z5185 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2558 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3635,(R Z7353 u16 16),(R Z188 u84 84)⟩,⟨Z1114,Z4810,Z1114,Z1114⟩,⟨Z2043,(R Z5343 u84 84),Z2043,Z2043⟩,⟨Z2764,(R (R Z6652 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3873,Z7469,(R (R Z378 u16 16) u24 24)⟩,⟨Z1326,(R Z4948 u84 84),Z1326,Z1326⟩,⟨(R u107 Z2228 107),Z5500,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,Z6843,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z545 107),Z4246,(R (R Z7632 u64 64) u128 128),(R u107 Z545 107)⟩,⟨(R (R Z1463 u84 84) u91 91),(R Z5070 u78 78),(R (R Z1463 u84 84) u91 91),(R (R Z1463 u84 84) u91 91)⟩,⟨(R u45 Z2339 45),(R Z5783 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3102,(R (R Z7000 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R (R Z7256 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4705,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5216,Z1833,Z1833⟩,⟨Z2633,(R Z6256 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R Z7379 u16 16),(R u65 Z233 65)⟩,⟨Z1138,(R Z4866 u96 96),Z1138,Z1138⟩,⟨(R Z2072 u38 38),(R (R (R Z5382 u38 38) u84 84) u102 102),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2804,(R Z6748 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u88 Z396 88),(R Z3988 u84 84),Z7517,(R u88 Z396 88)⟩,⟨Z1346,(R (R Z4983 u38 38) u102 102),Z1346,Z1346⟩,⟨(R u43 Z2246 43),(R (R Z5626 u38 38) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2982,Z6875,Z2982,Z2982⟩⟩,⟨⟨Z596,Z4449,Z7744,Z596⟩,⟨(R u93 Z1514 93),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5823 u38 38) u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7027,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R Z7297 u16 16),(R u65 Z71 65)⟩,⟨(R u27 (R u23 Z953 23) 27),Z4747,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1874,(R Z5271 u96 96),Z1874,Z1874⟩,⟨Z2675,Z6336,Z2675,Z2675⟩⟩,⟨⟨(R Z294 u78 78),Z3773,Z7403,(R Z294 u78 78)⟩,⟨(R u88 Z1243 88),Z4901,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2101 u102 102),(R Z5415 u84 84),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2839 u87 87),(R Z6777 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z470,Z4118,(R (R Z7551 u64 64) u128 128),Z470⟩,⟨(R u27 Z1371 27),(R Z5020 u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2278 107),Z5649,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2998,(R Z6922 u16 16),Z2998,Z2998⟩⟩,⟨⟨Z617,(R (R (R Z4560 u38 38) u96 96) u102 102),Z7783,Z617⟩,⟨(R u93 Z1550 93),(R (R (R (R Z5149 u38 38) u78 78) u96 96) u102 102),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2509 113),Z5845,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3569,(R Z7317 u16 16),Z141⟩,⟨Z1009,Z4771,Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R (R Z5291 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z6534,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,Z3830,(R (R Z7443 u64 64) u128 128),Z333⟩,⟨Z1310,(R Z4920 u78 78),Z1310,Z1310⟩,⟨Z2201,(R (R Z5473 u38 38) u102 102),Z2201,Z2201⟩,⟨(R u88 Z2876 88),Z6797,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z505,(R Z4171 u78 78),Z7601,Z505⟩,⟨(R u27 Z1422 27),Z5050,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2317 109),(R (R (R Z5766 u38 38) u96 96) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,Z6951,Z3067,Z3067⟩⟩,⟨⟨(R Z695 u16 16),Z4600,(R (R Z7816 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 Z1614 93),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2526 49),Z5994,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,Z7168,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R (R Z7201 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z821,Z4665,Z821,Z821⟩,⟨(R Z1778 u102 102),(R Z5190 u78 78),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2591 49),Z6174,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3654,(R Z7360 u16 16),(R Z192 u84 84)⟩,⟨(R u88 Z1124 88),(R (R Z4830 u38 38) u102 102),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2048,(R Z5348 u84 84),Z2048,Z2048⟩,⟨Z2775,(R (R Z6698 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u88 Z382 88),Z3878,Z7476,(R u88 Z382 88)⟩,⟨Z1334,Z4953,Z1334,Z1334⟩,⟨(R u107 Z2233 107),Z5507,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,Z6849,Z2962,Z2962⟩⟩,⟨⟨(R Z559 u91 91),(R Z4262 u84 84),Z7700,(R Z559 u91 91)⟩,⟨(R u93 Z1494 93),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5787 u96 96),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u45 Z3108 45),Z7004,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R (R Z7264 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z906,Z4714,Z906,Z906⟩,⟨Z1849,(R Z5237 u96 96),Z1849,Z1849⟩,⟨Z2646,(R Z6276 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z247,Z3724,(R Z7385 u16 16),Z247⟩,⟨(R u23 Z1159 23),(R (R Z4877 u38 38) u102 102),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2083,(R (R (R Z5393 u38 38) u84 84) u102 102),Z2083,Z2083⟩,⟨Z2815,Z6754,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u78 78),Z7526,(R u1 Z414 1)⟩,⟨Z1350,Z4987,Z1350,Z1350⟩,⟨(R u43 Z2250 43),(R (R Z5630 u38 38) u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R (R Z6882 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z603,Z4453,(R (R Z7762 u64 64) u128 128),Z603⟩,⟨(R u93 Z1518 93),(R Z5098 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2476,(R (R Z5827 u38 38) u102 102),Z2476,Z2476⟩,⟨Z3165,(R (R Z7035 u64 64) u128 128),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7303 u16 16),(R u1 Z91 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4751 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1878,(R Z5275 u96 96),Z1878,Z1878⟩,⟨(R Z2679 u84 84),Z6386,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3799,Z7408,(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u96 96),(R (R Z4905 u78 78) u84 84),(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u96 96),(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u96 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5435 u38 38) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z6782,Z2846,Z2846⟩⟩,⟨⟨Z475,(R Z4140 u78 78),(R (R Z7560 u64 64) u128 128),Z475⟩,⟨(R u27 Z1384 27),Z5028,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2301 45),(R Z5754 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3007 43),(R Z6928 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4570 u96 96),Z7788,(R u45 Z627 45)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5153 u78 78) u96 96),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2513 113),Z5853,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3578,(R Z7323 u16 16),Z160⟩,⟨(R u93 Z1076 93),Z4777,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2017,Z5301,Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z6562,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3848,Z7449,(R Z347 u87 87)⟩,⟨Z1314,(R Z4927 u96 96),Z1314,Z1314⟩,⟨Z2205,(R (R Z5484 u38 38) u102 102),Z2205,Z2205⟩,⟨(R u88 Z2885 88),Z6803,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z509,(R Z4184 u78 78),Z7613,Z509⟩,⟨Z1426,Z5054,Z1426,Z1426⟩,⟨(R u109 Z2323 109),(R Z5770 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),(R (R Z6958 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4620,Z7827,(R Z747 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5170 u38 38) u78 78) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6038 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3324,(R Z7173 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3395,Z7223,(R u65 Z29 65)⟩,⟨(R Z828 u96 96),Z4688,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1782 u102 102),(R (R Z5198 u84 84) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),Z6198,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R Z7365 u16 16),(R u1 Z200 1)⟩,⟨Z1128,Z4837,Z1128,Z1128⟩,⟨Z2056,(R (R (R (R Z5374 u38 38) u84 84) u96 96) u102 102),Z2056,Z2056⟩,⟨(R Z2784 u102 102),(R Z6715 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u88 Z387 88),Z3882,(R (R Z7482 u64 64) u128 128),(R u88 Z387 88)⟩,⟨Z1338,Z4959,Z1338,Z1338⟩,⟨(R u107 Z2238 107),(R Z5611 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2970,Z6854,Z2970,Z2970⟩⟩,⟨⟨(R Z587 u16 16),(R Z4294 u84 84),Z7714,(R Z587 u16 16)⟩,⟨(R u93 Z1500 93),(R (R Z5082 u78 78) u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5794 u38 38) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3119 45),Z7012,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7286 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z927,Z4730,Z927,Z927⟩,⟨Z1858,Z5242,Z1858,Z1858⟩,⟨Z2650,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z268,Z3759,(R Z7390 u16 16),Z268⟩,⟨(R u23 Z1163 23),(R (R Z4881 u38 38) u102 102),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2093,(R Z5398 u84 84),Z2093,Z2093⟩,⟨Z2821,(R Z6764 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),(R Z4084 u96 96),Z7534,(R u65 Z437 65)⟩,⟨Z1354,(R Z5012 u96 96),Z1354,Z1354⟩,⟨(R u107 Z2270 107),Z5636,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2990,(R Z6901 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z608,Z4463,Z7772,Z608⟩,⟨Z1532,(R Z5118 u78 78),Z1532,Z1532⟩,⟨(R Z2484 u128 128),(R (R Z5831 u38 38) u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3181 u64 64),Z7049,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R Z7307 u16 16),(R u65 Z117 65)⟩,⟨Z992,(R Z4759 u78 78),Z992,Z992⟩,⟨Z1884,Z5283,Z1884,Z1884⟩,⟨(R u49 Z2692 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3813,Z7415,(R u23 Z308 23)⟩,⟨(R u27 Z1270 27),(R Z4912 u78 78),(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨Z2176,Z5440,Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),Z6786,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z483,(R (R (R Z4157 u38 38) u78 78) u102 102),(R (R Z7566 u64 64) u128 128),Z483⟩,⟨(R u27 Z1414 27),(R (R Z5033 u38 38) u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2309 45),(R Z5758 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3031 107),Z6932,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4578 u96 96),(R (R Z7793 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R u27 Z1579 27),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2517 113),Z5865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3235 u64 64),Z7142,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3615,(R Z7330 u16 16),Z165⟩,⟨Z1100,Z4783,Z1100,Z1100⟩,⟨Z2022,Z5307,Z2022,Z2022⟩,⟨Z2743,Z6586,Z2743,Z2743⟩⟩,⟨⟨(R Z351 u87 87),Z3859,Z7455,(R Z351 u87 87)⟩,⟨Z1318,Z4933,Z1318,Z1318⟩,⟨(R u43 Z2214 43),Z5489,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z6813,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4196,Z7619,(R u43 Z516 43)⟩,⟨Z1430,(R Z5060 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2327 109),(R Z5774 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3087,Z6965,Z3087,Z3087⟩⟩,⟨⟨Z752,(R (R Z4630 u38 38) u102 102),(R (R Z7839 u64 64) u128 128),Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z6052,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R Z7178 u16 16),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7188,(R u1 Z18 1)⟩,⟨Z773,(R (R Z4640 u38 38) u102 102),(R (R Z7848 u64 64) u128 128),Z773⟩,⟨Z1731,(R Z5182 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6086,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z180,Z3620,(R Z7348 u16 16),Z180⟩,⟨Z1105,(R Z4795 u84 84),Z1105,Z1105⟩,⟨Z2032,(R Z5314 u84 84),Z2032,Z2032⟩,⟨Z2756,(R (R Z6628 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z360,Z3864,Z7463,Z360⟩,⟨Z1323,(R (R Z4942 u84 84) u96 96),Z1323,Z1323⟩,⟨(R u43 Z2225 43),Z5496,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R (R Z6838 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4222 u38 38) u102 102),(R (R Z7626 u64 64) u128 128),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R Z5067 u78 78),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u45 Z2333 45),(R Z5780 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3099 u128 128),Z6992,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,Z7248,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4702,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5209,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z6236 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R Z7374 u16 16),(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),(R Z4863 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2067,(R (R Z5379 u84 84) u96 96),Z2067,Z2067⟩,⟨Z2795,Z6727,Z2795,Z2795⟩⟩,⟨⟨(R u88 Z393 88),Z3976,Z7496,(R u88 Z393 88)⟩,⟨Z1343,Z4965,Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R Z5616 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2976,Z6869,Z2976,Z2976⟩⟩,⟨⟨Z592,(R Z4429 u96 96),Z7739,Z592⟩,⟨(R u93 Z1509 93),(R (R Z5087 u78 78) u84 84),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2435,(R (R Z5820 u38 38) u102 102),Z2435,Z2435⟩,⟨(R u109 Z3143 109),Z7023,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R Z7293 u16 16),(R u65 Z68 65)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨Z1869,(R Z5268 u96 96),Z1869,Z1869⟩,⟨Z2665,Z6318,Z2665,Z2665⟩⟩,⟨⟨(R Z273 u38 38),Z3764,Z7398,(R Z273 u38 38)⟩,⟨(R (R u23 Z1170 23) u24 24),Z4898,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R Z2098 u102 102),(R Z5410 u84 84),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2836 u87 87),(R Z6773 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z460,Z4102,Z7542,Z460⟩,⟨Z1359,(R Z5017 u96 96),Z1359,Z1359⟩,⟨(R u107 Z2275 107),Z5646,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2995,(R Z6918 u16 16),Z2995,Z2995⟩⟩,⟨⟨Z614,(R (R (R Z4557 u38 38) u96 96) u102 102),Z7780,Z614⟩,⟨Z1537,(R Z5125 u78 78),Z1537,Z1537⟩,⟨(R u113 Z2506 113),(R (R Z5836 u38 38) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3203,Z7077,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R Z7313 u16 16),(R u65 Z128 65)⟩,⟨Z1003,(R Z4765 u78 78),Z1003,Z1003⟩,⟨Z1889,(R (R Z5288 u38 38) u102 102),Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6518,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z3826,Z7434,Z328⟩,⟨Z1307,(R Z4917 u78 78),Z1307,Z1307⟩,⟨Z2197,(R Z5468 u96 96),Z2197,Z2197⟩,⟨(R u88 Z2870 88),Z6793,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z499,(R Z4168 u78 78),Z7598,Z499⟩,⟨(R u27 Z1419 27),Z5040,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2314 109),(R (R (R Z5763 u38 38) u96 96) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,Z6941,Z3052,Z3052⟩⟩,⟨⟨(R Z692 u16 16),(R Z4588 u96 96),(R (R Z7807 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5163 u78 78),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2523 49),Z5871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3261 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7194,(R u65 Z22 65)⟩,⟨Z808,(R (R Z4648 u38 38) u102 102),(R (R Z7852 u64 64) u128 128),Z808⟩,⟨Z1771,(R Z5186 u78 78),Z1771,Z1771⟩,⟨Z2574,(R (R Z6100 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z189,Z3637,(R Z7354 u16 16),Z189⟩,⟨Z1115,Z4812,Z1115,Z1115⟩,⟨Z2044,(R (R (R Z5344 u38 38) u84 84) u102 102),Z2044,Z2044⟩,⟨Z2769,(R (R Z6686 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3874,Z7470,(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z4949 u84 84),Z1327,Z1327⟩,⟨(R u107 Z2229 107),Z5502,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,Z6844,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z547 107),Z4247,Z7688,(R u107 Z547 107)⟩,⟨(R (R (R Z1464 u84 84) u91 91) u96 96),(R Z5071 u78 78),(R (R (R Z1464 u84 84) u91 91) u96 96),(R (R (R Z1464 u84 84) u91 91) u96 96)⟩,⟨(R u109 Z2356 109),(R Z5784 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3103 u128 128),Z7001,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,Z7257,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4706,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5217,Z1837,Z1837⟩,⟨Z2635,(R Z6258 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1140,(R Z4867 u96 96),Z1140,Z1140⟩,⟨Z2080,(R Z5388 u84 84),Z2080,Z2080⟩,⟨(R u23 Z2805 23),Z6749,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4010 u96 96),Z7518,(R u88 Z398 88)⟩,⟨Z1347,Z4984,Z1347,Z1347⟩,⟨(R u43 Z2247 43),(R (R Z5627 u38 38) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,(R (R Z6877 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z597,Z4450,(R (R Z7747 u64 64) u128 128),Z597⟩,⟨(R u93 Z1515 93),(R Z5095 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5824 u38 38) u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3489,(R Z7298 u16 16),Z87⟩,⟨(R u27 (R u23 Z954 23) 27),Z4748,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1875,(R Z5272 u96 96),Z1875,Z1875⟩,⟨(R Z2676 u84 84),(R (R Z6346 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3774,Z7405,(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u88 (R (R Z1248 u84 84) u87 87) 88) u96 96),Z4902,(R (R u88 (R (R Z1248 u84 84) u87 87) 88) u96 96),(R (R u88 (R (R Z1248 u84 84) u87 87) 88) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5417 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z471,Z4120,Z7552,Z471⟩,⟨(R u27 Z1381 27),(R (R Z5021 u38 38) u102 102),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2298 45),Z5650,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,(R Z6923 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4562 u96 96),Z7784,Z618⟩,⟨(R u93 Z1552 93),(R (R Z5150 u78 78) u96 96),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2510 113),Z5846,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),Z7101,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z149,Z3570,(R (R (R Z7319 u16 16) u64 64) u128 128),Z149⟩,⟨Z1042,(R Z4774 u96 96),Z1042,Z1042⟩,⟨(R Z1939 u102 102),Z5293,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),Z6542,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3831,Z7444,Z335⟩,⟨Z1311,(R Z4921 u84 84),Z1311,Z1311⟩,⟨Z2202,Z5476,Z2202,Z2202⟩,⟨Z2878,Z6798,Z2878,Z2878⟩⟩,⟨⟨(R Z506 u78 78),(R Z4172 u78 78),Z7603,(R Z506 u78 78)⟩,⟨(R u27 Z1423 27),Z5051,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 Z2319 109),(R (R (R Z5767 u38 38) u96 96) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3073 u64 64),Z6954,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4602,(R (R Z7817 u64 64) u128 128),(R Z697 u16 16)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z5167 u38 38) u78 78) u102 102),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u49 Z2527 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,(R (R Z7169 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z7210,(R u65 Z26 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4667,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1779 u102 102),(R Z5191 u78 78),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2602 113),Z6176,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3656,(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z193 u84 84)⟩,⟨(R u88 Z1125 88),Z4833,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2049,(R Z5350 u84 84),Z2049,Z2049⟩,⟨Z2778,(R (R Z6700 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z384,Z3879,(R (R Z7478 u64 64) u128 128),Z384⟩,⟨Z1335,(R Z4956 u96 96),Z1335,Z1335⟩,⟨(R u107 Z2234 107),(R Z5608 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,Z6850,Z2963,Z2963⟩⟩,⟨⟨Z565,(R (R Z4276 u84 84) u96 96),Z7703,Z565⟩,⟨(R u93 Z1495 93),(R (R Z5079 u78 78) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5788 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3111 45),Z7005,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R (R Z7271 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z907,Z4716,Z907,Z907⟩,⟨Z1850,Z5238,Z1850,Z1850⟩,⟨Z2647,(R Z6278 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z249,Z3737,(R (R (R Z7387 u16 16) u64 64) u128 128),Z249⟩,⟨(R u23 Z1160 23),(R (R Z4878 u38 38) u102 102),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2084,(R (R (R Z5394 u38 38) u84 84) u102 102),Z2084,Z2084⟩,⟨Z2816,Z6759,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z420 1),Z4054,Z7527,(R u1 Z420 1)⟩,⟨Z1351,Z4988,Z1351,Z1351⟩,⟨(R u43 Z2251 43),(R (R Z5631 u38 38) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2987,(R (R Z6883 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z605,Z4455,(R (R Z7765 u64 64) u128 128),Z605⟩,⟨Z1519,(R Z5099 u78 78),Z1519,Z1519⟩,⟨Z2479,(R (R Z5828 u38 38) u102 102),Z2479,Z2479⟩,⟨Z3176,(R (R Z7036 u64 64) u128 128),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R Z7304 u16 16),(R u1 Z101 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4752 u78 78) u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1879,(R Z5276 u96 96),Z1879,Z1879⟩,⟨(R Z2680 u84 84),(R (R Z6398 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3800,(R (R Z7410 u64 64) u128 128),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u96 96),(R Z4906 u78 78),(R (R u88 (R Z1253 u84 84) 88) u96 96),(R (R u88 (R Z1253 u84 84) 88) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5436,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z6783,Z2852,Z2852⟩⟩,⟨⟨Z477,(R (R Z4149 u78 78) u96 96),Z7562,Z477⟩,⟨(R u27 Z1385 27),(R (R Z5030 u38 38) u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2306 45),(R Z5755 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z6929 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4572 u96 96),Z7789,(R u45 Z631 45)⟩,⟨Z1572,(R (R Z5154 u78 78) u96 96),Z1572,Z1572⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z161,Z3579,(R Z7325 u16 16),Z161⟩,⟨(R u93 Z1077 93),Z4779,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2018,Z5303,Z2018,Z2018⟩,⟨Z2731,(R (R Z6568 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z348,Z3849,Z7451,Z348⟩,⟨Z1315,Z4928,Z1315,Z1315⟩,⟨Z2206,(R (R Z5485 u38 38) u102 102),Z2206,Z2206⟩,⟨(R Z2887 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4185 u78 78),Z7614,(R Z510 u78 78)⟩,⟨Z1427,Z5055,Z1427,Z1427⟩,⟨(R u109 Z2324 109),(R Z5771 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),Z6961,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4624 u38 38) u102 102),(R (R Z7831 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z5171 u38 38) u78 78) u102 102),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6040 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R Z7174 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3397,(R (R Z7226 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4692,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1784,(R (R (R Z5200 u38 38) u84 84) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z6218,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z218,Z3686,(R Z7366 u16 16),Z218⟩,⟨Z1131,(R Z4859 u96 96),Z1131,Z1131⟩,⟨Z2057,(R (R Z5375 u84 84) u96 96),Z2057,Z2057⟩,⟨(R Z2785 u102 102),Z6716,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z388,Z3883,Z7483,Z388⟩,⟨Z1339,Z4960,Z1339,Z1339⟩,⟨(R u107 Z2239 107),(R Z5612 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2971,(R (R Z6855 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z588 u16 16),(R Z4302 u84 84),(R (R Z7729 u64 64) u128 128),(R Z588 u16 16)⟩,⟨(R u93 Z1501 93),(R (R Z5083 u78 78) u84 84),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5795 u38 38) u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7015 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7287,(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4732,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1862,Z5243,Z1862,Z1862⟩,⟨Z2651,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z269 u38 38),Z3760,(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z269 u38 38)⟩,⟨(R u23 Z1164 23),(R (R Z4882 u38 38) u102 102),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2094,(R Z5399 u84 84),Z2094,Z2094⟩,⟨Z2827,(R Z6765 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),Z4088,Z7535,(R u65 Z440 65)⟩,⟨Z1355,(R (R (R Z5013 u38 38) u96 96) u102 102),Z1355,Z1355⟩,⟨(R u107 Z2271 107),Z5642,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2991,Z6908,Z2991,Z2991⟩⟩,⟨⟨Z610,Z4466,Z7774,Z610⟩,⟨Z1533,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1533,Z1533⟩,⟨(R Z2485 u128 128),(R (R Z5832 u38 38) u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3182 u64 64),(R Z7053 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z7309 u16 16),(R u65 Z118 65)⟩,⟨Z993,(R (R (R Z4760 u38 38) u78 78) u102 102),Z993,Z993⟩,⟨Z1885,Z5284,Z1885,Z1885⟩,⟨(R u49 Z2693 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z309,Z3816,Z7417,Z309⟩,⟨(R Z1279 u29 29),(R (R (R Z4913 u38 38) u78 78) u102 102),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2177,Z5442,Z2177,Z2177⟩,⟨(R (R Z2865 u24 24) u64 64),Z6788,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z484,(R (R (R Z4158 u38 38) u78 78) u102 102),(R (R Z7587 u64 64) u128 128),Z484⟩,⟨(R u27 Z1415 27),(R (R Z5034 u38 38) u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2310 45),(R Z5759 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),Z6933,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4582 u96 96),Z7794,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u23 Z1580 23),(R Z5159 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2518 113),Z5866,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3236 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3616,(R (R (R Z7331 u16 16) u64 64) u128 128),Z172⟩,⟨Z1101,(R Z4786 u84 84),Z1101,Z1101⟩,⟨Z2025,Z5308,Z2025,Z2025⟩,⟨Z2745,Z6589,Z2745,Z2745⟩⟩,⟨⟨(R Z352 u87 87),Z3860,Z7456,(R Z352 u87 87)⟩,⟨Z1319,Z4934,Z1319,Z1319⟩,⟨(R u43 Z2221 43),Z5490,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),Z6814,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4202,Z7620,(R u43 Z519 43)⟩,⟨Z1431,(R (R Z5063 u78 78) u96 96),Z1431,Z1431⟩,⟨(R u109 Z2328 109),(R Z5776 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,Z6966,Z3092,Z3092⟩⟩,⟨⟨Z753,(R (R Z4632 u38 38) u102 102),(R (R Z7841 u64 64) u128 128),Z753⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),Z6058,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R Z7179 u16 16),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7191,(R u65 Z19 65)⟩,⟨Z774,(R (R Z4642 u38 38) u102 102),Z7849,Z774⟩,⟨(R Z1754 u38 38),(R Z5183 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2556 113),Z6088,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3632,(R Z7351 u16 16),Z182⟩,⟨Z1112,(R Z4797 u84 84),Z1112,Z1112⟩,⟨Z2038,(R (R (R Z5319 u38 38) u84 84) u102 102),Z2038,Z2038⟩,⟨(R Z2757 u38 38),Z6638,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z366,Z3866,Z7464,Z366⟩,⟨Z1324,(R (R (R Z4944 u38 38) u84 84) u102 102),Z1324,Z1324⟩,⟨(R u107 Z2226 107),Z5498,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,Z6839,Z2952,Z2952⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4224 u38 38) u102 102),(R (R Z7629 u64 64) u128 128),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u96 96),(R Z5068 u78 78),(R (R (R Z1461 u84 84) u91 91) u96 96),(R (R (R Z1461 u84 84) u91 91) u96 96)⟩,⟨(R u45 Z2335 45),(R Z5781 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u128 128),Z6993,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z7252,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4703,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5212 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R Z6240 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z3710,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R u88 Z1136 88),(R Z4864 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2068,(R (R Z5380 u84 84) u96 96),Z2068,Z2068⟩,⟨(R u23 Z2796 23),(R (R Z6730 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z394,(R Z3978 u78 78),Z7499,Z394⟩,⟨Z1344,(R Z4981 u96 96),Z1344,Z1344⟩,⟨(R u43 Z2244 43),(R (R Z5617 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,(R (R Z6873 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z593,(R Z4431 u96 96),(R (R Z7740 u64 64) u128 128),Z593⟩,⟨(R u93 Z1510 93),(R Z5089 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R Z2456 u64 64),(R (R Z5821 u38 38) u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),Z7024,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R Z7294 u16 16),(R u65 Z69 65)⟩,⟨Z936,(R Z4741 u96 96),Z936,Z936⟩,⟨Z1870,(R (R (R Z5269 u38 38) u96 96) u102 102),Z1870,Z1870⟩,⟨Z2666,Z6320,Z2666,Z2666⟩⟩,⟨⟨Z276,Z3765,Z7401,Z276⟩,⟨(R (R u23 Z1172 23) u24 24),Z4899,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R Z2099 u102 102),(R Z5411 u84 84),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2837 u87 87),(R Z6774 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z463,Z4114,(R (R Z7545 u64 64) u128 128),Z463⟩,⟨(R u27 Z1362 27),(R Z5018 u96 96),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2276 107),Z5647,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2996,(R Z6919 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z615,(R (R (R Z4558 u38 38) u96 96) u102 102),(R (R Z7781 u64 64) u128 128),Z615⟩,⟨Z1538,(R Z5126 u78 78),Z1538,Z1538⟩,⟨(R u113 Z2507 113),(R (R Z5837 u38 38) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3204,Z7078,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,(R Z7314 u16 16),(R u65 Z130 65)⟩,⟨Z1004,(R Z4766 u78 78),Z1004,Z1004⟩,⟨Z1890,(R (R Z5289 u38 38) u102 102),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3828,Z7435,Z330⟩,⟨Z1308,(R Z4918 u78 78),Z1308,Z1308⟩,⟨Z2199,(R Z5470 u96 96),Z2199,Z2199⟩,⟨Z2872,Z6795,Z2872,Z2872⟩⟩,⟨⟨Z500,(R Z4169 u78 78),Z7599,Z500⟩,⟨(R u27 Z1420 27),Z5047,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2315 109),(R (R (R Z5764 u38 38) u96 96) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3056,Z6942,Z3056,Z3056⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4589 u38 38) u102 102),(R (R Z7811 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u27 Z1591 27),(R Z5164 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2524 49),Z5986,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3262 u128 128),Z7163,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7197,(R u65 Z23 65)⟩,⟨Z810,Z4654,Z810,Z810⟩,⟨Z1772,(R Z5187 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3639,(R Z7357 u16 16),(R Z190 u84 84)⟩,⟨(R u88 Z1122 88),(R Z4828 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2046,(R Z5345 u84 84),Z2046,Z2046⟩,⟨Z2771,(R (R Z6688 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z380,Z3875,Z7474,Z380⟩,⟨Z1330,(R Z4950 u84 84),Z1330,Z1330⟩,⟨(R u107 Z2230 107),Z5503,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2959,(R (R Z6847 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z551 107),Z4250,Z7695,(R u107 Z551 107)⟩,⟨(R (R Z1465 u84 84) u96 96),(R Z5072 u78 78),(R (R Z1465 u84 84) u96 96),(R (R Z1465 u84 84) u96 96)⟩,⟨(R u109 Z2358 109),(R Z5785 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3104 u128 128),Z7002,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z7260,(R u1 Z41 1)⟩,⟨Z883,Z4707,Z883,Z883⟩,⟨Z1841,Z5219,Z1841,Z1841⟩,⟨Z2637,(R Z6262 u16 16),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R Z7383 u16 16),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4868 u38 38) u102 102),Z1141,Z1141⟩,⟨Z2081,(R (R (R Z5391 u38 38) u84 84) u102 102),Z2081,Z2081⟩,⟨(R u23 Z2807 23),Z6750,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4012 u96 96),Z7522,(R u88 Z399 88)⟩,⟨Z1348,Z4985,Z1348,Z1348⟩,⟨(R u43 Z2248 43),(R (R Z5628 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,Z6878,Z2984,Z2984⟩⟩,⟨⟨Z599,Z4451,(R (R Z7753 u64 64) u128 128),Z599⟩,⟨(R u93 Z1516 93),(R Z5096 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5825 u38 38) u102 102),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3158,Z7031,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7299 u16 16),Z88⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z4749,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1876,(R Z5273 u96 96),Z1876,Z1876⟩,⟨(R Z2677 u84 84),(R (R Z6348 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z296 u102 102),Z3793,Z7406,(R Z296 u102 102)⟩,⟨(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96),Z4903,(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5433 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z6779,Z2841,Z2841⟩⟩,⟨⟨Z472,(R Z4122 u78 78),(R (R Z7556 u64 64) u128 128),Z472⟩,⟨(R u27 Z1382 27),Z5024,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2299 45),Z5652,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3002 43),(R Z6924 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4566 u96 96),(R (R Z7786 u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R u93 Z1554 93),(R (R Z5151 u78 78) u96 96),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2511 113),Z5848,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),Z7102,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3572,(R Z7321 u16 16),Z158⟩,⟨(R u23 Z1045 23),Z4775,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1996,Z5296,Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6550,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,Z3842,Z7445,Z341⟩,⟨Z1312,Z4922,Z1312,Z1312⟩,⟨Z2203,(R (R Z5482 u38 38) u102 102),Z2203,Z2203⟩,⟨(R u88 Z2879 88),Z6801,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4176 u78 78),(R (R Z7604 u64 64) u128 128),(R Z507 u78 78)⟩,⟨Z1424,Z5052,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z5768 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3074 u64 64),Z6955,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,Z4603,Z7820,Z724⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R (R Z5168 u38 38) u78 78) u102 102),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2528 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3321,(R (R Z7171 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R (R Z7214 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4676,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1780 u102 102),(R Z5192 u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2603 113),Z6178,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3680,(R Z7362 u16 16),Z194⟩,⟨Z1126,Z4835,Z1126,Z1126⟩,⟨Z2054,(R Z5351 u84 84),Z2054,Z2054⟩,⟨(R Z2781 u102 102),(R (R Z6710 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u88 Z385 88),Z3880,Z7479,(R u88 Z385 88)⟩,⟨Z1336,Z4957,Z1336,Z1336⟩,⟨(R u107 Z2235 107),(R (R (R Z5609 u38 38) u96 96) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,Z6851,Z2965,Z2965⟩⟩,⟨⟨Z579,(R Z4280 u84 84),(R (R Z7704 u64 64) u128 128),Z579⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5080 u38 38) u78 78) u84 84) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5790 u38 38) u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3113 45),Z7007,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z7274,(R u1 Z45 1)⟩,⟨Z908,Z4721,Z908,Z908⟩,⟨Z1853,(R (R Z5239 u38 38) u102 102),Z1853,Z1853⟩,⟨Z2648,(R Z6286 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z258,Z3756,(R Z7388 u16 16),Z258⟩,⟨(R u23 Z1161 23),(R (R Z4879 u38 38) u102 102),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2085,(R (R (R Z5395 u38 38) u84 84) u102 102),Z2085,Z2085⟩,⟨Z2818,Z6762,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z423 1),Z4070,(R (R Z7530 u64 64) u128 128),(R u1 Z423 1)⟩,⟨Z1352,Z4989,Z1352,Z1352⟩,⟨(R u43 Z2252 43),Z5633,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2988,(R Z6885 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z606,Z4461,(R (R Z7768 u64 64) u128 128),Z606⟩,⟨Z1530,(R Z5101 u78 78),Z1530,Z1530⟩,⟨(R Z2482 u128 128),(R (R Z5829 u38 38) u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3179 u64 64),(R Z7037 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R Z7305 u16 16),(R u65 Z115 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4753 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1880,(R (R Z5277 u38 38) u102 102),Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3801,Z7413,Z300⟩,⟨Z1254,(R Z4908 u78 78),Z1254,Z1254⟩,⟨Z2155,Z5437,Z2155,Z2155⟩,⟨(R Z2861 u64 64),Z6784,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z478,(R (R Z4150 u78 78) u96 96),(R (R Z7563 u64 64) u128 128),Z478⟩,⟨(R u27 Z1386 27),(R (R Z5031 u38 38) u102 102),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2307 45),(R Z5756 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z6930 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4574 u96 96),(R (R Z7790 u64 64) u128 128),(R u45 Z633 45)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z5155 u78 78) u96 96),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2515 113),Z5858,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),Z7132,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3613,(R Z7327 u16 16),Z162⟩,⟨(R Z1091 u87 87),Z4781,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2020,Z5305,Z2020,Z2020⟩,⟨Z2734,Z6574,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z3854,(R (R Z7452 u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1316,(R (R Z4929 u38 38) u102 102),Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R (R Z5486 u38 38) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),Z6809,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4188 u78 78),(R (R Z7617 u64 64) u128 128),(R Z511 u78 78)⟩,⟨Z1428,Z5056,Z1428,Z1428⟩,⟨(R u109 Z2325 109),(R Z5772 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,Z6962,Z3080,Z3080⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4626 u38 38) u102 102),Z7833,(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5172 u78 78),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z6044,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,(R Z7175 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3399,Z7238,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4698,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5203 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6226,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R Z7368 u16 16),(R u65 Z221 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z4860 u38 38) u96 96) u102 102),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2058,(R (R Z5376 u84 84) u96 96),Z2058,Z2058⟩,⟨(R Z2786 u102 102),Z6718,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u88 Z389 88),Z3884,(R (R Z7485 u64 64) u128 128),(R u88 Z389 88)⟩,⟨Z1340,Z4961,Z1340,Z1340⟩,⟨(R u107 Z2240 107),(R Z5613 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2972,Z6858,Z2972,Z2972⟩⟩,⟨⟨Z589,(R Z4308 u84 84),(R (R Z7731 u64 64) u128 128),Z589⟩,⟨(R u93 Z1503 93),(R (R Z5084 u78 78) u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5797,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),Z7017,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7289 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R Z4733 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1864,Z5244,Z1864,Z1864⟩,⟨Z2652,Z6298,Z2652,Z2652⟩⟩,⟨⟨(R Z270 u38 38),Z3761,(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z270 u38 38)⟩,⟨(R u23 Z1167 23),Z4887,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2095,(R Z5401 u84 84),Z2095,Z2095⟩,⟨Z2830,(R Z6766 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4090 u38 38) u102 102),Z7537,(R u65 Z446 65)⟩,⟨Z1356,(R Z5014 u96 96),Z1356,Z1356⟩,⟨(R u107 Z2272 107),Z5643,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2992,Z6913,Z2992,Z2992⟩⟩,⟨⟨Z611,Z4468,(R (R Z7775 u64 64) u128 128),Z611⟩,⟨Z1534,(R Z5121 u78 78),Z1534,Z1534⟩,⟨(R Z2486 u128 128),(R (R Z5833 u38 38) u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3184 u64 64),(R Z7057 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R Z7310 u16 16),(R u65 Z125 65)⟩,⟨Z997,(R Z4761 u78 78),Z997,Z997⟩,⟨Z1886,(R (R Z5285 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2694 49),Z6498,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3817,Z7418,(R u23 Z310 23)⟩,⟨(R u93 Z1286 93),(R Z4914 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R Z5464 u96 96),Z2178,Z2178⟩,⟨(R (R Z2866 u24 24) u64 64),Z6789,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z488,(R (R (R Z4159 u38 38) u78 78) u102 102),Z7592,Z488⟩,⟨(R u27 Z1416 27),(R (R Z5035 u38 38) u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2311 45),(R Z5760 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),Z6936,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4583 u96 96),(R (R Z7795 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u23 Z1581 23),(R Z5160 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2519 113),Z5867,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3237,Z7149,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z174,Z3617,(R Z7343 u16 16),Z174⟩,⟨Z1102,(R (R Z4789 u84 84) u96 96),Z1102,Z1102⟩,⟨Z2026,Z5309,Z2026,Z2026⟩,⟨Z2749,Z6594,Z2749,Z2749⟩⟩,⟨⟨Z353,Z3861,Z7457,Z353⟩,⟨Z1320,Z4935,Z1320,Z1320⟩,⟨(R u43 Z2222 43),Z5491,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z6817 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),(R Z4214 u96 96),(R (R Z7622 u64 64) u128 128),(R u43 Z521 43)⟩,⟨Z1432,(R Z5064 u78 78),Z1432,Z1432⟩,⟨Z2329,(R Z5777 u96 96),Z2329,Z2329⟩,⟨Z3093,Z6967,Z3093,Z3093⟩⟩,⟨⟨Z758,(R (R Z4633 u38 38) u102 102),(R (R Z7842 u64 64) u128 128),Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z6062,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R Z7183 u16 16),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38654 ok38654)
