import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s26422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 7822131139562495524888) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15772246155) (lf 122604942131212) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1044926383753330726) (lf 15638241481) (lf 15638241481))) (node (node (lf 92918464454791) (lf 1144021517937393688) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380184383522) (lf 123151745286172) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 132505178595529) (lf 630578717843881992) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177961) (lf 1044925280483147812) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671497359) (lf 112163272884288) (lf 10671497359) (lf 10671497359)) (node (lf 3825623061) (lf 9372080983420424912926) (lf 3825623061) (lf 3825623061)) (node (lf 6510288969) (lf 6272559594774731063308) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037532) (lf 7674674294856513683506) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671546515) (lf 711647907975233552) (lf 10671546515) (lf 10671546515)) (node (lf 175926222979120) (lf 131955220398144) (lf 175926222979120) (lf 175926222979120)) (node (lf 12986944728738600517712) (lf 6567779558648170446862) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 954846689523925016) (lf 125905424130181) (lf 125905424130181)) (node (lf 130306960662733) (lf 116011228725310) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 127554087092272) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793767399558) (lf 16107724828) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 131955220398108) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 765699906710355976) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 7674728330355460833316) (lf 8389566565) (lf 8389566565))) (node (node (lf 44531361882121) (lf 138549404860480) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570589206) (lf 9371954888128416448552) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007699) (lf 936836692819181580) (lf 1007699) (lf 1007699)) (lf 17114816751)) (node (node (lf 119307817394325) (lf 1080950781651435536) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377247941) (lf 9371873840927309676616) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 738671705970737172) (lf 1925315) (lf 1925315)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 9371954879332323426328) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 950352991003951142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1098979474886524984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 24740957921293) (lf 131952335372318) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040419495) (lf 9371702681051725103134) (lf 16040419495) (lf 16040419495)) (node (lf 9002984002601856041108) (lf 747672308155727880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023657) (lf 8560226090190170095654) (lf 2023657) (lf 2023657))) (node (node (lf 936828446616682632) (lf 1008918479804039244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819325099) (lf 918836583665762362) (lf 12819325099) (lf 12819325099)) (node (lf 2056395) (lf 6789167508031340363788) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 1946378251) (lf 131951059533840) (lf 1946378251) (lf 1946378251)) (node (lf 13893165191) (lf 1144046260438679628) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1062930883168043028) (lf 16443580645) (lf 16443580645)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 1135014318145765392) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 927833887449874460) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 122608700391472) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 747687701318516772) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552835717) (lf 1144021519279570988) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 9298059819944828796958) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023641) (lf 7674674271766769500168) (lf 2023641) (lf 2023641)) (node (lf 8523833459) (lf 9002947950159027896362) (lf 8523833459) (lf 8523833459))) (node (node (lf 5704491029) (lf 131956429316192) (lf 5704491029) (lf 5704491029)) (node (lf 4362592287) (lf 1144046259230720058) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 7674701295563557027852) (lf 15101305037) (lf 15101305037)) (lf 3490065)) (node (node (lf 10551960965571011592206) (lf 1080987065535692816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107668971721) (lf 9372081019704308629600) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 765702107344224292) (lf 16577781927) (lf 16577781927)) (lf 3539279)))) (node (node (node (node (lf 548875) (lf 3228003) (lf 548875) (lf 548875)) (node (lf 123156108083344) (lf 9371657641756916432920) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388872717) (lf 1071979316256817164) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 801734202898137130) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 84122371432581) (lf 4295254044) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 1008916274136809500) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579145) (lf 8707493781512778776584) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 7010564478907416199204) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892706443) (lf 116559171977280) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 1008898681950699560) (lf 7852154901) (lf 7852154901)) (node (lf 14564368585) (lf 7231790286609372577804) (lf 14564368585) (lf 14564368585)) (node (lf 2072821) (lf 9002893911361545863218) (lf 2072821) (lf 2072821))) (node (node (lf 31337759285257) (lf 900799095143366672) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 131955623100480) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 747685509006147604) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1026913085091496068) (lf 1143997876692058136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793800333) (lf 950352990869733412) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 855781796473192498) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 139651063988252) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 1135023662652096540) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 882793497022201864) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 9003074047650059616292) (lf 16980549845) (lf 16980549845))) (node (node (lf 10035389090457605750796) (lf 139648916504640) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 466985) (lf 131952938582060) (lf 466985) (lf 466985)) (node (lf 1007643) (lf 6272631652368769122316) (lf 1007643) (lf 1007643)) (lf 2089213)) (node (node (lf 101715631349897) (lf 7527028265980833103888) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670170696942895236) (lf 1144046260170244168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 756691601501437980) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 950363986388828202) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307497500845) (lf 1098982773421408318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 1144001175226966046) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583335) (lf 7822257243650597011486) (lf 16040583335) (lf 16040583335)) (node (lf 974937) (lf 8560036922513145774088) (lf 974937) (lf 974937)) (node (lf 2007257) (lf 1044928579018031146) (lf 2007257) (lf 2007257))) (node (node (lf 10134659219) (lf 1144026468625399884) (lf 10134659219) (lf 10134659219)) (node (lf 16845856947) (lf 1135009369000771642) (lf 16845856947) (lf 16845856947)) (node (lf 1810525) (lf 9002776796880513089548) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 10671579283) (lf 7822320286348798918672) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 9371900865823608832078) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8707664924895688933396) (lf 15906676933) (lf 15906676933)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 878288798956634136) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 1134999473395925020) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 1098994319501459506) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 7674593222366639472676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918828891648401546) (lf 918841538850160698) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381381648) (lf 9298077834343338311710) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728663) (lf 7674728314962298044424) (lf 1728663) (lf 1728663)) (node (lf 16980598971) (lf 936846584397054000) (lf 16980598971) (lf 16980598971))) (node (node (lf 954846693886673028) (lf 1144037463741677664) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341883) (lf 1008916274136809536) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 8707908114877520871436) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 88521357615247) (lf 1144046256412147728) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560262138234951729288) (lf 950352988990685192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731273269289) (lf 855774099891798052) (lf 57731273269289) (lf 57731273269289)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7822194189957278826520) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 1044957718626762766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1044928582776586282) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111941) (lf 109964249595932) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772115115) (lf 927853678659469340) (lf 15772115115) (lf 15772115115)) (node (lf 132505178546321) (lf 7674485120582419595272) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846332147) (lf 8707664933691781955620) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 123156241842240) (lf 1187857) (lf 1187857)) (node (lf 7852040213) (lf 7822320299542938452008) (lf 7852040213) (lf 7852040213)) (node (lf 1843417) (lf 738678309214519308) (lf 1843417) (lf 1843417)) (node (lf 16980484317) (lf 9002893914660080746552) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330573028832560988168) (lf 1008885487810871312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681079912863791333380) (lf 1135030259721961536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 828750302298963988) (lf 1892581) (lf 1892581)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 9371864807339775852568) (lf 11342766215) (lf 11342766215)) (node (lf 8117504253868195217548) (lf 1004400584444756004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788191944845590572) (lf 1062947379332612146) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 89620801388574) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 1144037459110920220) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 1098966279136378888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040503) (lf 936839987327270950) (lf 1040503) (lf 1040503))) (node (node (lf 88520417992841) (lf 927851487487967304) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825541145) (lf 9371873825534146887724) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 7231862344203410636812) (lf 1810635) (lf 1810635)) (lf 2072817)) (node (node (lf 7969714099905612644488) (lf 9371720687753653223440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6912811079) (lf 8265096220299510841420) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 6567806583544469602324) (lf 7047258149) (lf 7047258149)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 878288798419763216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 927828389891653660) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813078204559) (lf 1044951123436044330) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 1044949473497514064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017453136196747268) (lf 1135014319756378152) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130854635782310) (lf 918821190502973470) (lf 130854635782310) (lf 130854635782310)) (node (lf 679959) (lf 828737101985349640) (lf 679959) (lf 679959)) (node (lf 1908921) (lf 7674647268860702900266) (lf 1908921) (lf 1908921))) (node (node (lf 12013756563) (lf 1135020368882270286) (lf 12013756563) (lf 12013756563)) (node (lf 16980074669) (lf 7822347331036307374138) (lf 16980074669) (lf 16980074669)) (node (lf 6510321693) (lf 1062926485121531916) (lf 6510321693) (lf 6510321693)) (lf 3326217)) (node (node (lf 12550627467) (lf 1080976070419251216) (lf 12550627467) (lf 12550627467)) (node (lf 99135164195684672269221896) (lf 9372081009808703979598) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 8707691946493453205524) (lf 15369543845) (lf 15369543845)) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 900827138058944536) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 954865381221548060) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388905489) (lf 1099000916973879352) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718415) (lf 6567806592340562624548) (lf 17114718415) (lf 17114718415))) (node (node (lf 43432789811215) (lf 1008913531397734458) (lf 43432789811215) (lf 43432789811215)) (node (lf 942131) (lf 1080980469405351966) (lf 942131) (lf 942131)) (node (lf 2023623) (lf 9002947931467330224136) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 1044936275599491120) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558434312324) (lf 1144052854756982908) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114325179) (lf 927853678659469376) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 765699907113009166) (lf 1040479) (lf 1040479)) (lf 3440925)) (node (node (lf 8191075032088930599054) (lf 83567178907672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302231115) (lf 950373879711924232) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059530792) (lf 1062939682751217700) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7822257240352062128152) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 122606687879206) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 101165807632432) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261243017) (lf 116561319460892) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131661) (lf 1135019264605519900) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906933904) (lf 7674512142180183867400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854089) (lf 16107462720) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228325415) (lf 9371873823335123632168) (lf 4228325415) (lf 4228325415)) (node (lf 1777817) (lf 801728703997820940) (lf 1777817) (lf 1777817)) (node (lf 14093884496544365527102) (lf 8560226103384309628990) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520954929289) (lf 711647910256951312) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840344261) (lf 1144052852273938496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1044923084413141012) (lf 1925351) (lf 1925351)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 9298113859841822457880) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 1004417077119418404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 936849888300892216) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 918841536971112478) (lf 11476885643) (lf 11476885643)) (node (lf 15906218125) (lf 756691603112132638) (lf 15906218125) (lf 15906218125)) (node (lf 134704470204565) (lf 6789140484234552836104) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 9002812839971183280166) (lf 17114783987) (lf 17114783987))) (node (node (lf 114908697043081) (lf 1135017070347386952) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416516248) (lf 1080987067414741036) (lf 12416516248) (lf 12416516248)) (node (lf 2056415) (lf 6272640659568023879692) (lf 2056415) (lf 2056415)) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 918813493921579024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13893181639) (lf 1080987069562224716) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 9002776801278559600660) (lf 7852564549) (lf 7852564549)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 107212047908880) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 1134993975837704220) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 1098994318964588586) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 1062977066146562152) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416605737) (lf 131951999057950) (lf 35737416605737) (lf 35737416605737)) (node (lf 974871) (lf 7674647250169005228040) (lf 974871) (lf 974871)) (node (lf 2056315) (lf 8707691958588081111082) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 131955623100483) (lf 1946361877) (lf 1946361877)) (node (lf 1564735) (lf 9371900854828492554298) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 8707664920497642422284) (lf 8389369933) (lf 8389369933)) (lf 3326221)) (node (node (lf 1279072873654468628) (lf 8265096187314162008080) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128107132035269) (lf 1135039061720793172) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 8560226080294565445652) (lf 16040927463) (lf 16040927463)) (lf 3457357))) (node (node (node (lf 79791760605869319544422404) (lf 1008913529116033048) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 109955995140124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573325) (lf 5239505895649074839560) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107217) (lf 9002776810074652622884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956875) (lf 109964249595968) (lf 9731956875) (lf 9731956875)) (node (lf 133052920774802) (lf 9298167906335885885470) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 1044949469739221040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 253975) (lf 7526956208386795044880) (lf 253975) (lf 253975)) (node (lf 35738356228145) (lf 1135019264605519936) (lf 35738356228145) (lf 35738356228145)) (node (lf 2089183) (lf 855771899660582926) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 131951596109848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772262603) (lf 122606285062156) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 91270202916902) (lf 15638257865) (lf 15638257865)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 123156108132504) (lf 8264852997332330070040) (lf 123156108132504) (lf 123156108132504)) (node (lf 8634004080183119200394) (lf 1004410478438940684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 1062940782262845478) (lf 15638241449) (lf 15638241449))) (node (node (lf 110510650499207) (lf 107212987154460) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736873683535806474) (lf 16106651676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858284177) (lf 6789032397843495747592) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856721) (lf 1062939679261065252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113810124972175) (lf 113260637044800) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852204083) (lf 7527046293573482151976) (lf 7852204083) (lf 7852204083)) (node (lf 6510288921) (lf 666609713886167052) (lf 6510288921) (lf 6510288921)) (node (lf 2072827) (lf 8707691962986127622194) (lf 2072827) (lf 2072827))) (node (node (lf 10671546503) (lf 756683904920027152) (lf 10671546503) (lf 10671546503)) (node (lf 1597507) (lf 1135020364117164096) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 936826793187737614) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 1008889885857677336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121510062301325) (lf 122608298491966) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 129753110380592) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793767399556) (lf 138549404860444) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 1135020364117164060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1990867) (lf 87970057420808) (lf 1990867) (lf 1990867)) (node (lf 8389566549) (lf 8560172045895129923620) (lf 8389566549) (lf 8389566549))) (node (node (lf 44533509398541) (lf 138546787147840) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544167936022) (lf 1135039058768003112) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 679963) (lf 1044923083876270092) (lf 679963) (lf 679963)) (lf 17114783983)) (node (node (lf 101715094446217) (lf 9297870661063897497616) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 9371900862525073948744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 6567779561946705330196) (lf 1990851) (lf 1990851)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061863) (lf 1135039057694261272) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644899552838074382) (lf 116009885630506) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 936853186835775550) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42333143965709) (lf 131954482855966) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583339) (lf 1080958479172468766) (lf 16040583339) (lf 16040583339)) (node (lf 9003002017000365523092) (lf 6567788562548890320904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023609) (lf 801734195516145706) (lf 2023609) (lf 2023609))) (node (node (lf 936836693155233932) (lf 131955087138892) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16845889723) (lf 954865381221597242) (lf 16845889723) (lf 16845889723)) (node (lf 1663131) (lf 7231889365801174908940) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 3959660571) (lf 1134986279256588304) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1098959680723877908) (lf 15638241477) (lf 15638241477)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 1144003925214478352) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 954855485616750620) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523156041) (lf 127558314950704) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 6567788577942053109796) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 102265520652346) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381414440) (lf 9371846796239801221150) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1777815) (lf 8560117987306438590472) (lf 1777815) (lf 1777815)) (node (lf 8523833451) (lf 8707908131370195288106) (lf 8523833451) (lf 8523833451))) (node (node (lf 117108257235091) (lf 1135030262339436640) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523358271) (lf 918844280247222336) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 7674728317161321299980) (lf 16980386013) (lf 16980386013)) (lf 3522833)) (node (node (lf 10551960982613777399830) (lf 9298167898639304491024) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443769540) (lf 1144052859924365436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 90170691289124) (lf 15503777959) (lf 15503777959)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 756688304577249304) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 87970460360718) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 828755800662409258) (lf 15638012073) (lf 15638012073))) (node (node (lf 92918464454789) (lf 10939269148) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 131954817695772) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724066449) (lf 9002641686692668473352) (lf 114912724066449) (lf 114912724066449)) (node (lf 1990771) (lf 7231925407792333471780) (lf 1990771) (lf 1990771))) (node (node (lf 10671480967) (lf 116553870237760) (lf 10671480967) (lf 10671480967)) (node (lf 3825508373) (lf 131952670146600) (lf 3825508373) (lf 3825508373)) (node (lf 1777877) (lf 7674512144379207122956) (lf 1777877) (lf 1777877)) (node (lf 2072813) (lf 8560226096787239862322) (lf 2072813) (lf 2072813))) (node (node (lf 10330428896601853558792) (lf 918813493921284112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 1135023662652096576) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 765699907515662356) (lf 843877) (lf 843877)) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 9371846792941266337816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1004396186398179364) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 882803394237464626) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 878296495940796446) (lf 9597722763) (lf 9597722763)) (node (lf 11611234469) (lf 1144030862041055260) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726248130400632900) (lf 936836692550746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 765703199339659302) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035389090457605750792) (lf 139646432993344) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 466969) (lf 7527172396562072010796) (lf 466969) (lf 466969)) (node (lf 104576584825608356753915930) (lf 738667307924226060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114833137)) (node (node (lf 119307817394313) (lf 7822176171160722800656) (lf 119307817394313) (lf 119307817394313)) (node (lf 8412670172895966150788) (lf 9372081006510169096264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 8707601874500905631764) (lf 7315726437) (lf 7315726437)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 138551552344099) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 86865713807388) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858267791) (lf 950367284923760682) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 936856485370658884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 80999653353768227677749252) (lf 1144021518340046878) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040386703) (lf 1080966175753977886) (lf 16040386703) (lf 16040386703)) (node (lf 729111) (lf 9002758780282980319240) (lf 729111) (lf 729111)) (node (lf 2007225) (lf 1062942977795948586) (lf 2007225) (lf 2007225))) (node (node (lf 10403094675) (lf 954876383787122766) (lf 10403094675) (lf 10403094675)) (node (lf 12550758555) (lf 1144016568389730362) (lf 12550758555) (lf 12550758555)) (node (lf 6510321749) (lf 801717702841729036) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 10671579275) (lf 1080973871395962896) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 1080987069696442446) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 9002812830075578630164) (lf 15906676901) (lf 15906676901)) (lf 3195205))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 1144006672784883740) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 1099000916571226162) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 8560036937906308562980) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828891447050372) (lf 927848738104918074) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 9371864810638310735902) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1827015) (lf 8560226073697495678984) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 1062947375842476080) (lf 17114816755) (lf 17114816755))) (node (node (lf 116558434312338) (lf 138554572824700) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705567) (lf 131954817695808) (lf 69823216705567) (lf 69823216705567)) (node (lf 1135030266232471756) (lf 9003074034455920082956) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522841)) (node (node (lf 88521357582479) (lf 9372080975723843518480) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560262142083443769480) (lf 1004396184519131144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621353597059760168) (lf 882795697656070180) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 1080958478769815576) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 950352989795991572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 1062942981286101034) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001391241) (lf 112163272884252) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 954875276826345500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8855446076609906966728) (lf 720657313366704136) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16443662515) (lf 8781451909986754379812) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 123151745310784) (lf 9346855575561) (lf 9346855575561)) (node (lf 1387172460663029780) (lf 7822338313941447966760) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 15101272217) (lf 747685508469276684) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 8560226100085774745656) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560971784) (lf 131951059238928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681115941660810297348) (lf 1144037459110920256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 855771900063236116) (lf 1925349) (lf 1925349)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 9298086838244058185752) (lf 15503532199) (lf 15503532199)) (node (lf 8707800064226900869260) (lf 950360687451242532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 1098976176351641650) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10403045515) (lf 86865915412510) (lf 10403045515) (lf 10403045515)) (node (lf 11611185293) (lf 138554572242972) (lf 11611185293) (lf 11611185293)) (node (lf 134704738771141) (lf 6125057697579801018376) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023667) (lf 1044926379994775590) (lf 2023667) (lf 2023667))) (node (node (lf 114908697059465) (lf 954873085252239432) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543145) (lf 8265096202707324796972) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 7674584201973245181964) (lf 2056413) (lf 2056413)) (lf 2072801)) (node (node (lf 7969822190145161576596) (lf 837748699823554576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4899528711) (lf 1080980472492359756) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 6789167512429386874900) (lf 7852630117) (lf 7852630117)) (lf 3522871))) (node (node (node (lf 1006706695) (lf 878296495001272336) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 954849988058529820) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532717199) (lf 1044957720505810986) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007367613317292) (lf 1062963872007028816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000834017453136398098436) (lf 1144006675268616232) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130853293572238) (lf 927828389891932190) (lf 130853293572238) (lf 130853293572238)) (node (lf 778263) (lf 936823494652854280) (lf 778263) (lf 778263)) (node (lf 1777849) (lf 8707664936990316838954) (lf 1777849) (lf 1777849))) (node (node (lf 7748434236364146507923) (lf 1144027568137027662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1523884) (lf 8265096210403906191418) (lf 1523884) (lf 1523884)) (node (lf 6241820749) (lf 1098955282677366796) (lf 6241820749) (lf 6241820749)) (lf 3178765)) (node (node (lf 837756402512576650) (lf 9371864802941729341456) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 110514274869385) (lf 1080987070099095636) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 9002839851673342902292) (lf 7449944167) (lf 7449944167)) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 918841536568459288) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 1008908577555300380) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395921) (lf 1062972121565462608) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017742) (lf 6789167521225479897124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43432789794823) (lf 131954483085370) (lf 43432789794823) (lf 43432789794823)) (node (lf 133603213598867) (lf 9298113863140357341214) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630359) (lf 9003056017858387312648) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 1062950674377408560) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 954875276826345536) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 87970460073998) (lf 778271) (lf 778271)) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 900803493189877784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7181295691) (lf 1004417075240370184) (lf 7181295691) (lf 7181295691)) (node (lf 1621353596925313064) (lf 1071946882005975076) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 900803493190172696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 14966587440) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 104464342564912) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379382255801213173892) (lf 123156241842204) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 1144026463994478620) (lf 59926672416811) (lf 59926672416811)) (node (lf 8855446076609772716176) (lf 9002677715489687502856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 16106676288) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228325399) (lf 1080980470076440616) (lf 4228325399) (lf 4228325399)) (node (lf 761931) (lf 828750301762093068) (lf 761931) (lf 761931)) (node (lf 14093884494345342271550) (lf 9002947961154144174142) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101715631349911) (lf 7526983229984559317008) (lf 101715631349911) (lf 101715631349911)) (node (lf 112713432342661) (lf 1080976074177347656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 1062937482922655764) (lf 1990887) (lf 1990887)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 9371900836136794882072) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 1062972118612672548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 1044936279357980728) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 927848736225869854) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 8264898036627138740254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 7231862342004387381256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 7010591501604692099110) (lf 17114783975) (lf 17114783975))) (node (node (lf 114909770817677) (lf 1144024267454660680) (lf 114909770817677) (lf 114909770817677)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 8707610877302113878028) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 1269787) (lf 927820693310537744) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 9298167931624653324364) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 801722100888240148) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 1144001175226662940) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297806) (lf 1099000916034355242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740300103782) (lf 1099005863165591656) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 95117487743109) (lf 918828887084392492) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055115281) (lf 1134993975837982750) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038938879508502) (lf 8560090965708674318344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523849851) (lf 9002839863767970807850) (lf 8523849851) (lf 8523849851))) (node (node (lf 46731190542357) (lf 131955624009812) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592315) (lf 1080987068354265146) (lf 4362592315) (lf 4362592315)) (node (lf 6241755165) (lf 9002812825677532119052) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 1279072873654468620) (lf 1080980468465827856) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 114912455598217) (lf 1144046260975550548) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 9002947938064399990804) (lf 15638257831) (lf 15638257831)) (lf 3359055))) (node (node (node (lf 79791760605869320014209030) (lf 131954482806808) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 112155286831132) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132505178595533) (lf 5460866824533992112136) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194345) (lf 801730896981262372) (lf 16175194345) (lf 16175194345))) (node (node (lf 87420906365063) (lf 112155286831139) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 9371954882630858309662) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288981) (lf 8707502790911056789516) (lf 6510288981) (lf 6510288981)) (node (lf 1711436586065756268) (lf 1098992666072973360) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893331) (lf 7822104113566684741648) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047669808) (lf 1144026463994478656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 882793497424855054) (lf 1826975) (lf 1826975)) (lf 3440927)) (node (node (lf 88521357598865) (lf 1134990677302804504) (lf 88521357598865) (lf 88521357598865)) (node (lf 13758980235) (lf 1004392886252634124) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 801732003874881574) (lf 15638257833) (lf 15638257833)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 123156108132496) (lf 1080950782188306456) (lf 123156108132496) (lf 123156108132496)) (node (lf 1679437) (lf 950373879980359692) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 1098969579281874982) (lf 16175145161) (lf 16175145161))) (node (node (lf 92919001325703) (lf 107213926793244) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884532266470469812234) (lf 138546787123228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595473) (lf 7231754255613330292744) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177937) (lf 1098968476816900132) (lf 16175177937) (lf 16175177937))) (node (node (lf 13892722831) (lf 113262784528448) (lf 13892722831) (lf 13892722831)) (node (lf 3422855189) (lf 900812289283194920) (lf 3422855189) (lf 3422855189)) (node (lf 5973286937) (lf 6567707499954620760076) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 9002839868166017318962) (lf 16980599029) (lf 16980599029))) (node (node (lf 711652314142883974) (lf 837748699420655632) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 565315) (lf 1144027563506122816) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 9002812826777043746830) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284316102818) (lf 131951596404760) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 130306155323533) (lf 127558315409512) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 134151156957232) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 138551552344092) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 1144027563506122780) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 801728703729385480) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 8560226089090658467876) (lf 7852564565) (lf 7852564565))) (node (node (lf 44533509398537) (lf 138551552344128) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 1144046258022760488) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 1062937482385784844) (lf 1007691) (lf 1007691)) (lf 17114718399)) (node (node (lf 119307280490633) (lf 9371657637358869921808) (lf 119307280490633) (lf 119307280490633)) (node (lf 7822338331541218279556) (lf 1080987069293789256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 6789140490831622602772) (lf 1597603) (lf 1597603)) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1144046256949018648) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858300615) (lf 950357389318963242) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057627309) (lf 1044939577892864062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217707533) (lf 1135014319085289502) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040419471) (lf 9371720695450234617886) (lf 16040419471) (lf 16040419471)) (node (lf 729171) (lf 6789149491433807593480) (lf 729171) (lf 729171)) (node (lf 16577798329) (lf 828755793683021866) (lf 16577798329) (lf 16577798329))) (node (node (lf 936836693155233928) (lf 1135019269370642508) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12550824107) (lf 1008908577555349562) (lf 12550824107) (lf 12550824107)) (node (lf 2056347) (lf 8560054939110678544396) (lf 2056347) (lf 2056347)) (lf 3350935)) (node (node (lf 2080595979) (lf 1143993478645547024) (lf 2080595979) (lf 2080595979)) (node (lf 1646665) (lf 1080980472626577486) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 6789203541226405904404) (lf 15638241445) (lf 15638241445)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 1144021517400522768) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 1008898681950502940) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412365) (lf 950360688390766642) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 6789149506826970382372) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 107214866481210) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369121227708629008) (lf 7822338308443889827870) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728711) (lf 9002839845076273135624) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 9003074050948594499626) (lf 8523833403) (lf 8523833403))) (node (node (lf 117108257235077) (lf 1135030264486920288) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 927851479636181056) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 8707745985290935238668) (lf 14832804045) (lf 14832804045)) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 9371954874934276915216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7969930299079227113608) (lf 1004379691844468744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 801730904363253796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 7527028270378879615000) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 122606285078542) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 882798996190953514) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110510650499205) (lf 4496818204) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167038635) (lf 1135017065582231580) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556881) (lf 720654014831771656) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852679219) (lf 7674647265562168016932) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837519) (lf 116561319460928) (lf 13892837519) (lf 13892837519)) (node (lf 7852204069) (lf 1134999473396121640) (lf 7852204069) (lf 7852204069)) (node (lf 14564368537) (lf 8707529812508821061644) (lf 14564368537) (lf 14564368537)) (node (lf 2072797) (lf 9002947954557074407474) (lf 2072797) (lf 2072797))) (node (node (lf 10330573011789929414664) (lf 927820693310242832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 1144030862041055296) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 87970862727188) (lf 876647) (lf 876647)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7822338305145354944536) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 122606552743972) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792429645) (lf 936846589766008882) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10403029131) (lf 878304192522305566) (lf 10403029131) (lf 10403029131)) (node (lf 11611234445) (lf 131956428505116) (lf 11611234445) (lf 11611234445)) (node (lf 102762089264516544363790356) (lf 1044923083607834632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980628) (lf 8707628905994274553894) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 79724190736521) (lf 139651063988288) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543145) (lf 1080976072298299436) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 6567779557548658819084) (lf 1827037) (lf 1827037)) (lf 2089201)) (node (node (lf 119309428072601) (lf 8264898028930557345808) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630279) (lf 1080977173957427276) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 878285499884830736) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 900806791724777500) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 1004410480452206634) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167116) (lf 1044942876427747396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000834017446539126980612) (lf 92369916002344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583311) (lf 9371783745845017919518) (lf 16040583311) (lf 16040583311)) (node (lf 680007) (lf 7674611221371986198536) (lf 680007) (lf 680007)) (node (lf 16443580601) (lf 1098971775351783466) (lf 16443580601) (lf 16443580601))) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 16845856939) (lf 7822320309438543102010) (lf 16845856939) (lf 16845856939)) (node (lf 6510321741) (lf 828739301008605196) (lf 6510321741) (lf 6510321741)) (lf 3227913)) (node (node (lf 12550660251) (lf 9371846788543219826704) (lf 12550660251) (lf 12550660251)) (node (lf 57729259970569) (lf 9371954909019137376334) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7231952420594004721684) (lf 16443547845) (lf 16443547845)) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 89620398735384) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 131952938418204) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 1004417078461595704) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452495) (lf 9002758795676143108132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891648401540) (lf 954865386523361338) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 1080977170870419486) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 8707800026287440527368) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 1098976173398310960) (lf 17114816747) (lf 17114816747))) (node (node (lf 954846693886673028) (lf 139654084190334) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341855) (lf 1135017065582231616) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 720657313769357326) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 105014166282383) (lf 711652306021744664) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443753096) (lf 122604673695752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 936838893184614436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 9371720692151699734552) (lf 1368227) (lf 1368227)) (node (lf 130306155323595) (lf 1004417076045676564) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1098971778305130538) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187435657) (lf 113262784528412) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 1008918473160097820) (lf 1417261) (lf 1417261)) (node (lf 8265082710607389065360) (lf 6567707497755597504520) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577880243) (lf 9002812838871671652388) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 123158389325888) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460662915092) (lf 9371864816135868874792) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1777865) (lf 765699906978791436) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902529118) (lf 9002947957855609290808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88520954929301) (lf 1134986279256293392) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681115943859833552900) (lf 138554572243008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 882793497827508244) (lf 1990885) (lf 1990885)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 9371873814539030609944) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132620) (lf 1004403882979688484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824868412175078228012) (lf 855785095008075832) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476787339) (lf 107212987432990) (lf 11476787339) (lf 11476787339)) (node (lf 15906218149) (lf 139654083887132) (lf 15906218149) (lf 15906218149)) (node (lf 121510330671253) (lf 738665108900970504) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089207) (lf 6789203551122010554406) (lf 2089207) (lf 2089207))) (node (node (lf 114909770817679) (lf 1008916280780783688) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362543129) (lf 1080980470344876076) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 8707601870102859120652) (lf 1810587) (lf 1810587)) (lf 1974497)) (node (node (lf 7969822186296669536392) (lf 7822257235954015617040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6912860231) (lf 9298113888429124780108) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 7674611227969055965204) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 878304191582781456) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 1008893184392282140) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532684431) (lf 1062965521945559082) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1071971071261786192) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 1144021519011135528) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635782286) (lf 954849988058808350) (lf 130854635782286) (lf 130854635782286)) (node (lf 974919) (lf 1044909887320358920) (lf 974919) (lf 974919)) (node (lf 15638143161) (lf 9002812842170206535722) (lf 15638143161) (lf 15638143161))) (node (node (lf 1220629) (lf 1008922877850550356) (lf 1220629) (lf 1220629)) (node (lf 2064570) (lf 1080980471284400186) (lf 2064570) (lf 2064570)) (node (lf 8389369941) (lf 6789203536828359393292) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 1279038238836817932) (lf 1080977169930895376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035271) (lf 9298167936022699835476) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 7674701299961603538964) (lf 7047274535) (lf 7047274535)) (lf 3375437))) (node (node (node (lf 79790579942186610048679940) (lf 927848735823216664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 828755251310133384) (lf 131953878056988) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750363153) (lf 1099000918584492112) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107241) (lf 7674611236765148987428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961376916589078724614) (lf 1135014320964337722) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 102266595197074) (lf 9371900839435329765406) (lf 102266595197074) (lf 102266595197074)) (node (lf 2023575) (lf 720654015100207116) (lf 2023575) (lf 2023575)) (node (lf 9372081034555501134010) (lf 1098979471933243440) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 2080579607) (lf 684626310076760080) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 1008918473160097856) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 801728704132038670) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 8191210140627843104910) (lf 954846689523630104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302214667) (lf 1044957718224109576) (lf 5302214667) (lf 5302214667)) (node (lf 16175145191) (lf 1098968479770247204) (lf 16175145191) (lf 16175145191)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 918817891968090136) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886871693) (lf 122607493185586) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 107762877497392) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454313395251101828) (lf 123158389325852) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 954876376337989660) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 738678308946083848) (lf 696403) (lf 696403)) (node (lf 8389566579) (lf 9002839860469435924516) (lf 8389566579) (lf 8389566579))) (node (node (lf 44533509398543) (lf 16107724864) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228276263) (lf 9371900844932887904296) (lf 4228276263) (lf 4228276263)) (node (lf 1007709) (lf 855771899526365196) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 9003056057440805912656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88520954912905) (lf 7822131135164449013776) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 9371864833728054919240) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1098966279941685268) (lf 1892547) (lf 1892547)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1080987066072563736) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 1098994318561935396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 1062950677867495480) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7453250302387237781643) (lf 954870333990141982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819194023) (lf 1080956280149180446) (lf 12819194023) (lf 12819194023)) (node (lf 8117540287063797563540) (lf 7674584199774221926408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023669) (lf 8560118003799113007142) (lf 2023669) (lf 2023669))) (node (node (lf 114909770817673) (lf 1144024269602144328) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104751532957909018) (lf 1144046258291195948) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 765688905688498188) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 2080612379) (lf 954842291477413904) (lf 2080612379) (lf 2080612379)) (node (lf 13490512007) (lf 9371954907919625748556) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 828743699055116308) (lf 6778560549) (lf 6778560549)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 92363272028188) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 122607894986800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 1099008062188847212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112709673787525) (lf 927848737165393964) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 1144001175226941470) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777875) (lf 9002812823478508863496) (lf 1777875) (lf 1777875)) (node (lf 8389615731) (lf 7674728333653995716650) (lf 8389615731) (lf 8389615731))) (node (node (lf 5704458261) (lf 1135023667417153620) (lf 5704458261) (lf 5704458261)) (node (lf 35738356244511) (lf 9371954898024021098554) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 8707691942095406694412) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 1279072873654419468) (lf 9298113855443775946768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 119310502109321) (lf 1135039062526099552) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047)) (lf 3408207))) (node (node (node (lf 79791760605869320014209028) (lf 1135014318682636312) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 113254932676636) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912858316945) (lf 720652915320127496) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 828752495148138532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956871) (lf 112161125400640) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376418857106) (lf 1135039058096914462) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385289) (lf 720657313635139596) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756252) (lf 1099008059235991600) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10671562903) (lf 1080947483116503056) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028280) (lf 954876376337989696) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 936836692953399310) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 123705863954585) (lf 1143997876691763224) (lf 123705863954585) (lf 123705863954585)) (node (lf 15772278987) (lf 950352989259120652) (lf 15772278987) (lf 15772278987)) (node (lf 16175145189) (lf 828753601639153702) (lf 16175145189) (lf 16175145189)) (lf 3473761))))) (node (node (node (node (node (lf 548871) (lf 3195235) (lf 548871) (lf 548871)) (node (lf 1008894837821472912) (lf 9297870665461944008728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162629) (lf 1062972117002059788) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145129) (lf 93469226172458) (lf 16175145129) (lf 16175145129))) (node (node (lf 110511187370119) (lf 107214866432028) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774955) (lf 139646432968732) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556937) (lf 7674476113383164837896) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145169) (lf 6789203550022498926628) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671480971) (lf 116553870213155) (lf 10671480971) (lf 10671480971)) (node (lf 7852154917) (lf 954855485616947240) (lf 7852154917) (lf 7852154917)) (node (lf 15101272277) (lf 6789068428839538032652) (lf 15101272277) (lf 15101272277)) (node (lf 16980599021) (lf 9002866889763781591090) (lf 16980599021) (lf 16980599021))) (node (node (lf 1253401) (lf 79169132396560) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 1008922871206674496) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 738678309751390228) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1134990677303099416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629957) (lf 134155385176180) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 828760198708920370) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 139648916504604) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 131955623100444) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 828750301493657608) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 9002947946860493013028) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389073414974177288) (lf 139646432968739) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 532537) (lf 9372080988917983051816) (lf 532537) (lf 532537)) (node (lf 614427) (lf 1098966279404814348) (lf 614427) (lf 614427)) (lf 9408965512754617893054)) (node (node (lf 119309428007061) (lf 756683906530738192) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412634141899923931268) (lf 9371954905720602493000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 7231862348601457147924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 9372080980121890029592) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967755) (lf 950360687853895722) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 1062953976402378814) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42333143932933) (lf 1144003926154002462) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819161231) (lf 837756396404949022) (lf 12819161231) (lf 12819161231)) (node (lf 729159) (lf 7674593206973476683784) (lf 729159) (lf 729159)) (node (lf 2007273) (lf 882798990016774186) (lf 2007273) (lf 2007273))) (node (node (lf 936836693155217544) (lf 1144026466477916236) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550824091) (lf 131953878106170) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956932425629850) (lf 8707628891700623392780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 3959676955) (lf 7527172381168909221904) (lf 3959676955) (lf 3959676955)) (node (lf 48933703852101) (lf 9298113889528636407886) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 7674647256766074994708) (lf 16443613413) (lf 16443613413)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 107212584484888) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 131952669949980) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523155985) (lf 1004403883919212594) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 7231871364596804927524) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046280383705464964) (lf 900827140340645946) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381414416) (lf 1080976071358775326) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2023635) (lf 7674701293364533772296) (lf 2023635) (lf 2023635)) (node (lf 17114833147) (lf 828760191729549360) (lf 17114833147) (lf 17114833147))) (node (node (lf 83572884127876) (lf 1144037461594194016) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228341791) (lf 954873077803057216) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 9002947933666353479692) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 1135039057157390352) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560226109437932765320) (lf 1004392885984198664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 828752502127525924) (lf 1908841) (lf 1908841)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 1080956279746527256) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 122605076348942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 936842191719497770) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325701) (lf 13086752796) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550758539) (lf 1144024264971190300) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 639585917098639368) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577896691) (lf 8560090981101837107236) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600770206283894702214) (lf 123151745286179) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852204053) (lf 1144006672785080360) (lf 7852204053) (lf 7852204053)) (node (lf 15101272265) (lf 9002677717688710758412) (lf 15101272265) (lf 15101272265)) (node (lf 16980549869) (lf 9003074055346641010738) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330573028832560988180) (lf 954842291477118992) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 131956428505152) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 801728704534691860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 1080976070956122136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 950357388916310052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1044932980823097394) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 86865713848350) (lf 11476770955) (lf 11476770955)) (node (lf 15906218155) (lf 1135030259721961500) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400632852) (lf 1062937482117349384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 828753594659766310) (lf 2023543) (lf 2023543))) (node (node (lf 88520417992845) (lf 918844288233209928) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362543129) (lf 9371864818334892130348) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 6789140486433576091660) (lf 1810643) (lf 1810643)) (lf 2089185)) (node (node (lf 6789122479188201341064) (lf 7527046280379342618640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5302198343) (lf 9371873843126332932172) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 765693303735009300) (lf 7047258181) (lf 7047258181)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 107212047613968) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 918821190502694940) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532717255) (lf 950373881993625642) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368015970476) (lf 1062957274937262148) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000834017453136398098442) (lf 131954482937896) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 104465014505614) (lf 900806791725056030) (lf 104465014505614) (lf 104465014505614)) (node (lf 974931) (lf 8707628889501600137224) (lf 974931) (lf 974931)) (node (lf 1908953) (lf 6789203553321033809962) (lf 1908953) (lf 1908953))) (node (node (lf 12013723795) (lf 131955221356622) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 7822338323837052616762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 936825693676109836) (lf 8389402717) (lf 8389402717)) (lf 3293449)) (node (node (lf 12550627475) (lf 8265060158517142978576) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874249) (lf 1144046260572897358) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 7674674278363839266836) (lf 16443547813) (lf 16443547813)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 107212584779800) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 102258876825628) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750395977) (lf 1098994319904112696) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 765702099828031524) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 954870335869190202) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 9371873817837565493278) (lf 483379) (lf 483379)) (node (lf 1826967) (lf 8781587002582412951560) (lf 1826967) (lf 1826967)) (node (lf 17114816699) (lf 936849882931986480) (lf 17114816699) (lf 17114816699))) (node (node (lf 116558232961156) (lf 139654084452478) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 1144024264971190336) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 738678309348737038) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 105014032031887) (lf 756688302966538264) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663051) (lf 1004403881100640264) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 1044925284241702948) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 837753097870065688) (lf 1400995) (lf 1400995)) (node (lf 114912724082829) (lf 122606553661476) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 97867272699952) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261177481) (lf 116559171977244) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 131955086163996) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966672) (lf 6789068426640514777096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846315699) (lf 7674674287159932289060) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898509) (lf 16106651683) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825623079) (lf 1080977171541508136) (lf 3825623079) (lf 3825623079)) (node (lf 14564270233) (lf 87970325856268) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902398014) (lf 9003074058645175894072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462613) (lf 1143993478645252112) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747322053) (lf 139654083887168) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 936836693356052500) (lf 1876163) (lf 1876163)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 1080980469002698776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 950373881590972452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 882806692772347960) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 900827138461597726) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 1144052852273938460) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 6567779555349635563528) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023655) (lf 8560090982201348735014) (lf 2023655) (lf 2023655))) (node (node (lf 88520417976457) (lf 131954818703432) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416524441) (lf 9371900847131911159852) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 9002749775282748817420) (lf 1827019) (lf 1827019)) (lf 139654890127584)) (node (node (lf 7969822190145161576584) (lf 900799095143661584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302181895) (lf 9371900864724097204300) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 8707628896098669903892) (lf 7315693605) (lf 7315693605)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 89619861864464) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 131951998779420) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 1062972119015325738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 1098992669026058320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112709673787531) (lf 918828887084204067) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635749518) (lf 1008893184392560670) (lf 130854635749518) (lf 130854635749518)) (node (lf 581655) (lf 6789203534629336137736) (lf 581655) (lf 581655)) (node (lf 1108019664322756792) (lf 7674674290458467172394) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1946329107) (lf 131955623100451) (lf 1946329107) (lf 1946329107)) (node (lf 2064556) (lf 9298113878533520130106) (lf 2064556) (lf 2064556)) (node (lf 6241820701) (lf 7674647252368028483596) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 10478164980977407000588) (lf 9371873810140984098832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147913) (lf 9371954912317672259668) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 9002893894868871446548) (lf 7449927719) (lf 7449927719)) (lf 3391821))) (node (node (node (lf 79791760605864921497911300) (lf 954870333587488792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 1144016568389681180) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858317001) (lf 1062977070374420584) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194349) (lf 8707628904894762926116) (lf 16175194349) (lf 16175194349))) (node (node (lf 87420906365067) (lf 1144021520219095098) (lf 87420906365067) (lf 87420906365067)) (node (lf 133053390676130) (lf 1080987066475216926) (lf 133053390676130) (lf 133053390676130)) (node (lf 9076798002143725928598) (lf 639588116121894924) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072701) (lf 1062957271447273520) (lf 2072701) (lf 2072701))) (node (node (lf 204823) (lf 684626312492679184) (lf 204823) (lf 204823)) (node (lf 139650796044446) (lf 131955086164032) (lf 139650796044446) (lf 139650796044446)) (node (lf 1827023) (lf 828750301896310798) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 8191210140627843072142) (lf 1008889885857382424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893214411) (lf 1004380791624548364) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 765703206855852070) (lf 132506789404873) (lf 132506789404873)) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 927825091357048856) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724033677) (lf 122607895838776) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 114359947362352) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793297612932) (lf 16107462684) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 1008919572671741980) (lf 59926403964965) (lf 59926403964965)) (node (lf 1745107) (lf 747685508200841224) (lf 1745107) (lf 1745107)) (node (lf 7852679253) (lf 7674701308757696561188) (lf 7852679253) (lf 7852679253))) (node (node (lf 26939175837705) (lf 138546787123235) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544570687510) (lf 1080987067146305576) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761883) (lf 882793497290637324) (lf 761883) (lf 761883)) (lf 17114816759)) (node (node (lf 101715631349909) (lf 8264852992934283558928) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111478853765) (lf 1080977173688991816) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 6272631656766815633428) (lf 1990891) (lf 1990891)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 9298167903037351002136) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 1099000915631702052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1071957877122252856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 1008913529518686238) (lf 1155085) (lf 1155085)) (node (lf 11476983951) (lf 9297915704756752678942) (lf 11476983951) (lf 11476983951)) (node (lf 9003002018649834406036) (lf 8560027915313891016712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 9002839861568947552294) (lf 16577896633) (lf 16577896633))) (node (node (lf 720655664502898824) (lf 927853686511222860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819325107) (lf 900822184887844922) (lf 12819325107) (lf 12819325107)) (node (lf 1728667) (lf 6567806579146423091212) (lf 1728667) (lf 1728667)) (lf 3252619)) (node (node (lf 1946378259) (lf 1008885487811166224) (lf 1946378259) (lf 1946378259)) (node (lf 15503843527) (lf 1135039061183922252) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 936830091722620948) (lf 15906709733) (lf 15906709733)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 131954482741264) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 900812289282998300) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 116011630624816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 6272640672762163413028) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552868493) (lf 131954482970668) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416572945) (lf 1080973872335487006) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777863) (lf 7010591485112017682440) (lf 1777863) (lf 1777863)) (node (lf 8389615675) (lf 8707746001783609655338) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329093) (lf 1144030866671910996) (lf 1946329093) (lf 1946329093)) (node (lf 69823350956091) (lf 1135039059975962682) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 9002839847275296391180) (lf 15101305045) (lf 15101305045)) (lf 3457297)) (node (node (lf 1302559) (lf 9371900831738748370960) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 1144046261780856928) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 747687708834709540) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 84122371432583) (lf 1144003925751349272) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 116553870213148) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085573321) (lf 6272523563778688778248) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194321) (lf 936838887815643172) (lf 16175194321) (lf 16175194321))) (node (node (lf 113809185431687) (lf 112155286855744) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825623077) (lf 1144046257351671838) (lf 3825623077) (lf 3825623077)) (node (lf 5973385241) (lf 6051198665889813790732) (lf 5973385241) (lf 5973385241)) (node (lf 1711436586065690716) (lf 7231952437086679138354) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10268893319) (lf 9371630615761105649680) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047669808) (lf 1008919572671742016) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1044923084010487822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 123705863954577) (lf 711652308303462424) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893197963) (lf 1004396184787566604) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 882796797167697958) (lf 132506789388457) (lf 132506789388457)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p26422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33a41088739814e103439c46538442334c10982250446172c0238ced11ae194a110c82119b2236410882210676084c7b248d98472084414a82ab199a2364670826304e2331c67585d505660ad46438ced014e184c2d58f8b050523664108cd90422088419d88d919e20c3c7c448d99042336410882210676084c34982f69043084417782208e7318cc40c87390f260a0a3a2c74510410bee415878c8423083c66682ab0422336410782fb1999202615586528443334c109822110120a5411282230b96011c67688d7854e321a404c221042620242e582b50449202611082b719e2194c1558ccd0e7633b42d9875719d21e3c3cac2b3190d1e3e053840d1ece0a123abc213009e174411447438b660e1401a840d072a1a8c31a465399da334c1098b03044a088c67485c5008e33ac6438433081a2cb432988d70e7f0b2c344473b99da334c10986110c2633bc66682ab1606088c6748047190e10cc162840d0ca50ade67682130b9e08941148027008e013c0258c8719d2326439d8613056d1cee67685b5081a0e14319881d103e1cfc3a187cd0eae0e540b080d1014e0ade1558ccc8443334c11c8f6919b208846708f9d1f36333414a82b70f261ce43ce82f1864e0b8a110c22105560bc22f3c8190c650bc61108f6f04e233ac1318cc70baa3da466c8239199a0adc17887950e761e3c11780070bce33b42d58f9e8bcf0ad4110cf6f04e233ac1318cc70baa3da466c8cd30426179c0078011004e011c02782210096321c6748c99070a16bc1848cf111b233347c38f6d05e21e5c202840d0e7e33b4404870f0b1e183c32848d99f4233a46438ced0866103446c45e79ede09c46758263198e17547b48cd9042608ac2c985a90b9617442e78ced19d233c41c2868d1f3e33342f380af19cd179e109822b0ba233a42e58ced19a6321c219840d0bce194a7cfcf8f0c261e6c406c58f0e8a20327b7ccd304260a547cf8f6f19993e7e14a8263198e3da466c82131f3e3e8c115859319cd3e8e7cf829504c6331c7b48cd919a6084c0238c87054e33b47d0c61d19cf0a4c1a0831d19cd3e7e14a8cd30426003c057822b190e172c1538cec9f37084c180830319323e6c6784f9d84260c041818c9919e20aac7cdc04b0b9e08aa7ccc3e71f2f0e2403284550bba0f0a7cac34519993e3e30982809ed33da464c821300963e3c11585951e413e3e7b48c990472084c1558ccd1f1e33841318271198e33ac15b85d51e421e543cb868b0d261cec39f8cf10f1e20242d6822f000e163c30982b519d93e3e7c782ab199a0a5411c8cd305660cfc6438ce7014e0de413f8f938f261ce43ce82e29f23186430d8546856f0a5415b8cd29f1f3da47c4cc99029a084c17a4f858f1a20ac3ce4f699ed2333415582fb84263e142c98595068a0bec00e82929f0b084c115800f00220d1417d859f05253dee1a28f7a9ed3334c1098f891ed23dbe14c829b190e33b402385cb04553da67c48f8519e20c3c670827119d608e466982131ede16542e585d104423da417c8ced19d2101400e8613081a0a04643879301ce1ce47c6c1110f3a0b927b7cf8519e216b4109822b0022009c023804f05f2321c674859f070a3db4202840d1ede33b27c4c239052a3e24670826304e2331c67585d5056a33b430985ab05023e2e3c98739101e17aa15bcf870502321c30982b719d93e2614a8239061e33c415982b5190e33b40538613050a1e4c39c880f10323e241338ceb0b5618cc202840d19d23dfc1e285f09f130c94363827a9f0f029c14c827e9f0b084c34985cf0456004417c4f838f1e3e0641687949eff0e1c02785d1074d3df61c3804f0ba20ea27bdc61d05253de628584c0887320ac3c94433887214c42194f7787f610d27bac63501a2207c7b9c7f50ead3dc641387cc9607084c02785d1044d236e413878691b32364180830519c232f4115822519a609c413188d719d5179e2f388d90456172c16286891659235e66385e7048e2c0c46b88d911b600440138047009e08840258c870ca633a464c85af1eda33341628b2d0d1218747b7c70b0ca13db605387530e721e4c13f82ef06760bd466c47538ea61f24068816107293dae39f88090b1d3da62d485cb19da184c1408f678c661e4c41588189ecb0bd417b80110b2a08aa4d7c5d30bd5194e6438c91028204544d7464f8c9e164c3294f63841e01641174f61907e1dda7afc0550baa08ba65fc247047632fa72fc5771e913186106820b041e397a62fcc6118be13da7aec6f30de2169a7adcf3903f20fb60e5802487cf0fb426f83e68c430e1c25c85cd0755187e310861f0a8d3d6628b81b69eaf1fe42f9c8330fc517c62f9858b0be13d560e580bc9ea71dbc7a8c8330ff13d3e1f884109e9b0ffc22f44d389b2134c38b4f4b850e0b527a4c3b908b93d1e1fb842e9e8b0dbc50b4f43998233441258cd49e831ddc41f87649e7f1c5c79ec77f1002211a0dcc1c3067906be0dc84e3035d02e61a580b905253cee30986309e7306040e481f89e6f15cc0de8f2a9e6b07340f94f33864e0d6c177831e9e6313c42708f2f81320fa2796c2ef06253cae1b08f269e5315b427d854b0b053c9e0bc81e29e4b153423984108aff140c2bf4f23815a02c42a34f21829a0be265dc20b0435321665d8033005a321265dcd31005232ea78fc04501c9) (q (ReplayFast.packedGroup 6 0x11d42c050118ace12fa807c6db1fbf0c9c7da4fb98aa23ee23ffc10104111dde3de87c3107e20043bb87ff1fbe078a46cc49f11b140367dc81751006078c3c0c7c70f01402e2b0848d0b111ec641487b0a01315442818fb9031e401e3fd876990521da2802c6b70d66169a801cf3d1f79400641988310dfd3ffe3de87c3107e20043bb87ff03c6147c2c14cd399a6078a7dac3631f6a3f027fec57b06de3cd27f4c5710aa23fa20dcc35f0dca15c417786b103721edc41988410e2d3fee2bd8bf186de2fc27e8cfd10eed1bae37686eb0b4d3fe625186eb0d313de624f8f789fef20fc3bb8f369feb15e437783730e4d3fce24f8565097d3fc624f84be89770e5c25d4fef893e12ea7f6c8010ffd3fae0a682f49fd3140c7e485829fcf05dc0c74fe5838607627f1cce10ecd321e0de8175190e078a7a0cf41031d3f860c180a3877a13da050c0a1001a028a7efc4cb0b053f7635386ab0cd719ac33785a69fb7056c677c49d19dd3f6636f86fc9faf15b479487f7107e1ddc7934fd58a3206ca7e9c32b063d33c62b88cf09fa320fc3fb4cf18b061fdc41f8777107a33c27b6c5711ed93f3e0e580f703e13f3617781b89ea313fc24e8f508f671f1c3d94fcb9e523f261be87ff10021f0a7dfc54b1f7d3f1e3fb8fc5907e20f27e1c6db1f8315c435883630e2d3efe0ae8f7a9f7b15c4358836d0e2d3eee28f86fc9f3b3e743b94fb98a06160a7dbc7171f6b20f441f87bd06f93ece1b285731edb153c6638f6d1062132441987f90b053ec60e386df0ae605e41778367067a1edc419877903c53ebe35883631ed93eb61dc83ea9f5720cc4184fa98ae60d740e381e29f4f20d43f284ae9f4b1f9c7cec80110721bf27cdc0c300de31f27cac6fd19d63ca23f2c8290fc93dee24e84fb095e3d5c7944f6d8ae21b6c6638717106220cc4204f51895e063c790c7e310661d9a678c1e309b21c5a677c4af0fca20a43b881d899db1bf42c18ceb9ea220c2674c49f0d56187c2d34ce78d361bf23bfc8010efd3386419876e99b30d8479b8cd386fa33363bb883f0f79331e36d86fc993306f479b8c8783b22fce3bb883f0ed92fc60be8f34843700ec10d47938aca0e5c25e478d80ee1e3441587488f0b178c2f084f68e0f08542f18ce68c43011407540098c4233840048cd9042232f418386cb19e118860048cd904220bfc65e460f85721c1a004c0091ef5088630e80af05620a4a076c2210f0900267ca833b06920d1c6698211197a0a5c0048ce1049e082c5f88bf306160c3464c8cf11f3603b410d878310561e4c7c38f8f0502321c676860f083a0ae438785c70ca103b61088cbd17e22fcc31040e981d2003c07646218b7a16dc6748ced009a10643104c918d2a13da46cc55f097d1f3e28a860b0dad1c1e02280eb0e0e0d5a20dc5471e46106c075442d8fea1f3a20ec41d085a151a3c3c14d008a059a36ac5d50bdd1a2e3098634834f0ef40124069870a12a41c9400999a6084465e80090476331c11c821904a633ac2ed823700ce01a400c8bf117e61b5417c400999a608641088cbd04163db47bd833b1f4e333414b81a71f4a08dc1358f9d069233ac3c385a30d160bcc3498cf119221e0c4158793100a3e2400480a911b233ba648c211197a082c5f88bf304360c44013803b006632640128ce9190e3c8c25a816e8f0f084465e82970432082c7908787193233bc01b82cb043632443c180a910561e4c13f4fa5842232f42cd85df0bb633bc67585b10f0d069e5f88bf3001a006403480671f4a1a5434984f7034e33c27d3c3451ef51e1e10c8211197a082c14b861505021e5c4138787043600dc7908c989f4b086400c82f89f4702a47c441a7842232f41888c99034e059a004c6150ba600227bdc219042232f417b82f50d260534678831119313db66698219042232f41058bf117e63db441587831ef63e7410d8027007600dc0198ce91932321c1c3814d02ce05bc0d38197096a3e842ca86970d2a3c8c27b8025077a0e9c20d8547068e0bd27d0c2191e413e761088cbd0b763e746784f7b8432084465e829505460a5c1528c87199a33b40578f7a9f3b084465e85b10d9a33aa7cdc211197a009c01d803719d2326425c814d02dd3e2e052811501953db66638cd30432084465e8f6d05ea3e6c1088cbd0676082c7ca87930f1a0a0413f858d000a08ba7b6c79319a608641088cbd029a32647b68f8b05ee1a4c1888cf09f17084465e8f8b1f370a5c7ca4f8b8676084465e820b05023e527b6c211197a1e4c3c68cc719a6082c2c6822f000a01646488f6d06763e547c4c20b052e09fa7b6cf6d19da3dbe38583549edb184c3088ccd058a33ba7b4c50909ed1b5634a86d509ed3d9602684b902dd339e0348236965b013431048d985963242004c2830012163a409c8271025235e0e881cf00492086413881c8e0f1c443838f2290130e142dc84a90729109e109804b0455106621384190a8d1d1e0c887470ed51e5603284f687570e1c1d5473b80d213da39cc5d90c19194e10980470566088a15bc613041e1ce2110c82d0f3d08461108653052a084467882b5056d084611082130f2a08a40258c99008e321c0138653052a1d5c6748385042216e415582b5199a33b439d80a7081a0a0c21c87528f2b194c3ca8653052a08842e58809199a33b439d85a90eae) (ReplayFast.packedGroup 6 0x424a256c4ad0be642e63fc8580a16f060401250b58db61c5a859c54308bd42c682886fca01340241f450af879a38da856c5cd074d42ae32a83f708ad03b665d80ed05d542a61f8843ca14f149c21e50a58b6232ea7abc5811eae12ba851c18102a53c863658ff08fe3156c0ad8f43071e3c823a0c7410fe142862e183a6a13f15747ec50958262022c41340eb815e03aa80ed01d0321424602785d1045540763b487fb0b0d40661f8843aa027154484d500989e21b5a7ffc40f0a4a1bfa7f0cfef009a0e9a005c00b0199063e0ac832b031d3f6e1fb84589e433c842564fa7882a151a7cfc52703b1002e00587549f2b0ee41f14f8f866242427c3c03f008612f202fc05f09ed3dee1d08fee9ebf14cc7f74f5b82aa1302674c3bb0b4d32fe02584c08ea71a9c6744385870a1d4a643c56f212920fe2868fa69067083c7cf478f8b6a1e3a416c54f1f2915b62b69008905715b47ff45738ae6321a414c5571fb51dde2b68776904f15ec7ad48258a963dea411c55d20310ade15082b6903715dc80e48178ada404a10dc5bd0435202e2bd8fe0900f091465f4805849a3d7a400c20f1f0d1f1e1078f8e83cb15cc0f245878ada161a117c20d045d0a0e107828284ff083c13f4285841e0a12140c20f05010e461c2839087270e141c94395870a0e5221ec56f087912be24e84ae8957127425544b1893a12c22c2c56d0b091c5e2b8871683c315cc0f041e78ae6079a38cc5710e311c562b887148e3b15c438e44438ade110a220c56f088110ee2b7843a887f15bc21f47b98f8e1ee23d5c7c70f551d8640087608ee720043b9400b904e002a3a6c8270e991fbe41687ee8f9720b43e547f5905a206a3ecc8250fb11cf6414873c8f5320a43d447ed90661fb23ebc8330fad14ae41f852a8f6b20fc3da47bb8f76208a3f9c7bb102d1f463dd87d08e9f1fd43a7458f905620142c747f19016163a3f7c8070b1d14ae3f8852a8fdb1fcc29544db8fde136a39ec7ed09b5002e39e800aa13b05e40f1c57303c5426e28185818ada160225dc5090aca12ea38dc5710e353cae2b98f2aa01715d48055071890241c27f5c2191fd5202601c88089e9b15dc7a6422b842608aa114c21304510ea61c383a88d33128c34c40b9842e02e20a9c4a502a508961098224844f084c11342238426088a11bc215046d16262ba85888987127c26144bd893e12f2260c49f0981100e1c58402874b0e1c1d243a7870e0e9a22cc57708b10f0e1c483c28527085c149445b8aee116a22bc57708ad11762bb845c88bf15dc22f47278af21c9a65ec21119790bf610c82fc85f3086417c42f584320bd217bc21905ed07de2bd81f683e315ec0f84f358af63cd20f9c57b03e507d62bd81f49ff31ae47fc4221842e088279cc57b1e7142660bd81b083f315ec0fc5097877613da84ac1e10a4e10f2849c3b909060faa848c1770aff140c2b68191200e15fa847c3f708691d1e3a38802a11b20840124fcf89160f927d3c1b3036e058c81c48218af63f3a1ebc3d709ed1f8e3518fa68b0705842c147cd90421f322c1c4fb0aba15b42c187f910661f8c24e86a3095d422e2ae8fe499df1a8c6775089837a400a7d3c49d0aba3e9a843c7db107142160de81d8a1071b6c2ae86fc99db15b46764fa78dfa05847d34fb98ada3ee2840c0f701f6009283fc6651fe933be2ae8ceea0fb05f4812507b8ada160a418c83310621bf283cc57302ea078a83bc55702b63f9280ac21320291f4e0aa8ff08edf401c0c5476b906605543b78fe487a31dac1e887c70fa541d64018fe50eeb1f1c3ba5073837a3c9a838c6671e9120f641f8571107a1c5a837c7f7107e20f4834c6e50ae20da4834506d8aa21b940e1836b19e333c4835c4cb09923cfa834c6b10e2d419e37283691f9941960fd906382fa15ec080814503e201fc04481c907d93d262bd8f48a0c303740124f49821a3d22256c49d0959417e0ad8f50a08315cc820475d83261d72808c50b202141760b081d899df0584677474180161fd43a0505b865a0dfa82cc551037a40362b9900ca0af05d40c744bf893e159c25f505586ca0df2829c095092205127fbcff70fed3c9e2b9836d1e4d1f9e27981b08fb720043f347638f8e1d8a0c9c83f0fb5062e0c984cb03152fc62ba81fd17e14146294851d03b1413e0c7904d8ed21f02808c49f20211d7e23685510ada0fc4815875d0ebe20fc41287db0ffa10f42638580a097132c26483208977127c25d502b8186119c0944793893e1e4a808c6a920213d0e27f902a84c33acc1308f42a0930b7c1c04cd38ae6334a666c37d199a3ea2823c55d02b240647f1818e9e7f15c479f4fb78ae23eda822c1c32031410e1fb8546a05315b42a786db20513cfe79f81e2a083078c666837ea07f05540ec503d90661dbc0ec503b812a3d6281cc08900fe00923d7c7af0f6f20cc3db5037893a0e3c25547ad907e1eb23f5c83f0fd6136a81ac6b90d76169a176c2ed063d40ce2948fbc897f143425f47c58f8e1f123efc8250fbd40c6320848f086940be792852703b540b60378190a057056c0c750038ae60db480150298e2e3f1c2c1502786b60df2812c57b06e63cd2811c4a30a8d408623a806f0011407e7918024a03b121422e501b8db63ef280cc15903b1405e037818ca02b171411250038db6400c79350138a02))) (q (q (ReplayFast.packedGroup 6 0x16411751cba3961e0a33ac5d90aee15e430b86750ce5175e2eb822ea3f718ec2d351f78b0a161c28d91f6a3f31fdc8a751f7898e10f28a7c4fb229d47d62f68f858fe61e42170cf8505c100b60168cbaa363174c8d851ef814e47ba8d8c5b1236247ce0198cbaa3e30f6c7bf51ef8c2a47b61728f859f020a0a2c6c0590baa0b947c2822e8b17162c2c68632a3d71f443a851e9814e0a0a3d7c32b0f5d479e1d784690879479634982f89e0347946e78e97060a3c028eac03d025a47528f1d1e3173611a45d651e5a3ca371c1858e8ca3cb0bfc1808da8a3c711942378b9ea1cb185c32646618a16159c87243bf8cc20efc22b51e18aca0fdc23d863d074210ba1efc3df0b86010c1d450098a2a4022852c2951b7e376415a82b91b52342c01982532149477e28084690b0102ce0a580b30049472628091c89dd714042c34eb7890a1a22422c845108e1f7c7f6843b098e160266dc50d011205940d84cc18aa232d67e4907a9967180c36b425984b2094c123825f1965096665a82590482330265aceeb1969330e66d82590482330a66dceb7047e336a04fc03f013d342601b803b006634227abc4fb1ead45b63b188029e0b13ec8b647e98b9e08923d5c76719c2075218ac7e90f560c52754ce791d520a6c7424eeb849a39826e5cdcb1e0a3bac14b8e909e0b0a6c14f8e7a9d8700740b74dcb9da63b0c1528e709b8b3fbc0b74da39b8a372c74a830f1b45372e186830b1b9537167828dc506223a1a6a5d1df1a5a0a5c6a551df853a0a6473d51dd9a7e3b0c1518e7083bb01140b741d583aa147c0ee51db8a3616028ecc54d0b01475e02491d581560392817c7f90fae33842a8902ea3a70a1c11551d18096130a8b8c53522e213028e7c04b009e12f28e6d15720f5472e21c8280a393153c2c051c79fde3fc402681669e7b0db479e9072a38b124430483eaa3873ce48e181f9104e150c1e08458a38713cc0c1845907fe00928e0c45d08b613cc2a181f88f2714243c9461b8c36100a8dfcca3079a38728dec045009212f2840d1a7210146ee2df8278a37308c41675081a1020fb68d381f703ea060c1f651b781f203f4012408b8116020401251b58a0641ea8d9c59505ed46c62f687f30f1542e63eb90b8a35f07340fa51ad89c613cc1f451ab878203fc22c51a98d6240a28d3c1c9030207ca8d2c6a31049468e3368390a34312440a350a38392428a8cfc1750ad946763a78814a33705dc2b65199889a125a8cbc03d01c94656232919387e210fa85bc183216d46460618cfca31f056c27f81bd1e81463683387b7108241a28c5c10103ed417e2ab817720bd4626061855b03b53d460ae8f50a30f100c2a34fa59f4a12ba376c6ed0e4d46166a9829d1d99460e31786fea3030a5c1518d48a2ff05240c2517d809645ee2e7822a9e8305d47a09078875701341d551798a3a41ea1f0c553095d0f561f083d509ed45de358883d907a16028bad087198d3d462aa8f50a2e70a342d347b38f6621228b8c4e303e51ebe0bb82ef06d21ac483387af063d3e067c0879e99eb33d4646811f1ae542162a89084a2df0d840bc882b06f9411e19590468adb05642b64f478c823d1a41ec83d0fed45b67e8914e82e315a4320842e82d705c4008816aa2d7056c2b651699ec241ca8b3c7fd0881459628a860507c53d460bb86a31ea1456e2ab915b1e51458e2478140a2c3043422f515f8db61f8a8aec22d05ad456e3fc8ce121093d461958f509f1f11cc7c751599e52455e81987f6a2ab0e2c2a3515380d60f9a8a8c0710255453e2a585809e7b3cf438d514da21243c28a5c6a31fb1452627a81f8a28f0d9c0e387f71ec242728a2c1c706d61b946785143808e08aa8a0c6170b4d43be07890ef087d44fe07881e09f1f01b47c7466d8fa21e2a334c66d0cd2169a89ec5c9074d44ee0de81e2a2730f0c27b51378eda3d840c990f7a1ee078289ac17903c11ee619e87b910752ca6594873106ad44ce1fd8436a26342147a9907aa25f0fa425c86d6a25b3fb483d4d7d81e235f2895c0ab01c544a63778726a24f118427883eaa24b0ee422b5123904220fa890c7f9216333847d590b0a23f024c13e511d9fda161288dc08502fe440288cc3f10a55445e3598698874b01241d2511589ea06ca889c543086944461d79018a21f152c27d846f071e12b2886c1f92217041c0858024a17711ec1fb90ba9e8f11ec7a345e78b1e179a40dc667103544267e88580a20f0cdc04981aea20b1ac485a51038c06169a880c519066e06d287fc60909220f9c13e804d21fb17441d550fb89ea06da3fec7df0ff943e60be81b6a1ef135c21e50f588ca4062879c38d07d143c61b381c7213943be29381e0a1db01241d350eb8cce115a874cf8704f9439e35a8736a1cb1aa47f750e381de07e2870c60b0c060e9a86fc01902cd43763ef877c8147018405150db8db61c5286cc04501c5435e1fc85a6a1ab149438a50d38a521c5a819cf611f8a40cc79350d18b4e433e1fe865d08ad43360e681f8a19700740b350bf86da42fc7de50c9871a10ca3e9c69b0fa5114e30f84530805431e0bb832b032143161fd8430a1870ebc21e47ef8bd61fbc40850c187f2151a85fc8470efe079a85ec175037a078285dc66708b5424e2a8907b037a1fdc7b081e08be7025c2f94fc79f8e41ea2f9c5150c16) (ReplayFast.packedGroup 6 0x408e2d38f5d204543de1f880f121ed40c62b49030a03f13a40bf901ea5f706f484e52f9809a0f92898c55122614bde8ad8b88a1f7138487d52f5802600840b352f3859609ea978c5210e794bbe2348b80a5db19fc71c52eb9f6e4b4c1be52e9829a4b9e025816e8437013410d52598ba20ea27a0cf4120ae147c92c52e588d2195497052e382aa3f92856c4bd215a3fc2970c3af1dd61fdc0c990f4a5bf44b43e152dd8f7e0e0296dc287059d4b660bc836103cd4b5e28b8165256140fe81f8ff0a5ab04fc0a380ef08c210f2969c7bf19c241427fbcff71e514b467e48586a59f1a6c46c5205848a4812966c7251c8511761dc845c9037041440d52cb8aee0fdc8f083bf1eba151c8d588d6a5931fe4670908481ff03fc77b52c785aa018e03182369d533aa401252c58b92171c7f74fdb82aa42120f0c7e10f020782295c4f109c21824295447d88fa3f6a961c69b0981187604981468173187405c52c18c524a648ef52bfa36e04fa95ec6291aba0a841538ec4a5770e8c2184fa58aaa3e92806c54f20192a660a1814701f2016c0124a8d95522a341c78a98874b107c1d2504182f24102064c55b0192076a03fc07f1dee050a95cc48f08650e861d084c2a56f123c0a15299a5321fe295ac0c103b54ace04b8146a5630e7c7c391bd239e0142888c46322214abe1cb83e6a55b3f2495352ab91ae151a954c3f90522189a953c54f20f5112622484f69fff15647ff513781e20fc489b81daa1e70eb487952a5850e0aea854c46521514a8e1f8929a9ed305fc7b451838ab2460a312c62508054a862338f4ea53f3d742a3529d9ec23caa94dc4670879236628388d8834f0e240d352999f561bea94bc5c90b7e0f8a94ac62b0e814a4e3338688a52318243444fa582ba3e92947c6db0dbe2d2a946c20d00aa1e32945c24506fd40061be8cd30f7e14a4800452b812e0faa266c3f1032614ac2669018a51318fc2e782ba8f731ee47ec52878f0a08da2ccc5910b3148e62d185a1071648e2942c45f0cfe1162941c09904f5468604a91a0a1fb013c87e5281809608a293fc04b24dd49f62bb867287830f0427b4f69877a3da293dc61d052542861ec90a08b3316643265279809605b293bc0f1087949d636f86db16c149ce2ca859f0c9949c6422871aa3b311948ec50ff812e43fa937c5cb045549b63ab83e6a4d7173c11452698aee0ee47b45267850e0b4272fc5d12285120607784811cbd499631c85a6a4c7120434452618c5e0314209525f88ca2e021d5c5c907551bb687286ed0c9949762a3861f0ce2100a92dc47323b1272e23789caa4b3401c8da4fad9f0e06c2287c36306b62b3223fc50f08fe3eb292bc2dd070149561b28cd30a523eda88ac2930b2608aa84cc389094213da77bc0d501b60092754c50d02c642621f0cea907c20a9414b8ee487c33bf414f8ecc862b0c541f04ec79d8e0a9c14c8ede9d8f3bdc1508ec682a705ec0a947e789c2445226fc4df0fcd225e42087b7067901f624e85530fd901ee44b88990049000603d800100f93d360848f4ca4a70dbc8d74e5f8cce397a2c4c1f703ea138c29a858888bb0414338845c8b1b091c2c652478aa247320c7c177031d42fe0bc90be905b1a8c41651e9853247a27abc54b1ead440e2bc924684371734881420b8416086a256c4fb0a9612b2910c5072441456e0b0915a99e31b6c1b28cf09ed3127c7b4443b88d20ebc21d44538a8e02dc229525199de14a43f1524f839a15ec37485690a8d49360e681f0a49707ec0be81b7104240e2924c3f123cd491e25083890a321ad427b5245820a124a921c8df12d54906049860ca47f123c2184fa58d463e9246fc9430c5e237a91ec5070abe3fba91dc48b245148e637a85469b5b026491b48079b46374c17f8dac84b31244914423f84b208fc4038e6b04a2332291bc3870712145c1f45235a35a3d621b5c36b0e2f1c5c26c81e2a467123c0b85231a45e3b641528ec4a45f0a5c14f8ef29e5f145c1c383890c123cba916c47b02e148ae230916502e224c6915846508de24c2915c93f08d224ba0b8c387071605c2914c3870712025428b83e49abb35346ae829b1a8108fe12c8cd51d0208fc7595165870e0e248b250458a1612f2809d0131ea64112782cf0503c5489e0b08557193148966c783071b0d488e480838f12193e562408f94a443157c25e510389720ea2414c5fb22051c0627f88288df71bec28e8700a26b03c489a521f8132182c13e5157a2ae3baa90ed1570b09486e28e8529201930ee587836d157130ae2388b688cbf198c32f85a6900b189c2d3420d841a2012603c4fb23992ffe6158bff053e301a615c29d0552315a5fdcbfb18560a8461d51b1878a46c290cc615050148563a68796a3df15e42ba86070e6d31762e282730082089a136c26d242930b6049820297df0a648f74b2b881a2caa5f3c5df046d09565f78be7185a09545f64be784b6093c5f34bef98ba30d41288bee8a7314e429b865f0c4d485e0cf8202a41b176c11b405d80ba016c16952078af215ec9069203a40e480c56e42b78b6a0ada90ac5db2427017411b52118c260a0a907c05300ed48361b185790af60d6c1b08acca4171b6c67852098a9645128f6c61323d9481e1b68369158d481602a85d6a4070d9c5a5520181520a0a8ffc615050547f62e985ec80b3)) (q (ReplayFast.packedGroup 6 0x1d761f8875d087932160178c84a75316fc32653a78aca0e5c217454186ea043439385410a8a117c27981f8a74b4c947d086970a8d3d6604c8f58a747440c496476f8ede41ea9d0cfc91f714e7e2818fb90ff64e763b4818ea737044c0c65399892e12ec24c40ad815a03929c7c2ff1e1d49b610c8217069d497625182fca25b2c2c16d89c0a24f345c0898ca280bf05fc02f4e6f854239ba80fc17b203d41762bc872124b933661938cd8a0331244302926d047d32662ab905c93bf07ec83e49dd8aa23262135c26b2419276e01585ad079a12a41c989d9a60617ba4dec1ad033613da26ac1931f8a406426a871492f725ec4de49c98d5a1b5a4dac55d0ae5225e372836905de225c834499d813244024bdc9db0e6225ea4c7c4c9225925ee4ee938f13be263c4ec854f133a25ec281907b13571fdc7e28fc2933b27749c789df0db6263c4ec86b11f6a0d8c8148325065a14044d591271391263e39989dd0e5e277c4da899d2112263a9cbc6db20d5434e86085a680b707f4289805b26bd26d639789df0e66277436d90d3136a41ac5f8897aa72b0cd40ac93938d620d8c97550d3a1a61ccc4ee53918dca41aa02dc05b03e5449e28c854f0c1602644ed872d13be44147d788470d363fb43e791270b094e3e39689daa71b153c28192df26f9434e193898f06b61b7c7e687b70f7e409a3dcc6df0f7120ae19b87ce8eef1ef441587771f8a1324869506b865e3ed21b5d06b06d61fda968c3350a064b428a4d1490e4d4e2e67080c8a0830c9c820463d8c7a169a9c4c0d901c200923ffc1f30ffe07e2200c4010c4e151405e48058942128c29d853d100948063099200880f101c1e58390a70f10e43e34c23860a0c246fa4c219846308427b53858c260a129c1c5db26fd4e063228432a6ff1c1c11b806709ed30ae61589be800b1e443cd822f000a0a0a1f2d1d723aa0f929bec32f204d3f9e1978fe6a05b141481640878a2e069c012808707c94dee0be81b7249604cc9bcc1c903e143de0c98f61037a43da07dc17f03f603ec0f850c5812a145c2b283970f26122c96b83e502c6069c06b90c48d170a7c345405780ae01e2073c01f002a039a9bbc54b0a9a154454953758ab615745dd5373a6c24da68b68128a6cf339c46c51eba6ce4da2059c5af079a00048f5839080b706dc0d9805b007e02ca9b8c04126df1714114536d894a127c0b74fad8a1a05947d652b188da411a311c50925610a4e3118292973f11b45cf443f83263f1421f52cf8eda20bc845909f02aa4b3a9b5d0450d59369e12991f29a1334246d38cff007234c26d3c031006a369a74cce7d1d32091c73253699bc6379c12e8dee9b4b36941848e9ca6cf4d9c129824f1c754d9e71082571c314d963c29138a6c71ac4190457382b215ca9b0c54d08e6161288cc56f0a9a44623aec75d20554d1e0a58166a603127c25186aca3b711d48ed50d5820207e40a08f3903063bda21fc441087e135486a41e188da4c043fb934703c14d7e0be81fd03ed4d76008800d05f2166c11b535b8022003c1a282ab0526167c17e53598b6a10341c25357805216ac2069355879a0e429a9d30d171d4d462a8907aa69f235c821533d86ca4cf21bdc32706f541ae0e386e520d6161a99ecfc51ec24cf2980c1931ec24c028a8c2df22a107862c285870a360782823c54f0b09135e23681e589ae1fdc0f24f7b8d56142c7bd450f86c2143a255c4fb095514ae248852a870b00d41c24cf18a9e33c23f8c177208d1e3e27f87f0841f083c3c747538ea612ea5cfc475173d4d361fc8626a6971aa425d534980d64cde30583e8a63b1a4c35652778a9e4c221b5c1c71f8a3d84372836aa1bb05e498e41e581e211b499b85870a3e146c26381e521ba49da0f0c4cb03c14d1e28f858483c303c40f0843ea68b1ad499753438ce24cba877c0f108da4cdc2c283590fee1c9c7b081930caa43ba9a0c32706f9010e1ef80430752173436b533f88da135a99ec1e503ce14a4269533b88ea3baa99cc50122dd4cde236858509ae1fda92ac32724a917e62fc933587760f8a643c5230fd51df623680f10a02205c1d787f70efa064c6435333864e45ba998c655265f0dc4894483199a60df429488310f7d45e62e786ac90570d943de87c310563f147f6917909a54cb63fb8584a65708cc13d53298b8e1ab21d0d17b074208aa993c6f10de620a47ae86b70dad360e36d86fe99f333e408f8d82a64b129425182f8a647140c197916ea6430a3c05e52efa5de2daa198c06d06614c7e7f6877f236a147c83c51cd8a0605d41b686b1239a486c28f8f3ea63b1ac479f531b8a163fca98cc60507cd44768db8140a14f447442343318662064226bc1931ec203c40f381e509ae429a98ac17503cd120e04c931488bb120c22e5317a41a0b5a98ac517235a06d2989c3fb01794556250915496cb26dc2368b64a61b4c345b55311886e10cc1fb8498a61f11d423489baa61b11d44e0530b8a9e331a22dc3f708b54c2667586fe8957152c255530787ee11ec21a530580d606d294fc49f0aee0fdc23d83bf253d410e2bb9042a5ff0e8c25e501d88ea01bc80e50efa5fe43ba981c7cb102143be23690eea60303c487792ff89ae1102892c67108ef0fdc23b9124a3b701bc095477d8efa3d843ef87f723b610f297ecba10f262f2294fd1e1253d) (ReplayFast.packedGroup 6 0x4f7e48283870cc2403c4a853dd920a336444a53db8cc2252a8aac57b039a4552403cda3100e0c041828e9ca6e309cc9b853d989fa33ba9eac08d028d438e0ed81270376438a9e8c5671fdd499631f9264a6d7012c11140398b5a0f3401c51219f72056489051e98b9e4c7288ac2ab068a44526a6c61323d1350608a8c7c9a5f353469782971a814d9695384c9216946ce8d98228a60705f49e750438ad2410a3d9c3690f6529b61ab873114d91ece35887b320d14a7e0ff93aea4b31ccc1ab41a787d60f9c1cd81a6a41f08f47784fd38a8610ba3d9c7b302ee0bbc7e950d186c64d0275fcebf26c1428606193611ea6075282fc04d2141415e0be81fb1ff9405e0be810103e13f8e08692529f0b114c8944f63866a057482b4f478a0a405a799c4f10d66434239dc73b26c92fce197905e8e0306f438041e3837a42145f981e29d7f3d4c8c447ab837a41cc3d587789d6b15a47a34e5f9d7e39941838eb49c9f1a4c7d04e1d8a66189a703ce0104ae377a6b9c6a306523afa65cccd1198a08ec65c4d718f5a3cca68bc0ab1e3d3456197817713b741dc7f18f42830b006c01181852131203e75e82531d5d1eae67091888bdf00fc0b6441b8aca4a7a1e4c01f0046074c8aa43a18ab644da0d2c0c30f5640b209cd0071fcd03a602983cd00ee46742f84079867e0bda024c0490835016603c805905420a6c70382951bc6387472f8d1680f3016414d8e071bc601e402c829b1c42016415086291a2a0a549b54079871a0164150829b1c0e0a5403c83c5079a0f241d08de3009645f468b8ca31c3e04e407480e30846005c00e809b02de06947f744b38a1a3fba1d0c0590536363402c829b1c0e378c03c83c9079a16d402c82a1053618a47278e251a2e328c70f8653027208e413293d51bf210142ea8809085a20542f5407980b20a8414d8e0700f2378c3298d1680d30934034407980b2381c1d0802f047216d4150829b1bc6328c13280791bf217548fa8f6287430164150829b1c0e0a541d085d51bc6345c6fc804704c645ec70c8e25061e0c0c8a18d8d1c2e16547d043a1847216d402c82a10536381c14a83a11bc6345c03c8047194645ec71289db0bde36347c28810874308e41d085b500b23d8c4078811102a1f2c3a78391080a08e402c829b1c0e378c6fc84b304ca04449078ca2901f08e42da85ee874316d48fa4079852a378c68b8d7300824c0a034c5d5079a16d48fa820c80b3016470592591c1a16d47038de10c520a5472783a104de09c465093d11c2201e468a80691ae10e8670a8223044a004402585950742362a02cce071bc218a414a80591c9e3854111804b061e362a034c8111b16011c7c240599c0e378492c8e0d0b6a01641e282390c520a549e88d15008e45ec70a91430b8a38442f888110f9600e46c5880f1942025c04c93d5097605aa01cc03900d149667038de123a30a548484f858f96203a1d0c30905f2382202cce071bc218a414a93d11a2a011c11182951c0e378431493d11a2a011c8bd8e150b66016465082390742109c2e285d11c2238341e691d1101f00bc1e683931f0a129c202816f003a18821d0c2951c0e378431493d11a2a011c02c8ca11b1601e47068f7f24b210a41d04079805608e414a8e071bc218a49e88d15008e45ec70a85b3101e10b43e888150ea235c4705818900f20f34708936b8b8a450a6b8c23904c609c46fb8e110baa31761e685ec901f00ac14a8e071bc218a49e88d15008e45ec70a85b300d20f3470885c5045501667038de10c520a540208c5d1c2216ac9e88d1524de08e41328df70baa17ac40782fb00b235c4981c12d225549be14a80410445381e152829f1c0d01e603c800100a604448958d709c9f0a542e7914327a23452117c5d5045d28b635982f88fd30bec1064711881a12a4516464f9cb20f3472744b3a7ae4f547038d1709660a5414e8de30b96109c6c680310e22193c32887e91c4a167c115801106120be470b47e98b3e1fa48bd86ad0472013c0208607094e38746518e210b5e0f341c991d1a60617c2259cd17053a378c2e5829523a21c3c259859f0ca1474614a85cb084e36349378e2523a2013c70e84a912f603040628a928967109c8bd86ad26d612cc8e753d7852a03a29eac29527a203a468a53d386921a5c17e53d1a7a20a9c1508e06a7a3384c14c8e229a2b345c692829b1a294f3e049916ca0b70b7c82d47c186fa1f043b48fe6a19f1b646734f3f866a15b2268c60507723e5493490cf073a4012267c4d1099e3cfa269c8410ef21b942698fa88cdb19b410551d1809e47429e6c209040a05f4866518f86c20cbc8c753cba16e13da8b6c51922d94f261d7846b088149861f89260a2db0cdc0db5151a2da45429e3c55101820b749b453c586ca41629e1c0c90a52460a9e0c1cd0a8d4efe1cb83e2a09b056419a904d03aa1dc467087690f7e062c0928380a09b048c0908381209a062a9d9c0ef2765075e2ab815b03ad4a862ad80c325414ef60b993b2a777056c2a8850320ea16029dcc5670a8d33c60de8cf0a76f07340be81fb03e54ed60be93b386de43329b4d3690b0944de0de80c308ce44da9d8c69b26154ebe08092528ec31d843e153ad82f63f52218c5430a6a122c1cd80dd08614eae28a83ea80b705f402d53558b9e4a027c2c5af26a908be1178f850bd5)))) (q (q (q (ReplayFast.packedGroup 6 0x8c1438f2d85f20d3a782c155214136961c3838b0aca48fa6bec4671af9368e13892809af311b442f495583f605f44aa4d1582fa40ea4edc55d21161dd441d8fd892ab0dd48c5495383f6462a403c48f01be4e023d3c4890c8a4e9a362c06f0d8a145447c46c5870e0e24035806f266e23e2267c469127a24144b7436988d2224448288a084b3201c6d18303060e369203ec36900fa24b412c807d10de133c48a8513111e152c36288f90a2a3ee43fc8ce11f561e9c39489248f4f0e1c845909f02aa056c34d84c112191b16234901286d30964267807d070e2454437850306d2223c8d4891d124a1e9c33086c4929b1fdc8ec46c5a77624321b3c519002a006c36286070c0a02740db425980fa144c267825910b20d9c45a817d27462454236854b214e41a21b3c91508da0d9c0f248dd8132182c91b46f5a21244ea36fc30b1c4d0966267851300fa09622a5c54b113a15742ab88988ac30e1c49986611271152e2a7894c84b309641c3854b124a19842b08f611f8a1b7c87888b48dbf05f483493a28ac3245423491f91219152e48a854b120248ec47c850108d2158445a854f229915862a786df0ac1152e48a854b122a140412cc8f904b224722a5c4650a9e1b7c2a588b50ac305f49d1836922ed152e8a391d889a7463449644cf80fa0cf2262c1ff20150cf639a891c80fb01f419e835d8e66074e39a896a80fb0cf426984c50a2601f419d8023003e074c39a86f70aea0cec25089430ac2152a0e3c72d129101f636f81c70ade0fc41ae807d0ef23caa1e4c72f12950d7637b8575067616842d1872f0e6a1bd44ad855f07910cf626984c5067a144c1ae84cf0ed725a43968960899f1b941f881c70ade1dac44c8559099d1dae37283f1038e15bc2a984ce86bb0cf44a0833d12c2134c262833d06ba0cec289801f00361dac102810f10ba03c46bc872d06ed1dae247817112ca43c43c088491f861cb44b444d3867a134c46e93df0ed625a48c6889c92a31a8c7d7476b8ed6253e39a88a08ed74f7c0fe85190af605f484c894b0e661cd44b586c30aba3f0c7ea876b1081252e39a896e91bb21e43f6c73510f5152e397923889f307ec98144c5867a22fc1b5c73511850cf628984c509f20cf41b588c50e62230a1b5c513098a13e419e838706d61fb488181731f523d843fb8f290a96252c330872b12b5152e2a8882286d70d7428984c509f20cf41b591450f4e152c2b647ed838e0d742be838712e6198446e433d8fda05e419e47ed929e1fb483788ca929f440c0b9833d127f1cb446147ed8a9e477c2c292b1116e11849148850867b153c36f835d038e334c7d487790f6e3eac19e83031fb113e626284d30a2621a40e384f90a9e1abc94e87f68d5f477c357858489f3134c2628869038e0d741c3887d127e198443b81791e091316269851309f24f7c262872910f913169ef835b098a219c1938cc08d5f21c4230916510f5131643384fb10ee140443884c50dbe005401181c30d5e21cc0b387928d5f119488c87f7208d13e62698513070e1fb42a786af11020d7c4338f6d0d3641a48d4884109f213ec67088771eb63f92357c54f0dbe146435787f70ff23f146708fab0dfa41a434d894f2296257a4a7c38709824b8c45446af8dbe3ca4357876d0f6a0d6c7e6894e8d5f14644a7854f23be15ec0be90990d5e1b7c1c38fe50b0a4ac40aa846112a60d7c4a8495390ca48a449e495182fa3ebc7db869b064a13040d981fb12f5253e80788a88fdb134c3f6897310fa41a44238fed129625362a8854b1045252e28991df12721614230846d0f4e48a44f3493f8f4e21ea3f6c3870cc21fb4398895a8fdb3ca43fb8fc520d21cc44b747a78a2611a4230922b22ca24e22b6c38712b619844b544d38ada1e9a267c35f09a6133c3f649058922459246ec9691fae257a3d3c8dd120a229441188a920d2211c39987a6920b237468a939111d70e1c4af866112e522661c3889891bb237436f88eb272e4e344b448eb830e2254835895e91bb1b7c68a906b115122664b2866112a9208e1c380150046007c00d807b0cc222923d3cfed0ee641dc794889c8adb15b40bb832f13b61cbc46e856d02ee0cbc4ed8729114915b62b6889903860cbc81387bf19c21ca4411895c8adb1ad42bc83870cc2142c84c81730e5e241426088eb0d3615b436f81590f4d15b6195856d12c924160c380150046059a3d3c32f06b63cb417787a70f521ed441a8fbb067923ae1c39221114a23769c6889c912b0e1c00a802302ce4882289c8950a261cbc4a94513912a144c85a48758dd24552289c51310ea4e5c48248bb89fe3e9244ac51310ea24144a6850311ba254c44a893f12a1225646e89530a2621d4482894d0a0622547dc93c50ff21fec45d8ce10ed2253c47586e922aa159c4a593db82b63f9a4a7c51310ea0e1c83b93da91bb1cb44a74513912a144c45d93dd12a623744a6890520e61e044248fc3216b1ccc4a8451391ba25342ba851302fa42641c390b512961af491e50b5a7ba254c482836311ba2534289817d0aea1ccc4a890990d5e42d44208fab0d464f744a9908311294f7e0be9102a7bb2374397894c927f0d8c8d448dd920a22541c584a127ba22ec0be910312a60d8c9ef894b09f63ca48d487f70ff225447e28ce11f8241a429488eb249e24fc064835111b9) (ReplayFast.packedGroup 6 0x1fe44018fc50fae1f1439b86b106c63f0438d905b0dc21b8c32c88d106de181c1988e451e321254797820886631fbc2d785ab081d0c6e0c881711eda1ca44b5419180fa05c447a87310ac105c603e817111e61bdc2cb85a102e219342be84970a26032423681911ca6237c7ad8736832306442be820883231bdc0b8857d27be1cda0b8c51300fa03240b88f6d0a9e11b42ce801b0b0a1fdc3fc87fb03263f143eb876903222404496910507e2498436d84d506b22ca432a828705aa0b44077823724924a6c30388f9098e36b443786c5218d064637b851300fa03240b8854f08da3db42c287f703261fec3b487f90fae3f141c383890662498418d8fa90a0612740bb832f1f1e40b40c888d5127a01ac30384cf8a2a0fa224ec46d06d3153c4d5858486373db4289846d02fa4ecc92491930caa0dbc7e1831a86633f0c4a4431b8b3a006c470893d050e3cbc0f2c23705a105c62a788e9099e1fe467087d71f56221c1c380c3254246240ea852902aa1bf434d84a91ef223ba064c85b10be144c42c80c910a205c4430884f19e21cb4432417188ca0e1c330897b229e1fdc7b08f37109d032603e88550a263db4432885908ca15342c287f70ff23f146708fc310c2213c7e0852901920d44429407b86d201ec0b888610e62217a0b8c36902e2144c42c885103ca0d84432872d109e35e497d8fd1208d079680d88470efe41cc427417190d60da442c838b0942493c0b8884d0a0621841c392a70ff61da40bb8fe7065e05547ec897b1e86213a0b8c86127be2194807885880f701ec1b4833102e215f410241718662144c23681e501e2127445b831b0a02230c0b888c50a9e16043fb8fc50e5a232c7e188b4893b144c0f280f10662301c461431b8a260794078833106d215f424c831b06cf1cb4465431b916a0d8c24e41e58a2621ac18d81e50afa1ad4377854b21dd079618d851308da07941b686ae8637006c1b4801f0662043c60683871af6146400a851b2206426446588c309b6301c1b388b71afe0f34646809d066e35dc18d849c8a370cc40b9893f09b7006c1b4801f021e302c289856f11961ac44618c07116e0ebc28084db0fd61f7c3fb91e70a36205a24ecc070e6222dc462850123510cc643583690a263fec9ef838b0942493c236857d0a9616143fb81931f8a0cc44b989251f8214944b58c0712720dbc8f380ef27990cc69ef846d0afa152c2c287f91f56146419888a9093a160c4af449d870e15947f790cf22a90cc6236857d0a9616143fc8fab0fee3f1428c83870db60cc47e0890d0aca4ec47f7433188da13ec36d857d0a9616143fb8fc51f824944447420182aa4c1203dc51308da01ec806887704020e2c250886b249e21f48a787f71f8a0cc444086db1f8221ba198cf6d10f50806289846d201a21dc8a787f71ec2219c434818d837a44d203dc18d0a26403443582010a0611b42be854b0b021fec3b487f70ade0054011801f003605dc198807b1122228424e83af1eda1fac35888a8866305dc281833102b624cc816832f12190cc60bb8f471fce23e20c6c5030a2611b42be838707121454603854b201a16043fd876911421df40bb8331031a4d24467477d980e056c4ad420186d215f4289854b201a080460388c30a0611b42be854b0b021fdc7b08175227e06f445042018a0611b42c087f71ec2005401181690afa080400d809b12ba05d489f877d037a22424aec8b7110622f4037895c90d701f4479836900fa301c473886b110d133e23683872562133a603c48922c921ae42a886b11c925760ad8c9290d7154440b87f71f8a1cb439888f71f8623d22b0c07d11e5133e8a788f50cc223ba21dcf9f08750da61b4807d11ca0da403e888706d201f4267886b065e05dc806916b11dd133e1b4857d00fa144c91d88e70a0211a4443854b11ca16043fb8f611f8a3cdc45693df11ee3f0c47a923311e50da67dd857d0a26152c4ae84cf06d222a41b686b10ac21b6c41e85011f4915862be854b180e208a267c95d0afa152c7dd8513099e15840de88eb1fae1abe1b0892c8ac306f41b69247206647347eb85010fee1abc91d8560899f25747dd8513037a15f42a59089099e16143fb8f611e5624b24aecfbb12ba232c45a86b106c6404c91d88b70a0240a4462923311853eee4ae872d1f76230a809c88310d240340bb832f22d622f2806c387002a008c0b38fd98aca41127ddc72d114215f42a585130e521cb47dd85850fee3d8479b891c9e5b0a1c1b886ef0b46008c7964fbb86d211a448e81bd126e0d847dd923b10f53eee82c900d114925764ae93ae9f4b2244281923b10cd257628981fb12ba3e9437791550aca24742be854b11423f643fd876910f6140c9ed895a9f4b25742be838b0942493c39b4da58a0604e24aecf6d091e0e1c0fd857d0a960e2c250924f0a262574496888f10de249436d8fd90ff233847d586ff0c524ae421780bf0aca07540ad890c92bb3db41c381fb0afa152c1c584a1249e144c7d292b91b4a18a47dd8fd90ff21fec6708fab0ed225746c186ff11020564828495d90fa257428193da9fb33ee43574fbb8afa152c45283691152411c36d93089f4b3db40fd857d0a960e2c250924f017e3ea47d288a5272e22a27d4c87d0d5e26ac4404fa59f721fe4670815903a93db635a907e9eb71bbc1b981cd0b46)) (q (ReplayFast.packedGroup 6 0xa6c90046e1a6b6445236fc06b190918962a8937481730abc05c40bb81761892362c5651ef515be916802a899b15bc26646af8a063d02107c613041d16862aa914a8b3b025c8e245898096059a1cac03b072915fe13b81a904f115b62a886f48ac711cc9b94561818615646708fab23120754294815526cd15068a888168a4305f466d90808a3740440aa81e382f2078a289c03d2255136e2de91a3041513162db8cba848709141218cb887370e7c1cd856a84c3159497f425384a6098473f82471d490986120823b1df1094e7608eb104a639a2124c249098a098412e825b199113161248cc51d5e097c75e424984921314122824719c513161248cd1049a3bc2124c2430496092466a425784ae131474c824304963a0212bc4db101e093c12b8eb289b73994730825d1cd5131611d8241241d07ce2bd854709d207ca246c46513a9103e7868ddb06023c521e4cce519360c0466e43b79a0e343c1818d0486ff0c1436f436b84ba17aa1b3d02509ea3fd21aec6710a8107fe049910083c30dd4338810d0a821c7c8a441d38ce205f41ba810d0a8207e427890b2838f07fc246858880170294079800a82e313ec3f1416982de00940bf883e81eb1544890401f802a006c04d801f01ca21bc480888f10b23e6c47c40e782fa254a03dc56710e900ae03d80e706d600aa073c0e700561cbc01580f51e6e1e04424835d1f86252a07ac94f005501f62aa8950805700ac3b5802b122a00ac44e802b00f622fc839878110923f0c4b2873112c101ee015807d0a2600541c584a1003e01ec07380f511e221740b4887927be25a41b1889d201e2594927894101ca119c061836f1ac21cc424b4169805601ec07a807d11e2039c0c3820902d24e5c4b48f6d12c105a644e818710ba00541c584a10046007c44c8965094e056c9278169128203948c840f581ce01f407a83c903fa1fb44a78895065e05dc39a88f312b63d0c3b28fc51f8625ac2b1887481eb039c1e4807d01ea1cd447940f59ff61ccc0e98735272e21ea073c33d0056245203dc02b00f6245403e81ff275e239203dc07d00f6039c39a93af11e5039e03d807d005603d203dc07d005601ec07381ff03f621e444e832f02ee05c49cb889882e31e3c49a890512c1039e1c584a101ce07fc0fd88f1128221e4927939712c9039e07380f5a75e23c2073c5110e6a402c4a140c58a22131203dc02b00fa01ec062872f11e103160158f6d0e5e258203dc02b00fa25a494f88f68057144c03d80c501ce05c42a684650056071c0f080f5120a3db449e850120ae2204454909b02b204e207ac171038e073428984650a9a0fc40ef81110afa0d9c35a87291fea1bbc796865522aa490c970856b0b0a129c3fb87f903261f5c7d5919321ea103c20983b7014a00d407a875b1ee20e4c2dc86fb0ad90d9e0f081c720ae2204454831b865e466a0f0c1c7123a3db449641c780fa23dc39688f28057144c03d80c501ce05c42a6807d0056071c479890511ce477c3fb8fc506c6441439888f4838f01f4472402b80f6031407381710a2611942a683f103c21ac493886b103c211942a68111063600ac0e393ae8637078418d8501075e11942a6856f0b0220f43fb87fb0a42064c924873d01de4ef218dd05710f62414438402b8d6215bc2818177065e160441e857f0fee1fec40185210f5a1da43e287eb06423f9c1bf83af076e481401582450f19078623293af06c6071e2a681fb0b0a223c43787fb0a064e720c2c43f265905c60b88931120a250a0b8c07d11d205c44a48f6d128505c603e88e90a26250c482892f120214041d7856f1dd61fec2be905710e605dc2a586b106c64bc48bb40e780f6039c4a180c501ce05c428988c300fa23cc48e84650a9a161440187c50d6a15e41b8932f0caa4b8449b8515030a14541c383890b3a006c04a88dd07d2233c11b83610da20cb475d928b19bd05c628988c312de11940b840e7818a01ec289890501ce22e445b850123b21fdc7e2872d119622d47e187311189039e289807b018a24142b7872d01ce23e4480892d075e14040bc836d0d6247643fb8f610fd6148c84e40e780f60314482893101ce252449e854d0a0216043fb8f611e6e22a2073c07b018a241449880e7125e05c62a6921c81cf241449891568193140488881931299031603d807d0a26007c00d80c902e2043c18d84db018a1cb432a851308da078445c88c511961b6c26a40c5818a23144a2854d226e2292062c0c506ce071c23684d7208e1fdc87b8361111d03162b086db217e16842cb88b9115a146c07388ab0ca218bc0628cfa8ac311b407888b9115a2314396854d11961b6c26a86550a3622ac93087d9106e460a26ac54d07e2211426a87150fee13242c0451b850e0b541ac9105108e3fb495844db8e620c6a24ec8030ec6049a18dc57d092e006c00f810f0a2603242be88c3128608146be41918afa1cda0b8c07b032205c428980c908da15f41c3838906362404492854d0cc2243444784fb018616043fc88030fae1d8c950922311f2145448e860507d201ac09380ef07070dbc198d3cd24a50c6e03d831b0322144c064857d002a007c19880e50706125c4b7894308da0dbc1a8849d018a030c442449d86c635821c1c731066301ec064831b032205c4289846d0afa0e0c4b9884b128a0fc42a685850fee) (ReplayFast.packedGroup 6 0x1a5c9e042778c0e09da406c48525250576406815d13e125ae0a2803d02852596498808b02892586081848512b625761b7895c92bf0c9c1958a0a92bb199c8e0495b8e620d524a9cdbd1dea0c24773476f8a061dba46accff11aa36824a8cd2d1cf60a9c748494f97ce0b3a4a6cd4b23b9252e39e887505fe0c0c47949459ad60c246ac40e9805e03a2498c38b1261250e2988535017925061e6885a927f24e4168445787120e2c22b802a8eef0e241c5802b090a43aa2a9c5530eed24c61c48931005524e6333802b0cbd24de237856c91d323a46d04935861e37d2499c49f277124c6242845891e3004c010816e917f23c445f492f803200340b743eda2160fb245fc8bf1cf91e3e022804704b10a763c7829c920b043401548f782c2056451d48f591ea36cc76d83091d9d23d647a8db906023b5247ac30f060636c23efcecd1a920a9c77247d98fb20a641508dc08fb3340c14d8d0c85531f7c3ec429d853a23d41548e6e91eb34ac14f8d3c91e348c447848f39a6e0a6473c48f19ce60a6c74d48e9915a0a6c6d548e7a2d21db2071c01d0022038a470c00f1d851886057862091bf0c0c61748dd807e059a46ac2991b3d23461888dbd052e36ca467c5c5084d231614f8dc0917f48bc76248ad9b6e36bc1528d9e8d77049408c8cf8849719bc35d932e847b08f47038dfc847b092c71d823d1bdd092e120824b1bcd22ae6f68e3905fe38b23dcc1c30f7122662b2850b1fdd221632585692621220609b8fd48bcf16cc2f345ef86b63f342f7934090fb1594899487b874e130243cd0510dfd21ae19b886b2201127624e914e90d706bc0be82048f9b1bbc1a7429d8f1e3a0c765829d1aa118d62da886b0f9a18d243bc55120ea3ca243ac87510ee3bb417f8e8490ef0c341818e7a90eb3bd473e83071dcd21ce273861f200921c62ae90b090d716d401a839090d3387c655811f1a41216e126885a90bf15a421a485b80524a3202cc0591a4a384c14e8df090ab142c27b48538aca423a427c5cb056a109a426c29b02321b8c425cf8105c921268e3816a8a0f141c8e3483f842a085c168481f801a437a40ac64501be10d2407c4fb19dd20360b0815914411fb600790ca8fd303ec84647d3901a00120aec15d14fd1f262a888168f77140c197835b19811b9e37386ef06a906c681c81b08e2317741e146e5833e3c8232dc55d0db214cc6708fab03b21f4c37e46538b9646ea2f7c7b50f791636252925c8b170dbc886435f8dca0d7c29dc37d1f6e263c3e144a184f21b4413a43a583da04d4102436b8b6a18442068632822b04542c642fd8ba616b41b5426b8c2a47fc2e9825d8f361eec32d416d84ba0b8a01cc4a1185200e49b884a1185200e425184a502da316413585ef18260c2417c8c4484d71284614883f02db128c24f85cf0e121ab201ccc43094230a45f482fd188e05b40c3826b18a200e412f83a5056a2ff462a811f0166312c19b875681671034059426b894230a417e8c4717d2310c29d849f0a5e171436682710fda316432990150eae4a040068bfd056a312c21b8c1318aa10342548b13048a09ac620416d894230a417e8c4717d2310c29d849f0a5e05b42e286cd04e21fb462c8653202a1d5c940802717fa0a5415a8c4b086e304c08f8c55081a1c4440487d102b21d64069416d894230a45f48c4318a2097c1d28bfd023e00e414a82b518aa16ac0b68c4b079a4d5c206842d103e20542c585ec82db1284614853b093e129429790fd1efa013c21a816d0912122c609897d02ba25ea01ccc51074a12846148be909ca13748488c4b07d20f343e4878124fe316401c8c128f93312c5fe8c430a7614bc62a8437054e2caa01ccbe9094230a417e8c472122312c1e68c4304be127c254803916221f2413187e8874b310c5f4825f094230a417e8c47008e0acc1d28653106e08ac8bd909104c6304c2d48c591896310401c85d513b10bf62508c291092304c17e8bfd008e0acc8bd830f18b10bf617e8be9094230a419288491826062426e84e9036a310c24f84e5023e203c87e8f7d07d61224245897c901f310c5f4811f05fa31442508c291092304c0c4825b189602cc2068c55061e1e0462c42fd97d2128461483251092304c0c484dd09d206d4621825b101e0bf41338bfd094230a429d852f202a1d5c15a8c4b086e31542068a0c9093127c25292e685fb0bf4620480f894230a42e28047056608aa3f6c27126dd19f633e9198879f17641e743a5893e0e922f7c49f094a068c2f747e98fd23102250c80f188e12843658c5889430c1c3f643cf894612842df9140874b0f141e683cf18960e94627405380a6046403b48458b1617aa41fc4e709ba1b5a41bc04526d91e06387878085fb20dc18b8c450946129419f82fc906f0c64624480f85fe1fb69928c448fc70f2c20489a90c12271a3efd2bd1aba0a6476c47d9a57a3bca3c7c78f05460a9c14c8e768f1f1e3c69a82971a8d1e3e14d82a51a511e36186938e8f03171c980477f88ea2e6a3bec33f04b11dde27e90368ed74cf43fb44518aee139422885468eb749dc2c3473d9a5e1cf473e82991ce51cf6151829d1d891c7e6f48de306f2379a37dc3650eed15ce2ab8572816700bc05944db8a0a407201dc03b09b5101e2da84068d1716dc34546f58546369a107c2a1041d0e562de83948dc7))) (q (q (ReplayFast.packedGroup 6 0x11b42c08f57095a1fdc3fc869b071a064c67086d719323cc429391e71755315604c92f3169d31462c189ea8e7f27946288c490e7e2f32628cbe1064e2c8416f8c0725b91cfe19b860717c24ed4077832724a2301c26384fd0f7e1f749518ba724ae2ef404c84891676191439f827a865b0cb48244c4fa0ae1be22f8c5f1233a00025d5cbab0b062e9a37cc07d0e6a1be2625c6050a2a3e5237cc6f90e6201f237cc13918821be4523831b17c11be62c18a410df222ea617cb3b05b22c82614c67b262d2cf63588f3c80fb01f43998b3c96bf0d8c1bd4b3d80fa04e45af8c410aae2f7c79481610ff233847f281d516c203041a88b3c9827163c0124b5f827231045ef89e916be3ca43fc8ce10aae05848ad8fe515fe415c5b04b5f97be3ca43fd8769185e291238ed22715f510d632a915c80fb01f438e813916be46345f1407d82721c7403e92750bdd01f603e8b6087332ff421984350732435a38ecc130e3a30a45f8922715f930a638e8c13027201f45f88c288e3b304c09c8c4b17c6290c0ad83630d6230bc0bb918f065e1d943b38afd0f5a3f14670936324b208b4828871d0caa0dbc9334c4b827201f47a88a4481c3036407090b72219301e0b08c06989304349da4c47865a2afa478c17d0a323f54478937b20c531168378f28988708541098274895f45d42574c4182c22fca617c4ff27b530a69138afe982704e439b4bf3864e4e4a43ccce7148d1be636d8a4110f21be45f94c0b839a0dbc3ff47618ec240aa603c6a310e12ff632491fa97934b1c9334bb7865a0e025dac7bf037640f25adc5c907cd2cde1ba8b37234e00ac1f64b3786ea0d7408684f503ed2c8e7fa837309ea43324f3c373039a0d3a4edc4170846151a335c01902f644e209cc72d0e5e04e2221c671005619aa09cc139176a110c5e489db09f6155c394907b10061f141aa83750d6a1b9c39387290af2073419882c5069e2f1c59b82df24a22c8a4edc5830e52279a221cbb502722edc0b086e70d6a155c39481d306ea2f745e587270d46195443889db24a21f745ad84c7066203bc22185270a4a3e7464c431382c21a8c1894bc7859605f428c8337264a13dc7cb860b25052ed609c8bc70e52255427d8ff717692fa683d8bd990061f149a04bc989f6155c394907b0fee3d8479b8bb4978f04e44aa8bb7a44e2bda09cc72f176e04e427d872924a2290a5dbc139147911f60e68f3503ea13a4229413982b613fc09c87291ea22f72081c10308f921e60ad84ff0aae3f9c3b38ce11f5621e2229c56b08a504e609c8fb8976b494457e47c1865e1f025d1c40523a92d5e322868896a319547a58b28969b0dcc19844318862235a1fec3fd0c4d06de0bf81b6966b030c2b14ae582b24282564cfab19c24f0a554c73517b52a768d3910b03ed015e54e8057138e2e2254ec95900ad29c604c886a93eb41b45c649598676256a4abc0952481242e08f8e1886d3196430885e680af27d402b8a711216294c0e6817d20ae0dbc53f81f912f6043454e846d154e1cb4555873106d22aa2485caa714fe1cb4555863d82f21ac492a405780ae2d5402b89f50c7a26aa483c6590bcd18f631e872d16b118f647788ed120e2b245a1890b12f618f41b18fc32352211c2808fed169a4ac48388b509217123c8324907837a400c31ec73116ad163e06b83fb03a203e4990405793ea2b942c7857d15e23fec82b836f279a03bc0868b8920ae25ec31e836f02fa07342bd85510a32241c2c293c70fee2cd40c9828700ae1ad43e6932f264a195427b83ad08822f1202bc17d030e242c4ab895917b6015c5ec490786a24f1c59a463d88da2f1231bc6370c79163e2be872d0e62163c5798ffb20ae0dbc9e6810d20ae25ec3968551121611b42c28803120e1f1459bc3270701242e5e4900f178d241e82b897b05ba0b7c08680ef06de05f439685190aa226ac3fb87f9032633843a48b3717922c74143864508da0cdc3038907169e499c5d190c30a4e07640ed8155017e06d413282ba920f03bc32a82cb279209ec04c8ba28e93200c3e290d08b1f061c2be890712162b545c58b8d02fa3fec82b836f279a25ec077810d16fa015e23690470fee10fc32c865710061d8c3fc8fab19c2064c36d855126161bfc34e86a10bce163c95a80c10e92149c0ea90e326d2430c21e815f05b6015a5d9c52725692ec621c935895eb1ef43e187ad1fda412c83d4af395ea403c5794ae599b206f45d98ae517612ece3988b8897632e348018b8a96e71954933445f88be00aa5a7c48925212cae35a8726962704048b18b1181ae4182572c72d1711280608682d493eb2b944fa850314022aa4538832b14fe403c8b78aab14a63db45534a01a73e27d657289f5147228645108cd91402403c51d8f6d146d2b965728b1114fe27643948aaa93b30cac1b1850306fa27648354b11a73e2b963988a36952703040ea49d98a3a4b7a4d5cb7313b22ec44d58a92941b0dcc37781cd09e613c42728f852199276639a8bb2935726ac5a789c7864e0d6c6609027099613246b887bc935726ac5728bb31eda2edc80789c693572a4c5d989ab176227645db8cf1138d27663968bb2938f1cc45da49ab93561cbc5db49ab952606f480187331769263e951896f098e42e24b7d2a321e63d3a336d1cf21d10e5633683948d2f15ec17c82f5264a) (ReplayFast.packedGroup 6 0x1b7635a80b1169a03bc7fa86ef0a16127c2bd86dd02fa13dc1d68455058a279c4f08bcb08ce1d7416f8bc7163d1b760588405169a1ad47fa9199041227840618a3d065e413432dc50b1a4238e48eb80ab01ca1b2c02284c083e706e40f9873689b7127c29383ef0cb6151a250c9e5086b0c6c4bf41f38a16127c0e6857b0d6a2d341b986ef1fea03bc9368655086a07cc0be93df09ee0eb422a85dd1f2e11f45dc8bbf175a0d76958846d22cd07ce21a8373039a1bbc93686b51fea082479a817303e62ee410486b50a160d7459b802b1fba28bc19784db17562e6c0aa839f873e13020f9c3731e6a0734377926d0d6a3fd480681f2886b1ad47fa8373039a1bbc9368b4d0a16127c2bd843502fa4f7c27b85dd1f2e274423ec5650ea510d6104843506e63cd40b981cd0dde49b435a8ff506ba2cdc01586f91e7e25e221ac3731e6a0734377926d0d6a3fd44e7885d03e715940f983fb0df242da0dcc1b90e521cc45ed41b9886a25ec0dc8f6d0e7e2f5c51d855b018611cc850936102fa05543fc880319c21f143b1832d163a0dbc435806b21c506e64bd81b91356030c21a81cd0af62f4c5ed8a3708e642849b086b5169a1bbc7fa81551006466422987c5180a0cb48ea886b163510d64bd84351eda1cfc5728bd6886b061c10481b917b615ec35a83730dde11f47fa41b9880a1c72058c4a1016201f40dc843509b340441b186b102aa0c9c975443586aa04041b7905718160d8c3588173064e4d043de87ad1f8a4d8c21a871a8993403c51f44ad8a6a06ec81f439d826a1a221afcfb706fa1364264904e83731b743fe81b906c61ac41ce851902fa07ec80b84ad10420724192855106be4bac47688ef02aa06c20dcc6dd03722d4a3fec363065e4e8436e939116a51b769ca87fd0dba26ac1b1835120ae28449a08fdf0f7e14a49c547fd839a1ff480787c114711ff61b1832f272e3fa45ea47c183f6405a36ec40500ae403c5ea85218e622f4a058c0b109431ccc94f8354818b1cbc55440b1818a01f405884a10dee23ac29086dd0a1640440aa87fd02c607ec2a8901701ce06ec1ac81d919c21efc3fc837d20f60c942808d150f811ff6808815517561cc452246dd8ffa415c36e47fda73e28ea290c6f711d62f5c4b38bbd202219842ad8155009a1ff40be84f903f6058c59088210a420ccc012835901f62ed41be47fda02205545de855b148218945ae8fe519c21efc9be4625a0221aa42b38906894302c4062807d094218941aa46dd97ae271c5ac46258dba415c31247bb8ffa1612312c6250e821eec18d8a468f77142c080836f181624c449d817309e613d40c18f3f141e0ce43dd86a70d56197c16a828706ad283e2ce88f114561fe45648a151e96195433380c914691d0618d8a308c4b18945f08bbd20ae1d0247bc16302a5031e06392948e8329040ac833512ce25a4285810106de302c27984f503061d0419c87bb0d361a9c35588710cbe1efc16a8381050e30ba3ddc50b18521b5a3a0c1590c0e16745d385050fe2063c294876719c23eac564887103aa1bfc59d869b017e18a414386d70576098c16746dd97ae415c51d88f71755128639b80b18e5202c21cec9c7143102c639680b106a902ee36e8740816302ec062839d13be1ad41b9850b093e15ec0808c0b049602c4250937f145e290c96d87ba873b4e7c1ce445988b200aa1cec49f0a162ee435a837313be15ec0808c0b049602c4250937f25b60e72250c6ef039a0dcc93686b51fea0d740158fdd0306040479c84a10582279c1ab82f91dee49cc4a182bb043a42da250c1011e72142c1678287051e022c85b84a1212232fa3ddca13141e2b2416c87bf176d0e761978bdd163e2ce416c8ac925b907861ce84c08177031403e81e10176255451b87bb16a9078603e8bd2817715ac058c6b51fea1bbc1b989df039a15ec08081e10cde302c79c84e309d2151c82e80bb01620d5c4f382f923ca0b3c939937f0576099c081c2630dad0316062807d02061cc4202872d0e7e0d542858b1297a318149574b138aca04042c7836f1262433479c8183127600947c38b129277085410b82ce820701f4081856912aa101439f85190dee23ac9a581fb2022058c0aa80e7202e0d640dd8bdf0aa2076467087bf0ff20df483d83250a021f0649d924a8ad3255439b410380fa040c2b484050e521cfc808934b148a05543e08bab9b4a3ee23e0c15516ba2e9c282835b0f8115a62b484050e521cfc3549011120f142c8e38149181523c62a88fb920f6140451545f9891617e2081c10306a91d7e015857b042a42dc39d410380fa040a07bc0df01ee0fec1458f548207040c39b473f80ae2f5a081cc0b09e6040c015818103060dbc2c78101039a10143778b2324da009437c871d80ae2f4a37cc3a31fba226209cc02b236d01f6620807c8257025424893aa80fb04ac03e81390e6a1cc438e92270b062c022c0c6b70d6649922abd39715f104ae03e87310255150649c838b22c200aa256c1fb02fa14640d990f9011205bc01188f0825701f439a8355189e1be403e8139188204aa1f9c46b075e430c9e492a307e6241a095c73f18a2160c62c8b2705be058427d8557276a31240778bd10ebe11b45e18581095a1504401838d17561d8c302848922a604aa62cc607066e058427d85190aae4ed462480ef17a2)) (q (ReplayFast.packedGroup 6 0x19ac250931b0982124c876832f05960502250c093188600ac24f8165236e128439d827523a60b3a250c19502fe04fc77b8356887705540c98ce10875121e57c900f15f50e8e03183a288d7280c2ab8afa88ab018c1e8ccd907460c6c50243a399b22bda1adc6a70d560692197c82b1efe09d20d2c443265d0316031807d018a33640a4c72d15e5031603e806301633364578406380c61ccc03180b100fa0d545f880c502920692176c89506b5069639a93951485052680780c597e21cbc06287351489031606282ed0e6a1cbc5f181cd0e5e15ec197814902b206945e080c303aa1db43b88ce103261da43df818b1fce0e04196806b0232131c59292a30c1611fc5e741a582ee0cbc5e081a51751052644a814906b71e4c97a835a829305640bb81490d3621c43b38f47175105263628177065e157c44a849f0a22236491e850725ea0e340a4865b09ee0eb45d4806f0a0a40b482683d086b71444243839709761a9c363933503e50bb6397873513d1018e058807d00c60bb41d184d908aa0d6c4bd445589b246345a943a386aa0bb603180b100fa0bb41d1817d0dd2115403d901102c60594135445592f60d8c22a8520874718941b1820912f60e8c22ac05717b24d821d1c36306de0d4459982dd1c350bb603180b100fa0e8c1b186b10aa207341b78fdf064e4d0436c87bd0f861eb47f6835720f60a1c26582ed069d0e8e1d1845508d60d8c358817d0a16127c0e6857b06de31249da802b201e258c1fa8fdf268214a43de87bf1f8a33841ab871b231219545dd92670d8a15943c9865b0e7511ae80789e284d707341b7826a88ab4e5426443a392f60d6c8078bd486b7015c3a4936080c702c403e806307461ca41ad89c70e622d821adc4550e522d74808815506b617bc969934088ab25ec394873f17ae2d640e18ebe886b4d848508ebf08261fe40aa8529071a3eac96186fc8827030c81793608747018c1aa42019ff2110a0dccfc926c1018e058807d03720804031426ba4da4432100c7310c4a05f480881630cc2013403d8729039a25b42c541f3893e1b142b28f5d21a5018e03e80b1037207cc135820100c611cc06183a30ab610147b6850b26c242843fc880302aa33843eb8fab0f8a462419685270a52104c2088629071a130434d86a70d561bf44b88b27189224e43038a71077712543444063874605f42ad8f6d13d60eec3fc8ac913624ed40778f6d02fa0eec3fb819310ca218c285849f0af60dbc62483f513ae11941f886f9218619544e6926714e21e1403143bb90ca218c285907b0b0a14042308465139a13444eb43a39eda0e8c061855b0a164d8485087f902aa33843eb8fab2312149c2948f25071a130434d86fd02b2291a1d1cf6d0869080613581b91eda0e8c9da80ef02fa27944b389690a1631245e68201174e0fd45388b2105be1d84196420187e2119c06183af21861d743ee87e105be33843b18b2103aa049c19b820087473db44f2820924a603bc52080c3021a2f340ac81d50eda1dc40c987692546131c7f3438389122f42135c1b907060eec7b683a308aa2f0c28593b501de3db44a4894702fa31245d7846d25624f1c3fb8803165e064c3e28287065a2c543038337064e09ac04c81b507eb058c0b2910a84d72ebc2368b9d092a479c9e48f131dae0fd4135445583720e0c1d183bb276a3db47fd8c4908d6118423a846d08a911ae7fd80ef0aa23db42c293c710061f14196846b042a084c46986070afd11ae624802b020e0dbc07785650d8a3db4285849f039a15ec32d846b16622c643228607066e19b462a8563094111ae285849f0af605f427b83ad0aa216143fb819318920dbc2b28f6d039a11ac220843d164e0d5c32a83ef0c0e0cdc33687a709431d7c9334455a5fa2e840ce8bd087473db43a082091eda494c60585510a1613cc1d1858511e2118430293be87471fe41d18107201a42dc18d887e87473eac67085510a1609841d1815511322eac8288878877715447b6850b093e07342bd89eb13a6218c43284a10d8a159420d817d0cb6275c27b83ad064e1154077846b08c211a44e684bb0f260e5c96b83bb0d4e058c0438f5d0c6e3c8c43e446b8aa216143fb84db0ff111567b681cd10ca218c20d89d702fa0cc4926835906fa1f0c7f6858523be118432f89cc87073db40dc8bbd1eda2f844f2838308aa0c9c235465b8d6e40147ae90c088d705f47b681cd12d2259c20d8bcd0aca1b14285857b06de3fec372856308d6196c35b86b3200a3d7431b92a88cb703bc4b4896708362f342b2850b093e13dc32d83ad07021ef43df84db8326136c21e446b88c211ac5d3865f8c0a1e4c1cb819d07cd196e16e82df16762c8432292670c0e315439d45638a1619ec32f88730d4e1b5a22ac3830d8a3db45f089e512ce25a4520832f02ee302c08390b702b20e8c44c869b0d4e21c449c87bf0ece0cb492b902d16422cec5d38645169d07ce03e80b10372142c0f9855b08aa2f7c4f480c326c242843fc815519c21f5c7d591890a4e14a4792838d09821a6c37e8be288ab156c285849f016215ec35a8b4d0dde3fd407786550dba196c0be84f708aa0b144f386f90e3a030c2b182df178e2c5a38ec55b13aa1be623287bb2329196e2028b4d0d6a3fd48cc80ef04121be406184730ac64b341bc865a8df340940b98f3f12f9) (ReplayFast.packedGroup 6 0x157e2ae87650ece3f147d588710ac21c5437f83698d3a0da202dc05b06271ccc0318b2900c62e4c1a883128963113c27b405b80c6016c59440c580c62ca202dc05b018a018c5c98313a31a2d12062c05b00c62e4456b8a231726157482b8c49276a26fc5bf80ef018a2e1c351816122be301c84184c709fa1f7441c92a316d21dcc3ed8b75171e07542588645091202fc86440c5a76a042c077806318922dfc82b89bf17222e4c36d86b10a3205f40e6836f0af624544888287093e0fd41898fc5018a1c544358655250e0b42189c0630faa20bc841869b09824c6c1c692a116e9031624f8b7f0d62146448a891103263f1438a865505a24a1c3c2809916d21cec1d186b303e62dd202dc5e90ac6162c02d87350afd016e0318b9912522d2c177855f171a1a8c2d080c5106a0d643d4805b064a0c4a2afc06316964a3c496892903fa05f42af8fad153a0d642e9458b80c6162a2f4c5e917e2018c2f7c73515b117a603187351449174e7e687b5259d162e563918d15b915fe031918d168d158e0318a17231a28a22adc36119a503fe0c081c90ffd01fe242861d01fe01fa2abc1cd0b15144e66d8ea8828b1214289405ba6be241402d407f80fe05122a0c1eb09ed024604891ac885f18dc21744d588ca135229dc35f20c910ee06b843a8a531bcc95445218af22832289c10d12b91446097912a86bf0e241af45078dde279a276c2ad0c4104b60968512880f00bc20344db8b621bd2130c50d04c1136611c901889a31adc79944cb89de407a264c8370c1d046667a91270232350225ccc870ec9121e3c2893e88d703bc1d1445f8912021c9d3443b891e3dda146c65d051a0ff21f8c44b09ed0f468de91cf0575021e1fd8793072e12240b1808687470fc426c41b182fa07ec41081b086bf165c2d18540865f0e241c5845e80fb4c6c43d406380fa1cd4031431b86c24102062c55d0f71018e03e806319b203120cdc8d703e503163978733099101f6062873100f902c670b8e25060e378a03ec063018a01f4058831b033640440aa8bf30e522bfa18dc7292022055466c8bf315f5097619f8fea833740440aa89dc82cb14741af4149833625ea062c0c500c601f418d8cd902ca08141d181490e5a0cbc2a8872d04ba2c04193836317e64d040dc81550f862ba43c98fed102e2b8212ec5510e5a0c9c4e3900f07a209741c087c31fda205c958936115c62bbc23b8aea84bb2b3416f82dd15822b1419b8607050e38fc71d8e0b2432174c30a825c87a3199c577846d2562200c3e2832d15820cdc97643a38e5a121a18dc063018a01f40b280b119b20c6c264432f934a403c4d1431b95ee268457e85510dce0c9c46088c3138e2b2c35a8579093e081418d934117d206e43e1850115ce3fb456f856525623da496b934f15d90c6e46088c30d6a0d6439386711fba4e64576846d256238e440183370f8a0cb455e428f8d4e06920b2ccd907a20594396831a83373afc02b41658e5a11aa062ccd901890326313934d0a623f847f840c580c6031419784d10e5a121c2a880c9033605948078c4706c63ed49a085290f7e1f0c6708fed03b641ec05f850123422b820b2c32702c9066e03180c90aa22c0419381651582066c560832709b62b042a88327138e2b341ac850707460a3c57143a3812a04ac16cc70720310a3e566850120f61fdc40181930f8a0e0416c8ac5050e0a3c16a80ef020a2bbc8f3924907de2bac2b2848f10290a3e5668ac5050e232433b867f0cce2bbc2348e571ca2383c729869d0d4217a44194165830e142c088823901260cdc303910721f6329c71d86d70be212e485740c98aa20594064843b0996311c55f9341051e1f0c1168fed20f614041d18ae08997154436d83270a7510ee1b180c982ca154456083270192066e9a087bd0f861eb47f6907b0a02412c571822d0745032658089c7159a0594463855106b2032434d86a70d5624e43638357050e0e7493382d50bc604d4082812b0d122bbc9608ae281930d644e38acd064e2b042a8850703360d644e38acd064e2b042a8850b09e204ac571850120f61fe44018ce10f8a12b41c080c90995066e285849f0dae1b940cf819b035214b426084f70eae1c1c11f40c9918e232c27686b70d660e740f986550cce10ec0648aee8a0f2b042fa860515c6140483d88030f8a0e0416c8ac50cf60e761438bc882cb154404983370c0e09ec116816506c60c9c14741658c0e0cdc049827b045a154419389c7159a0594147caf5268105964658607066e024c13d827d18860d6411981650d4e1aac49c85a705220b541ab82b5073905963038337012609ec118827d1886142c36b84f50d6614ac0da816302ca3e8401288d70b1e0a3c7bf8f5f069d134639684d089b71b2c3638e191c7647ac12f926b0082329a26cc4632185134666c846b06370c6c80784d086370c6c50444d193b2281a265c2d915891156302812a8747025480c432f80c6031422a83a319b20cbc39b44c995fe403c57e443ba01e2baa197c8c115fa230c35a85790aa2142c24f89c715960dc4125932f065e4dfc32a86711fba2bb421d8adf218a2b9c23286f90b0a03bc3fc8ac925b62b0a21dc5510192477c57387f70ff210ec7f9426182ca0982250c09304f50cbe35a932f0ce200ac12583710af2142c24f8093066e310c7ee882b1966))))) (q (q (q (ReplayFast.packedGroup 6 0x160c510850b231a285c4bb886d041215440aa8291208e1fdc3fc8fc51f56441466383590d360c4419891a72636130441791d7143a013c0618d10852311d42398a1b0f262872142c21f0b4d066e3098f67050905c60b0887681074e7c03187ad01061cc41764083a73e020a0a2c10106de0b52041c56305da018c0418145143d020e0318a2714521b6c0b88a2110de21b42b1833b05da15ec2be850b075e286c24886050106287426a8f450caa040460582d50d1213cc1438291252e1942041c38309760e5c041808d0d4e17e40cd43af80c628a436d833b05da15442808469075e477c7a287f702022c4c0c9875b143a43d43178b508ac74e7c2b142eda73e0bb2429c731144d20fe236849c810f0e2c04346f388b2470a32dc337243d15d612f8574851b1bcc14645f98a2a17e21b5c2a706d51416215850486bf16941af454d8a9a263a273c46712dd05a60b4816681e3139c32d400b81e2002a2c9c57b178d03262c980c88fc7020484a412182421f8a043c261010d19ae252866a90770c344684635881a18d241ad18111e520ce2ae92b4848708b4121482f821a00ac885482b80c62ad240ac46f136d14761b2851c8ffb3f1c83445eb8c8a037c24785ea8fe3227403189148e2f124438b8a988fd74c8c4fe47e194b6018c56e4429885201223eec2cd0d111c5e24893d48df72b5c0318a548a3b1ef437d8f611f8a147c28e87168fab27644fd45ed8bda28923dfc6f50e6d1eee82b89c48f73086410b850711c51ed62a78cec8f673db451247ad8e5a28923d4c38d08262d021cfc47508e62d8a1b3c66506cd0786284839e80e314240f0406d80da12e403889f28f4f0554808815c8aa715642a9406d830e01b425c47a39546018c5c14795972a018c559477f95b6018c52c450f8a1e480a3bad06916f5154e3518553198d15562aa86a3198d05de49d817700491dce56a806314a51dc64d9806313091d9e4cc806313011d96567806314991d864db806313111d7e1958a268ebb2c442194753984638cc1888de48e93329c4858d1a8e8327c454387b314dd1bd637a87410e6a2a0a3a0c57d0e5e016a39fcd0b060a355a38ec3051e150fb68d383ec8e3742244e24715a1122b620c7ca7b031e2dea294c24b06e220fc997839d0d722ff42948bfd0b4e087c95246f58dea1cd43978063201e2ad237ec38d0fae3eac7ff46f986e21f3237ac73300c61cd455946ef85e60d3a372ca29144e42244ff4553a10e154a257c555095d1b7608e812318f119b60908cf68cbf1e8c174465d891a278231bc6371135118e8f18ba51772118c5e5464d829e0bd231bc0631221189e0c0937888b30e241c584588c4b004417a462189d206d230ec92f22351856280893685130a244c9460f808249aa0a9c153207117c629a8fd280ef015403b45ef937a08222f6c06313f117ae29a91128bd32c2c0318a668ba72e3c0318aac87cb127c42a43b987720f920d5c5d50bd506660d5819909ed16867bf88531ef9162e109858a81a715ec9e540cfa16e07e2050c047009e10da04ec0cf0006034a030c10f00c21e5203bc02900ed017e04e80a10a32017a030c061021d15d61e685748b17173c49c457f835208221ecc3d91efd15d601785af00a646748fe45238a4615c6239877e891b12344e845618baa17b4002c7f30009157e33c91988a47272c4e845058b9243b227fc64d27522d6a25cc98313de01bc52f447f89fe3d8a23cc5151015117e3d989f687f325dc50d807114150f8e54d838f151d08be2d5822e876723a4456829711890ec60318b8880b7016c1d8829524b10ec6031829506ae1cc45c74313829a0772176c06314490a2603189c0837f098422f41778512253c16a405b82ee016c03182ed170e05840df42ed85da40440aa8063037f2e4c0de81bf20661db482842ed80c62e448448b9283ab0c24187831e8383037c95b41778e6605da0dfc36d21b905de0bb805a831f42245bc418b80c62e5a0bbc58b0e6a018c8448b9480b70c4c02d40c7818e269c03989b6818f01bc0368b0480b7016c0318b2905da2b5c063806307c62dd45c88b930db622ec5c3850b030e46345a28177137e1cdc605810106de0a1c279818325b60b542ce8be682ef018c8c68b4506562e4436d88bb170e142c0ac89151222061c08880c304122e3c0ea86050eda1dc43ba8fc50ed220ec882818b21060d64035869b06623cd48d391ad238e0e6c88540c780c60f8c5ba806316d22e445c9890f122614140ac86db0aba1fc40c78177037e07043b383b3076233847d5887103aa1bfc34e86a1018d0f8e0318b93171e018c5c886db11762e1c362850b122a244423c84bb072e181424487a70d4e0f8c1fc8ce888f3018c5c886db11762e1c0318b690a0a24544888b9106aa073420d8b7f075e05de2b881770d6211e2176c0630bde0bb423f858b0db622ec031873517110bb6176847f80c61cd45ca42ed8b160bb439a80630afe4a7c4e04479831e12e43f842ed8b16018c594873505da1b6c0ac80630afe2ddc0bb86b1065615843b387dd1082063c7a3818b220a1c542638b6b00d601b41ac86551616182c7a5847f01de4a8c5c042ed8b161cd436d857102b215d40c380631236245c2bf81cd02ee1ac41768b6b0a0a3d1c3f887650abe148c7e287eb17021c541d684792155162e0318735172d) (q (ReplayFast.packedGroup 6 0xe62044c6db0a061ed203dc7fb0ed21fe467087f71ec206f40ad8175217a4e6c0eb404f861a361a01cd265051a0a12011c08900c603040118f6d12521cc401c40238182073403d8111009e14640be80230af615f403180f10186440c39486b5169a1ee47fa83e51f2e177423e8b95010e2dda078c06301861ca417640c38112062a060c0890046018c5a5872d0046018c5a3407b8112008c027806301e203040e680c30cc2404403d8729009a058c49481911389030e02780230112030403180c31eda277c4e040f1809e022403180f102521ca43dd4129836203c602780890046018c06080c313be25ec2c189c28187022403189290071030603189b312aa2d2a044c0c30e62077406180c1009e022428b871300c600e449080f1010e23f2078c213042a1e4c1c186050346067404c823d1199030e060804f0112145c0e481cd0af6077414086e912660fbc07885670aa24d8423980c30ff21f5c208838d1e0a12f2078c04f01120304140856725ae072403d86e902fa018c135816302e1030602781c9189204a4078804f0112145c0e4855100c603045be805708da4d840618351276a1fdc3fc8803165203bc0c987d70ec62cd40938b8905b601ac583860909cd04a6389806300720a4448440c181e23ca414881c910061d8c0888089009e018c1d18351276a2ca407780c1025212740358b2902fa1cc4896860b0cb60cdc880909122fa40221d1c06308da1cc45c0429189f61c4c031803922be2482078c1c90e26013c031829101e102260e4804f18920222177c161221d02260ee806302220224177873103ba0444031808905de15442c287f919c21fdc0c981c9009e0d449da8b2901de2e045b58bb323cd0bbe2a885850fee0724389804f00c600e410a8903276a0dbc077843f16e60d5a0eec2ef0e620772177c1c90e26013c03180390523415c42b41dd8392013c62481c9009e05f401582810dd20774009802104d507760ee82810392013c015817d0cc2404402681630aad0a060318713123200e20eec71300c6246407841b18046018c0d841c98046018c4718713007206c63988b4681e300e403180f10362415c02741b1809e146401c802300c623943b88b4302c21f040e481b103ba07242a181fb11ca0a0459f8717168d0a068878b4120622d1a0c8c17d03f61fa2078c7311381039e3558938807306440278519004605f42bd855100c6039c01c8b4b125a2e640e68583171a021c5bd841b0aca1b145c280f108da0f942c283ad0fee1fe49da81931f5603bc1fa843d1fe6149467340878aa210d201cc0e70322013c28c855100c60d7c04393b5189203bc01c83f505222e0c23681850b0a19543fb87f91006064c6708763050218143c983d716f10a060278c4900c62e0c24f93b501de0dbc0e6835f0a3205f42bd855116da479c1d1852716f24ad41404291809e0d7c04393b500720fd40778c490a32154403182910f260bbc5b888fb11fe11b40c285850cb2195c3fc8fab1b064c2c34e83af0bcd0bbe9b082ef08250a46088855100c602242c287f70ff2064c6708fab1b064c2c34d869d09823fcc1c6841316e223ec47f829116c50f5e061812700d61532140c5650d8a2ca4078873b24cd00e602793b5021603bc624836f0a32008c0be857b0aa2018c1eb8b8b123e248c5c181611e5211b441287f9030a1a9434f8ce10caa196432b8f6b15261e5c3d08b2905020a1c9338039250e08e430387ef05c63b221ebc04f276a03bc624836f0a3205f42a880630b062df402b846d26c2030c3fb87f91006064c67087d70ec60e8c8718b6700d6181427343af852a0d5a043c35f009e1464011817d0af6018c5a485831686127c1d793610f922d040438b3e875f008c03185831686013c28c817d0aa21fdc3fc8fc519c23eac985869b095a44141ac81f907ea3fcc3d484c085df0e343fc84c11f564ec2148d1e707e6149c41940e78322008c027806301ce1eec5a540e786be013c03180e7276a415c4e1858312f60fd41488c4913750a46027849f0db64ed4077905706de14640be857b0aa2018c17789b70f260a444dc846509aa161432a87f915922ca44ce839c85df14048ef87b50fee1a6c0c98ff3074626e2073c023009e15440318b490ee21b6c0fd810101ce14ec829835908c21ac459f85011079021e148808685db2e242c18b94810f12242b283970976021c353842e81134c3c5b2402392b20224011424d88da2e020b8c79316ed0226394833b06a9008e01181c30aa2018c0c8824d02e240449a5815501120762126c55100c64c342c287f919c205c4971901082e3070c0b8814881131db46708fc50ff202249b0877483671b041eb4089a0d22712011c04f12aa018c011918d1251008e1d7804f02fa07ec410857b00c614649e7802301121f0429a853f0a86072434b903903620bb48c682ef161e1b0c36884f70e0e330c7478e63049a32da044c06309a5008e28c81fb02fa43e40d980890046492c0e487c08047008c1c3866102dd0ebe027857d0ad105a6006801902d10bb69aa875700963712148c6b7212d013e9cf8063009e1ecc041c72906a9013e9cf82ed00c628a44298063231a285c0e6808312ee21bc436857d0412160c510850b009e428450e85650836287c23690470fee1fe47e28871220a1a6c1ac91a7238d013e031857d0106) (ReplayFast.packedGroup 6 0x138c28c86c90d9e1df40fc827d06e240943f1820886e3080c027815d0e3e0c441858e40809f013c6ce41f986aa0d5c15a824b0dea1b2412c83470f7e1384373877d0e4e1b3c28c84e306e2095c16581f9040647aa1b8c6f50a320dc2177c6f500c610545848b0705de2c121b8c37100c6282c5848023085e2ae21b8ca6314d23d444f7428f8b8e4c72125c28f02d6146437a90e7002a0a3c497824b02aa0d5c15a82af06aa004c37a87bf0dce1b5c34d85c726524c749398507080a0dc439387cd11ae00fc13e8be704ae1054531882514c90dc61b88354882b1bd403184b316110a3e285824b06aa004c37a87370d6a1b5c2e3828e84971bd439b80150496176400985bf0c2e169c35c90e5080a0d547ae8675079e0d5c15a82b90d8e3fe41a3841911324d0c2538421082a4e92253c14d02de00fc0b5892f0d9e17640aa86f5094e18341e1827509ee0b2c0be819512d604644bd87670ec213f425f84bd2666264225fc063037a4f644e144a78dea1f3c5f384a7097e134e01185d2897f174c55391a51565129e37a84a7096e12f455385d3234a3f2c1b0877e897b2a0453f91a5150912de193832914b9129e37a8063096e2c245c38b91094e0ca43518ef4896f015c8d2915b0efd129e5848b871722090c6b9424b8d8e092c1aa86f50e6e1bc435c8ff9067e1c9a125c01506ae0d5400986f5094e2ff412587368967018c02b915b157112b637a8a4914ba29ac5348fb314c9129e2df86f5091a127639b86b50dd912361aa83710f7d122623f8c3318de0c1c632447f88fe237c61e447f85fe0c3463444578a321b5a1f7c3ef1abe0c1c6aa43ef85fe0c346ad43e187c23b6c17f8ed487c30c341838ece81370a7439e870f013620ec18788d487af0c24720438f871e0f5c78183091e2d0f5e1c7830f06023c3a1c7cddd1b920c0c6e8438b896e15aa1c4c30f07c10e1e636830b18290d7e61b8c390a8d0cf67468ea706063a5a16dc6f505b50c764a5894c84ef09dc32e846708da2ee213bcbcb091a11cc5d642199d560a9c69c42159d8e350a04dc835230a3a1203dc03f25f1004e04d89190136004c03d88b112421cb44949089111501ee04d83ef00f5049e19b82768043190c0624013813601ec009890900421ca44944021911613ec01192471161004e009809b111601ec01188b10d521ca419e88e71251004e04d888b00f6008c458857d0042004c10a821902ce1e9c10181271b1e0c746c4433d9fb612fa04dc09b07ae018c807872d114d04a628183351969026e094809a865f06ec44b42b19e52401c23f416989f64cca094c73107ad026e03188a280f718dc397809b00f5049e44580210026059c43689b50ae6248480889088137026c31b8063201e1ccc451409b9252018c453407b80b6222a037c61f019100ae68d8e371c7a0adc705401f84ae183c36b401b802a005c0b440158036005403188a08037247400ac777002a1fc439a8488802b122424e8129002a2164197835f10a10056244835f091212b403d88f908ea1274037857d067a005400d809b0056081c655847b003d01ee24e850300f604a4953832f10061d8c24484ad067a0d7c015838b07124a14077857d002a006c04d8387040e22dc0378475056240840938ca911721a142068cae825301ec1c7854f091212b424e802b07160e2449e8865125a01bc23a91c90fee200c7b08763250a03bc8ed835f119604a41bc9314871f1cb4244407b80f6122439884890e5a25ca03dc48900560e1c22b806300f63ad4452407b88ae018c03d84a7104501ee244807b0e62218203dc45700c6224c03d8489071e0d7c45e438f893a15f419e801500361224256809b070e12cc037838f19520d7c10344b388ae018c2448891095b00ac1c38c4a88af01ec244835f116901ee24e850309120e1c1978859124a19842b7890d1202496c03d888e865f140c1b2931f2436211c38c865508ae0cbc23080ef0ed6161a24ec33d10de018c433448b8e6e1af49a144899142018c48e433d89120cf403188a5201e228439688a8867b1224492833d111e168c2d285970fe2008c45a8fb1037a2394801843f1259122639983870cc21fc4245849d00c622d4486872909111276399848b0fe21bdc441882322b222a439588a089171ccc3f8854b0dee00ac9ef80231152208c27d87fd1892221a244d159125911f69bb858488bf0ddc2878e1a856300ac23d866708ad03ae15880ea88b30d84418443f8d6a069221ec491263110d628e9054818b0314536442f8656467a209c6db105907de10481f687bb1ef43e181931fda47da1e9c3d307ba13da208cb7500c62a521fdc06315210fbe011888a87af018c44f4217842e45ca1d1c0d707f6217a1cccab900c629221cbcbff17f5013e0278d9087070c1c6f34131827a04c422c808a81bb127c2b280dd25550bb62478b5685b7016c4fb429182fa448a060c0df0aca0302142c565096504e6082813883bb077429189e0850317ec995426b9316008c4e7423da6ee48720eec571174a11c45dc41b78b3617ec35b89c8810b02140db41d79562117c53941c988e62b9a0d8c62523650646011805a831711cc54b4175a64a0b5416785df17ce4dfc00c8a2c82e3165417c415b88ca2a92094c50302ea1d1c8da40f182aa1bf426040c39bca0c046f340c1872e12ec2fc848b0d4e))) (q (q (ReplayFast.packedGroup 6 0x3ce28c804f035e1f9c9b886d681e30594541805b02ca2a0c0798b9501e2008c38a40f382ca2a0c07880f300462b640de8f2706da1de4670851b19322e22079c0f302cb03c41b1806301e205948078ab282cb03c40c5832700c63f2c1be8aa70a3a404452b8155042e27e40b28128842f07f4078828903f60cba0fec0f1031615f439b806313b227e42c087f7206607f2062c21701890bb617680c481830304062403980720312214c57101890a5614a84288bd717ac06245298a5203120bbc1770189109e14a84268c5b0a5486c428d851a03120e0c1c1018901fe03f80c4873b0e74062462ba5b60312312d2a501890f461e880c48adf15bc06240e181c20312306c295119d04b614a812c8c13221406240e3852a038a288c2950a2117e614a927a8ab7156c06245df852a4daa2eec2952029169e40380c480930a5402445a5852a450a149c2950525168e93380c48a7f14fc0624597a5120312273c4e70189164e85280c48b0f0a548be454d852a2c0a269cf4b0189133631d80c4856b0ad4062421d843a0312115c29504550ae615c80c485670acc06242ad855a0312157c2af01890aae15580c481b303640624225852a0892113c295044d088e14a8222898f18e4062445d8c8a03121dac2950ca10aee15d80c48763192406243818c8e031210fc21f01890d9631f80c486a70a541a940d581aa031206dc0db01890a2e14580c486a3192c06241e387622a9a0c5c6f50ba5037e06f80c481e7016c54140f190562e5a05dc35101890296052857d0e661cbc02d8a83156a403c3ca40a58026146414385d303c61ca435a87950a9e05a403181bd122e246c4078b8902f23ec45a3818b26a2424c3fb87f90326338484281db02aa057c0ab80a526864cbc2a68b810caa3fcc0798b7724be43d407884cd076a18ac31680ba831705a403185d30f2a06f42a786b50dce14045b5818b051243bc75f8b81224a2dda0c5c0630a022dac2638fb1168e06f44078b890d6a004c8628b7708ba2e0492f90470fee064c99890f482d3174c3ca8169154e2a0c2a7836102f20c9c999845906fa140434d87c315163fb425d9047152e062c232899308ba2a820b4c5d302d22a0a0f1c2870e6e174c0f1901106ca018c97b4365956a456455341e38ba605540f18a83156a0d9428e934083c7018c0f1836d172d0b768f282f90b2a166c359860d08ad0a1e0e982870dea134c56c42879506074e03181fd156a295c39489550512018c3978aad0d6a161c53386e70f2a05f41ba81d30e4e2a84958832710060e043e282dd204e031453a8287169a164c28345878e522554144879502fa0b7c199838180c61cbc35a8aad07021f0c7f692b126763ca45508a8b24d22a9a0fec1fd00c6295c2c38993065f018c7fd87c1065e29d22c3c7130f7e018c3998aad0b021fdc7e28ffb20d229d20fec71300c6295c0fe87370b0e03141a8806314ae07f455681fb14ea0a2483785808b0f018c52b806303fa2ab40fd82890b02200c3e282dd16bd16060318f2926c24cec5538a9726962a2a2b9c5630dad0f861f08e711cf20c0c73940dd935a008c4c1409f903e027a00ac01501b9085e00a8216818300540604291802a0a4201cc015007115c600a93888a53005429443ed802a0fb20bbc01502ed034e00a80d2819f0054067407f802a01fa289c0150a2506fe00a81be87eb00541fa456f802a1602070c01501c107ce00a81f28ad300545884563802a40122abc0150aad156e00a92648117005404544d1802a13422a6c0151fb9152e00a90b689970054265453f802a435229dc0152239149600a93268a470054811441b802a106a27ec015257d139e00a8ef689c3005441444bf802a235a25ec015210112ce00a8668894f005481a449d802a1baa246c0151eb910fe00a8826886300542d34025802a009220ac015091e159424f92ca879f00543ae4153802a068c0a9437f82ce05ac02693d086af1bd4385873685df1c2c046425789e6138c7e7424b850e03120fcc32912bd07465688063149d06669778b8e811b066404686f50e6e0d5435385c7002610fa0ddc6b5225106ce00a84f701a607ac7aa4199811a092c1ab82b506aa1bd43be931b0a1613042e4849c811b092c1ab82af06aa004c37a87bf03f215e404681bb06e641f428389df02fa0a3c19881b50d6a1b5c7fa83cf03663e5c0cc41bb802a02343df857903f21b9c1258357056a0ae41aa80130dea06ec19f8347051e1ad436b87270b7e17641e7861721ca169c20c82f303a20814027c04f04ae0c2c49a42579c820c446f341d1802a17642df8957036a01440bf8c128377005404687bf0af207e41258357056a0abc1aa80130dea09643c093290b3649cc35980c3040a12343e681bb03a2073c363903904fa06d49bf817302fe095c21882ef14ba12dc2ad8a48818710541bf80c2811b092c1ab82b50dea023410180f7082a05741bf83271bcd10566c78d9105fe361a07bc357056a0d5437a833f051e0dc2046c1f90f7e092c1ab82b5055e0d54283828f011a03dc1938e411bce0c4402740f782ba013a046c357055e0d5428386e7056a0ae400986f5041215e435a8ff5002a185c0e686d70b7e17649d483cf0b4e106407b82f3082a18344058025011a014220ac0150262014485b855683f300543df824b06ae0ad41aa80130dea) (ReplayFast.packedGroup 6 0x42c0fa438186de0f4c2638403016e0e021e9c66714010ed63858355264a1c2c2bd82af00261bd41b781cd06920234263839f18164334624810b020e100c2a3856b0a1a01ec0fac1f503910e7e04681eb070319dc16a41d78dea02840eb806314461ebc5c941d78dea075a1bdc1cd0af612948518f910692461a16fc3070622371a150c5990a1a0044335913d0d7e13020fac59b0de20f0c648834e82631bd41b781cd0ffe060c07f82af0572004c2988533069e479413582d5059e07d419880bd0cf22f9c098814084d71bd41b780ff039a1ffc19d808b055e0ad415c8013020204340f5882f092a009c72b8e0f1a4237b42dd80a704fe0c343cb8e3911b60ce411c8cba842703fc17c417786aa1bd4046836f276e3fec62484970afe13fc30b81bb06ad01ee284849f06aa07341b7857b055e004c03d93b502fa0fd40c78533069e0724179817683930d94243855a82ef004c2ab91e503c101ee1b284c70a12127c1aa81cd06de15ec15782b900261bd43ff80ff09e613d40c18177039214cc1a791e500f607840d983ec80f714240b3807b096a00fc34183e8839314240e6836f0af6004c29185f70cc6179416a8233105e0ce47c382130c4505de838836f0806003c05b81770b3a0cc20c7d07106ca131c0e6836f0af60abc00993b502fa145c08384030a46166c49f878502d314f4992834e820b1f341ab408b8dea05a4045841101161bd422e85d2811705a415080c1020a022c0e4818f133611744d041c980c611b40e4845d1541072623683fa831f05a408286f504d6041422e82a100c6264a045c1050116118415786f5031e3d2408682d508b60dbc0ee802106a9063e0b482a101820414045818f05b211dc0e4899a831f05a40458021031d05a615080c1020a022c23082df02d211cc1bd8f490ecd0dee0b4846508e60a840318105131905a61508063020a05a416f82a10182018c37a84670ba62a7c8388a5485bf0a8403181050dea0b7c1bd847115110dee08282a10dea0b7c031899085bf11cc23787608543041437a82a105be30ac239881485bf0a8437a808b020a09341b284c700420b7c1b0c0130dea2a041aa831b00b50b7e37a824d002611cc23289c3137641c44cc8355130e0c6c38d42a18dea022c082824d08ba00845ba89b9073e11b45b89071031d0936150824d26a50a862e98473138109362e9824d08ee2dda126c24d1381041608286f50ba60a84060810501160abc01086f506aa051437d42a1820a1bd42e981050dea1cb40c5c05b15010416045870b06aa0b7c157808b0e160d540a284610572004c37a84c706ca063c18d8465064e041440d82a103161c1a193c7a3064e018c5c2908915a50c9e53e80c114a1063e22e801306aa131c1b2831b03a203040c7431b894e4cba16fd34501e10b664d0847515bd022e045867701e10b5e0608a8085130dbc1aa408b8c2e004c33886650e161c8c392872105ae110c04590e4834f1bd455d80c11611065e8ad805682cb05ac0cb8337034613dc7cc81748117022c37a85d30e1618a4046879505121b2c5cf846d02ca12ec5e2408b8e161184009808d06aa029436586d30da2163c34c833905e60d1c04581a70a7e066216bc4610dea0ec42e385bf05ae118c13b80970a2a025419c86d683331bd40cc80c10ba62b7c2348aec85af0ec41c084ff08c507f637a899f018226fa0efca57038b030454141b980c625d20b4c6f51321056e7c885c9076903060e0832702f20d840ef80630dea05a416b843505b229ac16f89fd066e030410289971c6a07f41bb83410e620cec7058ab719a606e42a7845920020714350819a818305a4031832705ae10d416c8a6b038205e41b08013199a4ccc7e5837d14ee140455587c301762a3c0608fed156e17cc54d815b208d0b7e99182d685b30c9c16b843502d2018c16f899705b21faa16fc32705ae10d40b4836100c607f416f837b06361ef43e1851f1ec24cfc7f6881725b22a942408a8e85b30c9c16b8169086a018c55a83d3151e025411c82d908a90f4e193933905af05a416b43cf8c0e0cdc25041698e52018c37a872d02d107060e083af077f1cc40784375812613f216bc63d00c61bd455842a185a60d0416b42738b9a010c98083d2844f124495942138a1644ba0e3c2031bd9044e35d8cf90226353a050cb4500c629ca00bc0170cde028400b81c18e520eba050c01706ea04040e389550426037c15582b5059e10540e085350a86028421b854b087e46e43ab41c18202084c2bd87ff019e138c27484f5043a4dfa0a1c7df1dfa0a846a9404194fe008c5c3401781e2084c2bd848f0202050c22e85a70bd6070406f80410ba2050411380170262020404b82730a9612942d08f7d05da159430f87110747158c1f2422782861d5c2d34143891e0ebc32081010082084c1d1854b028607ec3998c0b06a5005e2478213002e007406b843b079e05042b283be8287123c08080410426050c0f8854d044e17c220ac0d703964c4a0a1c48f0286035c20a44858c0e1a22023c7d5156d01060238041028110563138964877f025c7be42278b96089c22e436386aa0aac377432f995e38f4692827104c63964327885b1c05085e37a8b75170e2e445c9855316d1062e0a18c2d028100562b291e1090a0fdc8d583bf0aee123420a80152575059679486a32531)) (q (ReplayFast.packedGroup 6 0x359c77d88011dc101ee6da8d0b1b7e029c7c440799a6639d473f8da91d4a3a9c75080a7100216b421c838480bb000422e835706a20ae42948354809b3c741888dd880430d1c0a882f4801312fc1aa4001800219dc02e800100f6022c37a8079242e00243428e1e80130004342805d001200842cd80791fd609741ce85a304d21bd403d9217029a0434026833702cd01e6000868500020024010872d0d26166c02e807b01160abc15a82b90dea03f419d833f073a0cdc10180fe80430174004800106ca008403d808b055e0ad4009855b00f2068449f82d5046a178c119932506723e8417c935d0a3200740a787850a5a15dc087812b215a0a3c3428c39182a0c4463a405d800200841aa800100120174342801300420d942b786931272156c98e808b056a0cfc2d185e31f420be40a783e5070e30e202ec0090002022c15a8685020a3e8407b82af000219dc02e82b501161a14082803f002600240a6802501f21a5422b87ec820b04146d48ea7061e3a5a082c1051bb60c346e7410586160c4478a40fd8a1e0ddc78d8dd506223a7a07bc0010d0203da07cc681000103de004800106ca008403d82b5002609f434286770ade03dc3c0931d0d261b241aa80010026156c004833f0b464d7438382351f420be41f5814f215a14b494340f78dae115c285816b01ed0026000868500110246246834e80130004010807b01160abc15a82b90dea03e41aa833b01fa2cb408280910262080c102819d022200240a28d331cea3a5c400825b1095051612882e50f421e7446d843904163b744008d62826303e407e82b5011601ec08288ab01232cb4000802106aa0cec03d808b055e0ad415c86f5242e04340d181c71c1e348440080910f2d043603d808b056a0ae400481470dbe37b4725886904a216f43b380c101d9041637a8e7f1dd20bfc77792171c3d03f604582b501fa043473f40fd856a022c780800100420d5419d807b055e0ae437a80fd1a6639d46d480a7100200c43cc84391ee61e746f681050196018c17340fd81160cec15782b90e7e04c41828ed110021e5c46d868101f904c619d808b055e36d4400879711b61a042c9410d9dd20c146df41058222047c10381a9001103f626d871d0b2503e60008681056a022c0868001004201ec15782b90dea03e40bb820306aa08140cf833b022221d41f0833d07de212c40040f9856a022c086807b0dea03e473f8ea5067a097c65e81a3038d03e615a808b04a600041b28021002603e42ad83550026123488b40f9856a022c086807b0dea17840a28203033e115a04bc1a506a900061ab82ef0002041403d808b056a1bd4365810d012e071c0cf8dec812f0ad4045810500020bbc36586d30d86043404b819f0289025e15a808b020a000438582ef0d96043493982af00260d540b581a50df214d4962400180021c2c1ab86b5265e0d52000c70b0b32041403d808b055e0ad415c80130dea195430b90e5275216a42e485c7012e03bc16582cd035a11342af8135026203e407e8133078a19cc088818f235a15e480484cf0e420ce419283ad09ca137c0c3851302aa0d5422984bf004e07240f4830719761e243c5874f0fe6000467986d5199507a60d38c9d00021d2c3e581e91cce3a8c42d8d3083d30e441c9914f09f61fdc18a81930d4611043d141c9839232ec6968e631d1e32dc4a08e8a83931e243a780011949025e38590e50b8e172430b93a90b3201ec15782b90dea0d5c3388493092e1c943918515059e1b5c04b813f099e1c1c19b8202812f025c90941ada48a126a0d0c5d90bb60b42082c10505ee1c2c939413184a604cc11f410580f60abc37a80bb068e0cfc1a49273011a0414101819f264a0be400c8130831f0b4432990e4820b02ec046927306920cfc1a3807b01160abc15a82b90dea4c947d082f900320414098c5990a320cdc1ce82370c2e439416785c90b8e1304229857924f9041693982f9003a3e84992808d067e0d1c19d80ff020a1bd41ab81bb0d6a4d0c872905d092601c42b541058d96023207fc6f5038e383c70f8d211b2e200418887971cae024646d86cd09b6394203dc6f50e1601ec082809124e60d541b78ffb04250246385835502621a0c33c810500f61c2c00986f506de494c7fd8ffd275e3f8c2d180ff07da041c30d849526ba1a5c1cd8090826319dc340810500f61c2c04582b50572004c37a813106aa0dbc92985a301fe0fb49ae91e51ca239546908ded047246c4135410580f61c2c0988104821b063c7538e8d061236a2082c105021a041c30d807b0af6022c15782b500263dbc1b781cd0f9a0d3c1ab85330c321bc41b286850a4624fc45582330671063e16f8f0d060a376a0bbcded028b38b41838e5682633fec1aa410580f61c2c929835480f71c2c157807b026205141aa836f020905160e68354826305140f6814503d207ac0868101026201ec385857b01160abc15a80130dea0d54104834f0a6614f4378818f039212540d08f00828b04c438582af06aa0dbc1cf90cc82631c2c144836500f61c2c157857b00261bd41aa81cd069e14f4378848d127224fc2f181450bc217ba03dc3b50e1615ec37a835506de01ec9398fa105f2007407f8c4906f615ac0bb82a080f70abc38583b506aa0d240e6836f264a15ec00986f507a60e042a3856b00f604c40be93b5035a) (ReplayFast.packedGroup 6 0x22684490730ef233843db906700fe1ac43bd87b102f20c7c1828321045a018c0de8c9902aa02141aa81d502b2000437a8a2717222e2c28c855103b602fc04480970c4a1d5c3078fd916f21eac30a89c316da10f40784097800213043ab86248113146437a8337001203cc74e931b0982081410e809321c209ea01dc1d502aa1bd41928329060200ec1918009045a03cc10283cf0e6d021605d9011168501fe0de80630dea0764842855d014202ec5c8403b895a018c5868ab921122c3a01cc1370575002601c800900760cdc04b91e51c9e4eb201dc69b002601fc0b286a906aa051c01d407f8dea002434d80130e120d5439b807f13e22a047df814714fd01fe1aa86f50d36004c03f86fb14461c040a38b8680ff0d5434d8013010a27fc8ad81471441002634d80090e121cb401d804300b601fc042c0f502b23ee4964877e80ff1cb437240438dea27c45408a8701122a1201dc6f500c6030437d89ed0fc2022452c40098d8e00e400480430d7a049c28c84a502f60cdc7ea814d00fe1e147ac821b02aa45b49e7801d0e5a08e434d80010dea19ac27b870906aa0cec04282ad232e101423d868911563e5c054810d072a00ec41283c700b62ac42578aae815337c46f585b51bc2066c0548d6e810b0004312407f982e307c17f8c1c8087002419b803902f63f540b1916d279e3d6400e8519010a1b1c15985cf04ca010c087873122f206dc347866b184a2fe460c8c1b022a3032021c7310aee0aac0bd84a50a3200048bc868f09ee199c344844b05a5002601c8519066e02143638013008601fc06a821d004a1cc400480b281ab146419b80850002004c06c407f802601fc28c8337010a0acc214827d011e465c05680b280870cdc01c86c700860acc13e808f23ca035206cc27d0576023c012873105160d52021c3370e5a00e428c80850d8e1a6c00080130dea1cc41aa824b0c4a47942cb821d260200941ba84bf01b206bc7ea87e7013209940b984ef01ce19fc2c586910d4e0d3c02187dd005604240b08d991b1a33f408a8d8882c3059c1808e171a32045471741099ada0c046ba40e786aa1bd424282d305a2118424a80ef016e0d641a1934d0a8e03a42a485850fee1fe47b08fab03ce1dfc66387e081b3004c1ba8519066e0214012818f1eca05bc43e86a7092a24e424240d58a32021400980250e620d5425f80b300021bd406a82b301b2030c32d849502de121435380e681671cc41aa828b0dea15dc33383ff0212134c7a680bd21760d0c27984e51e460e2c7ea4097816602942e7869b002605840c386b5034240443538096834717b40ac81de834305942f681e315061c0456c41878e121efa0b0c0130dea05840b540b38072004c37a818701660586354816106a9061e01c80c30d8e004c37a8519010a063c88f80f71156126c24c81870aee0fdc41b84290846052c2a386e70e0a1cda0c7cf59013205ec7b29234830f00e406180010dea086c304843306aa122c24c4177a1121d7a0b3cdfd060237ea0b2c6f500c6030452a89ed1f7e1dca059c16b018500e638486f50072004c1aa80b302c31cdc0a3c6b506b502ce1aa824b0dea08141018093066e004c30e80b32202393c0a386f90d8e12fc025827c828f00e43df40b386aa092c01c86f5040a080c000801302f6139c8f28625043a12fc37c873680731bd410282030126146419b869b0002004c303872d04fa0aac15985cf043a1cc41aa803909e605ec0ca817f08aa009429d81390b1e118433f8943080242b405980e926ee11f441287f90ff605843f28fab09562a3466383e281d3016c08e836081671dcc0608217047a2e3201cc6f504060cdc10280930c0e09f410e910126da173c15583cf0a320004009835501663d940b7843d0d4e03a43c280390d7a1cea074c2810a7210c2059c35506760cdc049860704fa0874880936d0b9e0acc15583cf022214640c38239000200640e781630d5a06dc348868f06c60b2416382ed1d6e2cb487f83c30e7603a40598bf71812300c600857517c903a663b8c531822318c4268bf4816702cc053827f08721e741728c0f17da03a462f40b398ae31340598bea828b07fc1024131866e115a08ec6f5155e403c558411b9a5a0c0c69b4117833a0822089ce09060e3852086ce2b05fe38da07fc11d022e320207ec11b022503e667c81250cd903de37a935301820b6437d40d18ea648946ce408b9492030452e40798dea081c027405d8b1a122202bce410706389a026c035101212a43e8875901a2018c02b8b868003000426683b106a21174009804d06aa0c6c1ab404d800211741a883b100ba013403c835680f715dc2244079802615e4221866f093a128c03c8355068e1b2c100404d809a017400084cd07620d4422e801306aa0d5c25386e7034a1b2c88b404d80ba013400084cd07620d4422e82af0da20d5c365835506920cfc1a380130af2129c18d81a50da6128c20c889902c90176000835108ba0232028ce571c720c346f6404d80020d4422e804d0da20232026c00108ba0d44046800108ba1b4c3658013076213341ab84a70af2101404582af056a0ae402e8721088619bc33882010946008420c807900a23dbc19d804c80a30b2c9bf931304d208c402883e7004a053c39d407988423e9a026cd0904a601e402685b119761e0c21c807b0622)))) (q (q (q (ReplayFast.packedGroup 6 0x29404f4079891203d4050801b26fe0bfc18b8e6c80bf17042e285950b22096409082f705f20d1400c805f0cf617fc0f2405f8b2a17142e0812104b20bdc99282f900be16fc1a280d5029e170c36786c10c063de403c8881036901e612c834501aa4c9403c80bb03f222fa03cc011003a0ebc00986f501be0dc439b856b0a42034a02fc5c50b7e170412c834501aa053c00886f501c602ec39b857903761b3c36086030c02017c0da84f700f23e5c0fb41218efa0bdc12c404d881a013207ec12114f903d6186830301f902ce059830f06023bb2059cdc3060636ea04bc143061e1f646d7405380a6356c1808d5e80a70c3c1848d548067474404280b300a61f6414d89451aca35ac18782a90066322407a8d3b048a025c6b4811584e2177207ac26301e9014e04280b323a2351c3ef8d0106120c3c69f82a9006603d4138826300a502ce14c82a7016502d619f81ba81673b9405a8db7084e16542ef80b305520c0c7d08ed28167474476f80330166333a05ad1d11dbe0c3c1848ed91da600cc66780f5016708e413882631dc6025c75640ab816a02ac06a40af93821cb40578999016626fc4c38551138a045490e8b3d13861954398824c816727144c380af13321ccc05940af805e1cd44e04073990631ec1878c8a80db01b405781090ec2018c03984b88243018c551900f1549046e2988e1c821b2b742aa8ad4817302e44e28063132d04260dc89768173042405c810d0046046c3b389c322b60db428d897a823704240868115804642243b3410d930e02e603180b90e260efa084c6f50e26016c4c840ff893e129493c40c78c26031a07ece871862006a07cd171098503d61118225002205c2079c60524c503b612081aa81d7004c29240e7802615ca03ec50b00f903660fd829081af131c14640d5853a0aea063c2470ac102e68078994816742244e1406d822202bc031806c815f031c1fc4069815e084403480ff191d02be07e80f8815b0d44219406980d21aec10840a9865617b204bc20d0f221fcc2ea85af18b9021638483ae80ff137431040698d761b72029c29b043208546a2806918fd00fe39483be806709bc937402f937e008c4c3401b864a006c0198259005e01fc1d7832504b2006c01f807f006611fc1a9816b268e1ba4330856700921c2c4a8402f833a379200dc3250066006c19e8cb700fe3a5412c847f10ea096c0928085012e1e3c0178e911b9613b41d783530dd20d041a582951d123a2c1bc80ad080d00be264825b080a10ac74585b9005e0f2c1c887d10ea2014c6c085111bc9025e192833d196e21d4092825b063a25440a082bf016a0b1473185f91d2601542eb834105f63a243ce837905d1021604283250066006c19e8cb710ea049412d807f04b211fc0548097063a254405c80af01663a2c1d584b50e16056a059c409024209f44d440af8c820eba056c42d0cbd0216192807f04b20214054c62d27ae23843f680af09760a142828dca810b0c9403f803305de254200dc32508fe096403f801b0066254403f870b075d006e00980850276006c05484ed0992372a054c0d70846105c21285691b96052c2a3834d0525021631693d711c21fb420f828480ff0c9403f8097055a0f8443a825900663a540008e910b661bd4054833304b632dc05682e702220212056c6130f3a1e7c21c87f50dc618cc5d18d8081530c9415683e110ea3a540008e910b66096405487450f4a0bc2054c0011d223cec05486f702220d54172833b270e1e72054c0011d22184c37a8633080a345c6c0884d016501fe00080bf00fe0aea042c1171bc901fe01980011d223a5437a832504b221d403f8e9301523a3c04280ad0e8a1e941738111023e02ce6f28117196d02b63088e950b660964319836b080a102c745905f06790216192887506f23a24042834112b502a60008e910c2216cc17e88110fe61fd43d286310dee05b41bc8e8906820d5204ec40b024602a41758063013a1d543ac88130e8a2112054c7a10f3e204c3fa884480ff00cc03f408581820cd40e985ec80ff0b0c1608e890632398a019c32500fe025c04280010f1a0bfc18682591dda00cc2db824f23e61e247b980a9016603b405680631f163612059c6f5023e38cc08b8cdc815b16dc12791f30f123dcc01986f501da018c1bc809d1c663c1c20583a51e1902a62db824f23e61e247b98033022203b4031809d1f1638cc2058d85026a3c3203fc08500021e3417f830d0dea0c9412c82ad0f1e21d41f0824f00fe02cc1aa833b015204440568d85025e38ca056c84b1f4502a668b8f1f015a02a46c287ed02fa21340f8819d19b902ce18682ff010a00043c6832510ea0ab41f0824f00fe02cc30985b70dee18c2059c5b71032207421c88db0dc600b46c291d519b901fe04280010f1a0c9415683e10c2621d412785b7080a02cc1aa86f700fe1a2a059c325080a00043c682ad07c2184c43a824f0b6e0cec001c6330336207400188db098902a61028e32810b0bfc186832508fe02143c78875054a0a5c7878ed501d602e4110834d0839021617f830d064a021477640a181420c3417f8c6a814330fc1818c30812f0fbc08d408998e20c1c61a408585460fba03fc819103a10e446d8cbb00060a0a01dc063037a41cc3bc8ce119321edc833807f02aa02143bd87b10d6205e4044803b02ed) (ReplayFast.packedGroup 6 0x1bd42a39043088a07740824021a02202ec30585fb0dea00cc01a80210ffe04040f882ad006640440c880bb06b20af413a83df027a02b402089f8806b00cc0c8857b00ba004c15d80db01be00d401c812f027609d439d89f90de60d64020c1d70e824ddc09440358af613dc00984bd006a00840f8403583de019402b40338dea0824027401d8c161bd41a98345067e007479a90cd006600d40da8209025e026a01ac12d013500ce1a9857b006500761a98347068a01240a6804106fe14dc2bb8397006a06649e7813b06be31b400e8c7280931bd404f81451fa901061a98033868e0d140194017801e1b4436086cf0d8e003402f80490082022424482590c1617ec00986f506aa0ebc39b808d01d6005c7fc850709c2006c101819d04ea1cec25983fc80931b1c368800d04b2003c2fd86cf00be1bd402480290a661c3488b8355075e1cdc062850680931b1c368800d04b21bd400d8195040500d637a8205184e305c1868c1e801f003c02083548067009c06a400f801e03c2014c18102fa2122013c83706260124330401d861a0a7c62d400f8d824cbc36887290d821b3c363800d00be1c940078739039a0ebc2ec801702d211e4046801d08c2141c00986f50576009c273842906620ee413b402780260bcc0d2401d839a05a42838579057600640a6814f07aa041200cc0130dea139c21483310cfa345c0824017818a0d147fc400f8e4a017c3688729011a0ebc36086cf0d8e003439c8579002618941258443268608040ba84a305e602ac05184e700c1003637a937100660aac01480190eae4dbc008804b27a6003c36386cf0da23de403f81b5035e13bc0be80210362081405d833f001a0b7439b8257016a114c0ba400d805200649b781b1067e00cc006920d0cf6168a007c01d00324dbc006875700660acc00082ab26e2017c00986f50d9e1b0401382030af6003c343867b263217d44b08141100a0f0c2a0400f8d8e00643ab936f00963de4360800f005200cc37a8021264a06c405d833f0e6e44a400b856b20b9009e36380190eae4dbc0258f790da20074088802700660acc155937100021bd401a8d911c16346c71e8e371c82029c0264035806a36746588e2502ba096c0c4806313dd00d61878cfd1b16366c6ca80a70c26103406687550eb23dc43a28742803b00649b7804b0eae00a401982b300020aac9b8805f0dea082400e86c70da21ca43968f7906aa02d439c83c503f21d247058d1b1c7a38dc720897b0c261a8c31a401d8dea082400c936f00961d5c01982b300020aac9b886c70da2007434393190e6201b41aa8073194232bc654833b041d007600c802900661bd439b80bb036100663058029264a008401a8033043a099c155937100261bd436786c10bf6181c39b870d0e0602ec7f582f70c9a0bd4880859f00320074034806f078613dc069920706ee080c610406f8aee13dc22882d280d319cc2bb84b10a8d00d6019821d04e2099c01482b305564dc402f8013006a19ec2ec87230e4a1b1c36787290c160d541a38069264a01bc179807500f6113422380bd004a05fc2c4807d019e1bd4101813f023225ec0848767015e0ac40fe407580261bd424c8139059d01be9928579002612cc17c8019029e44e2034c57900de053c0098069105e0b3a034c01300d204e437a80f7040a387c72188691c720de4057406fa64a13dc7cb90cd00d3050403480558ece03040574053816e0b3a01ac029016a020a018c11b006a00c2014c02900964dbc01f835500be368c37a86c70d9e1b043038737002603ac34c81a480831ca4078403581920ff4335816e80634db49a3806f02d500a6368803305660004155807506aa1bdc3848053071e23d4053802900c6404401a92110f2e1e6421c874d1ee600c402a40358566014c000838f055623d40538613006a025c020860b1ef900d601a8084812f00041c782ab11ea184c1598053014e1d5c9b78027008202162da840d1ee901067888dcd06123bfa014c07506aa1ca40428191150e00cc03a83550e1200a437a9011008231145404085806601d41aa870900521bd43949011031602145258a87241229fa042c1c3010a2b547948f53193102168ad89f480eb00cc19d86c700530acc00082ab26e2014c1c788f5014e184c9c287970f321e6c21c8f710e9a3dcc3a2803100aa325c6e98dbd0052047c3a180cd1b9a101420583d91b9d0156000838f055623d430982b300a6029c9b880b300aa0c0c64a825b0052047c0424055879200a408f80cd080a102c206840f07b2375a018c2ab11ea0acc02980a700020e3c9b893590062025c059830f06023374784825b023e06243ab807504ce015475c40978566014c0188001071e0aac47a8613014e4dc404b83c91dea3c4408f80cd080a102c1ec840e812f00c4053937106123b9c77f8cd70eae047c11c80858196018c170403380be04541d7860d04561694042870b001e00cc370838f00a60a9c0598952806702141548033012d02861c483b280a7014c1db408981420222071c2030035015e22883c28037015c07a8df505fe028400d409f8dea080c027405f8da2017a03cc1c5050d017e2fe85c10b8a165402f8fa10b221b3c36086030c0201e404f80e30bd102260448c6681c7122443a823b1cbe09b412a9382813f21d403c8489186a4dfc72f85e90486)) (q (ReplayFast.packedGroup 6 0x8742a581b300a64794081401580221bd401f87370dea2d341aa40118dea00fc39b800b0026003400884e303d606041aa83af0002007c3658339002a237413780d101560d142a5803d0575007e35a86d723ca092c28340158dea003401f8737002207ac1aa83af0d6a3fd41658013166e087413c40118dea00fc0058c0b06a9002e052800b00221cb40c8400b807e00441d7800106aa004c00686f500160154012873700b6146401183270aee007c3bf8015010e127c01481d0803f15dc28c805b00aa0ebc000835500c6004c0de915b1d7e052424f801f16f600a62b282610d8a106c23d930709a2151425f84cb0781008e02d83af0046154423685850ff23eac3fb8fc51ec2018c0c6877f116622bc3f080870d62436c84183691b05008e02d80150742065a00ac05b00c61dfc014802e801700fc00880150016009403183af1732007e1b6803a80170294008800b0e5a016a005c03f00220ebc2ae8015037a00041aa8063001a1cb400f800b101a0c9a00fc519012a04ac27984f109ca13ac1de8023250e136461d920b161d002e2ae81bd00c64224493892b16de05e4280846923be424c898856d0ff203bc0af815706b2338412581db05aa4b940054015807e00441d7800106aa018c009800d0dea1dfc56b88b3115e15742c18773014a1cb43f086db0d622034193824b002a1d94280846923be46a43da875b0fee0d6434e81931f8a436c32a86570cb20b5423585e6802b12440df868903a2195426a4011807e005406080110efe403c52d872d14ad0046008803f002a04743968078802305f401f83af00020d540098519003e00c49da810718920fd4019803500220bcc01c879301ca18944ce822924d601c201cc03f06aa31241b793b5093e14640be857b075e00e439d83e51f2e168a01cc03f06aa4ed400983f5020e00c428c81cd02fa15ec1d780010d6e1b0c35e81f3036a13048cb8f7f0c4900d6085857b002620bc8f282f903c216542cd859f07860e8a019c24b06de4ed40e688f7069e20bc29983d0806307340be801303f603ec41093b701b2144c19f8152803f146401f8355039a05f42bd83af001a1bd47fd93b520ae0dbc125810b02d2007c0aa8117033e00c4943824914d2469453140318496004c13e828125d2087c048401f807e0d549da80ef075e092c624905702fa0054009801f0a0e428c05c80fd105e11b41ee832d0062023c880403194d2298c2098a6a803f00fc1aa81cd06de0ebc1258169276a03bc7fd810b1892415c28c817d0af6000400686f50692007c3618337035226f494383ad0b4619542298031047e0acc3ab84330cfe01e2018c0dd14c20d74534401f807e0d541a481cd06de0ebc1258169276a03bc0858c4920ae14640be857b0002003437a81b5003e1acc35e86b50e6e02e407e846d00624a1c16582650132121406a89db092900c601f835504960dbc0e6857b0002004c37a893f0b46114c33f810505661744219401f82fa14640da857b08ae13dc13991e9263a16441e18483250e01ac06a801f017e0374530883f14c500be567810d08ea33ac8e4402995aa043435188391fda1f6c8a784ab08da0e347ca8ad2804f19943444015802a009639680a48047002409840158dea2a0401f8a850a9e0ebc000800d0e6e2a1c36d802314963ef44238fed06da0054057881709ae29e4193866701e50056543800d007e1bd439b802314960ebc1b68a8515021b6c7de88411f564c2c34d855514fe210c3d886b102f200041aa8013004a022c25b8321045a005453c809509b100565438a850db6292c7de88411f56155453f88471fda1bd4540835500264724234846f064e005453d40258496146419b911f0262087c359852b01d6039c49c80c880470d5482b8a8702fa0d540e6857b150a1b6c28c86f51502153c1d7800111122234009802f06de4ed4624824b021605a40778a7d08da06142c286550fee1fe42d1868903263eac94385550dfe4c2c53f869b0d3a0fd41f98f7922020f6c53c40219c4e0f5c6c8401d9c46349408f8cae803327c40118a22802f1d2470c8e3f1c162fbc68d400f8dea038a006c00d00be004c36386cf0d821b44007867b0d0218142fa873106aa0ebc246801704b2022488b8431018a00c402280d4802f003c39885f50c0e19ec1aa833f075e0e72007c6d10d9e1b1c0068017003a003c385870d0e06193405d8345003200a401240198c9a0d1c1a280bb029e00640108025814222fa010c4ef004e065402c401986fe027a007c017003a053c007860b0da21b0436786c7001a017c37a8355075e023439b80eb068a0d1c00c84ef09d2004c06a8021004a139c040806704e9009637a82050049008637a80df13b6081407b80508033053c0c19343016a0cfc1a380130dea189407084630031007600b800f0c161b4436086cf0d8e003402f80130dea00741aa91ef0e6e0cfc05a8021219a3e5c27b84a3034900861aa80b50c16012401083550a5e012401a8355068a023406a83130f0e15940194035a6861cea019c6f504ea0674049802581ee126c0284021867e0d1c1a2860b264a4e9427b844f1f2e1cec167401d802e003c36886c10d9e1b1c006870b0e1a1c0c394801d017600847f58048804302ec7f580bb00ba15ec27b860b0bf6004c010911b036a13e41e1808f006605440e580248067) (ReplayFast.packedGroup 5 0xc9c2f28549075a16143fb8f6103264b54854852703a241e419280191439003e2bb83f0800f09ec073813301ae043a002c011001600fc00986f50e6e174c2f6820105a20d6405480288007007c00786cb002a07040008239001600fc006801b05761e1c02283550fda02c419d800504d2001c089802300061f1c20284391f1a0392003cdef1be232746f085ab109a1f1c6b787970596204c0154005801e1b2c00a81c100020aec0058787003e08e40068c61004a00146f78df11bea37946f085ab0baa08bc309868d000e1f4a002c113004e396c72e85b10009009e18385bb1c5e38c4002c5d501da184c00240259bbe37ec1838e048037092c1aa400f802a070400f801100160024007801a802b070401f8355049600540e0801f0022009400480d0804b000400f8011004a366c18880091cb9009601f8355067600b400f82390022009c01280038b6e184c001402d9b1a0c2c1888e190d963892013c0270b6e00fc1aa833f0676007c11c80110016184c0198d930f8e1e5c3cd843911b61d143ce802d0c620b8c2ac806301820de4018876f13d900ce00f8239006e472c65d4027803e0044012c009004d00560e08001003e08e4008800b001a378c6f78d871be216ac012801506760d140d18de10c261f1c3cb879b0872204c3a2879d0c660b941718063006211cc6f6867f005726bc6f9402581861b2c068401f807e0ebc00f401b9fd6006a00fc01f0eae009200fc00b0022007c37a8203001a00aa012c03f06aa092c0058011003e1bd4101800d00020094159802b867247aa012c6f5004a002c0088203067200aa018c6f505ae1bea012c00b03f1003e000809f001e1e1c012402f861e386200fc1a70116007c1cc40298a061abc56c92ad15f9009e70a83111b15008e71883071cb9007e060842f1415006601f84610cfe0b441ac837d25a21ef43e183dd1f8a3fb451993651469004600c80110af6002c01f8013001a1bd41aa83af039a0004605824b06de0f4c274818103060ce4365801f06620824417821d0c4a011421491d7007a034407c91ad0692114c1dd401f86de092c08084e7059e098c3124019801600fc006801f06aa07341d781910dea302c125836f09c613d40c086d70d3647941a786d90032010c08e85030f6a011a00cc1910dea006416d89fb13fa153c7d7401f8022002c01f800d0dea005400f8209004619fc09a8b22804b0d1415d4023875e0004013401f802a0d9c0084015807e0d52008c01500221bd401f87370d6a004c0068355075e0dcc7fa90cd1e72060c273801f17ce18aa00fc373219a13cc27484e3235e3ce400086b50af6004c12585070576))) (q (q (ReplayFast.packedGroup 4 0x340078013078a001c00a91bf0032005c6ff4019802e383468f8ca91a9a3e0c1064017879a31f415b8ca0802b38846cc8e111a4639340538bb11a99004e00181c105560acc00f826f04c608e400680131c4238446918e01195a047c6a6921500ed004e00181c10556007c13782630b56004c6518ca1018e327a009c5ab0006070415582b3003e098c11c80131bf237dc68980a7023e47b2009c01f047208342ea91f4801f087410f8d25003a39647018caf065e216c1e2800780fa0ea2002c003001600140a68588800b0014001801f0022161c0044005800600fc00283af0555001600f8003000a00fc1d7821f0566003c00f800304c600440098233002a001c2878201093a2caa00ac01f0006099413182390022002c1bb82c9002e1cb4054400f800600fc1d782b3003e087c002826504c6012c008800b02d64d1c00782c7027e046402a400f803e0d3c28580ea800f38a472483031c69001601f83af02aa007c001821f0556213c00282b304720044009800d0e5a001c33f8939222e1bc4287837708be391468e8e431c8e16ac04e400780060aac16980ef007e213c00f8155043e0014242846105a20d64159804b001603fc0088013001a0ddc1a1881f02d61fb488b917f0a16001c361826f001e043c176822701920e9c07484311fde) (ReplayFast.packedGroup 2 0x1e7431982e5080a102c3a491f11c71004e6c68d9b1b2633f46c580131b2100567128e5d1c2a39046938e490027029c1bc8f932421003e01f8005000e0024007833f06a9003e010800f1b3a0c04719400f86060c3c6c74009803e004400440078d96000c0e082ab0566007c10e821f000209bc1318325000a)) (q (ReplayFast.packedGroup 1 0xebc00380050006007c11c800d00020acc1558009001e004c00a802f1c49005600a830f1c7638f42d68d1b1c16184c05382b7242238dc3cd84390e8a) (ReplayFast.packedGroup 0 0xdea002c0088203007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26422 : (runProg 6 (evenMask 217) (s26422,get4 s26422 0) p26422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h56 h64 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u90 := (R u26 Z1307 26)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z825 u78 78),Z4931,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1936 109),(R Z6056 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2668 124),(R Z7315 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z173,Z4120,Z173,Z173⟩,⟨(R Z1064 u23 23),(R (R Z5152 u78 78) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2081,(R Z6719 u88 88),Z2081,Z2081⟩,⟨(R u128 Z2877 128),(R Z7429 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4560 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1310 26),Z5312,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2247 43),Z6904,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7691,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4751 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5770 u56 56) u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z7071,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,(R Z5015 u96 96),Z925,Z925⟩,⟨Z1983,(R Z6262 u16 16),Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z192,(R (R Z4176 u56 56) u78 78),Z192,Z192⟩,⟨Z1105,(R (R Z5174 u56 56) u78 78),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2964 26),Z7468,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z366,(R Z4582 u96 96),Z366,Z366⟩,⟨(R u27 Z1385 27),Z5411,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2307 45),(R Z6926 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3239 128)⟩,⟨⟨Z604,(R Z4780 u56 56),Z604,Z604⟩,⟨Z1774,Z5801,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z7190 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z5050,Z993,Z993⟩,⟨Z2021,Z6350,Z2021,Z2021⟩,⟨Z2774,(R Z7360 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z261,(R Z4238 u56 56),Z261,Z261⟩,⟨(R u87 Z1187 87),Z5207,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2205,(R Z6794 u88 88),Z2205,Z2205⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7552,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z402 u88 88),Z4632,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u94 Z1494 94),(R Z5709 u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u109 Z2325 109),Z6961,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨(R u45 Z627 45),(R (R Z4864 u56 56) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1828 107),(R Z5834 u56 56),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z7234 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R Z5081 u78 78),Z1009,Z1009⟩,⟨Z2049,(R Z6468 u88 88),Z2049,Z2049⟩,⟨Z2819,(R Z7399 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z292,Z4368,Z292,Z292⟩,⟨(R Z1222 u23 23),Z5283,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2229 107),Z6842,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3117 45),Z7621,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4696 u56 56),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u27 Z1578 27),(R Z5749 u56 56),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2357 109),Z7010,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3397⟩,⟨⟨(R Z746 u16 16),(R Z4894 u56 56),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1880,Z5868,Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R Z7294 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3769,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z4936,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨Z2673,(R Z7321 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z178,(R (R Z4149 u78 78) u96 96),Z178,Z178⟩,⟨(R u87 Z1071 87),(R Z5160 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2087,Z6727,Z2087,Z2087⟩,⟨(R Z2889 u88 88),Z7436,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4566 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1317 26),(R Z5377 u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2270 107),Z6910,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z7716,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨Z579,(R Z4759 u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5775 u56 56) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,(R Z7174 u16 16),Z2483,Z2483⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u90 90),(R Z5020 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1987,Z6298,Z1987,Z1987⟩,⟨Z2734,(R Z7345 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),(R Z4188 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R Z5181 u78 78),Z1114,Z1114⟩,⟨Z2175,(R Z6772 u16 16),Z2175,Z2175⟩,⟨(R u124 Z2984 124),Z7484,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4586 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 (R u26 Z1415 26) 27),(R (R Z5469 u56 56) u96 96),(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u45 Z2311 45),Z6933,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z608,Z4791,Z608,Z608⟩,⟨Z1781,(R Z5813 u56 56),Z1781,Z1781⟩,⟨Z2522,Z7196,Z2522,Z2522⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R Z5057 u78 78),Z997,Z997⟩,⟨Z2028,Z6418,Z2028,Z2028⟩,⟨Z2779,(R Z7375 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z267,Z4251,Z267,Z267⟩,⟨(R u87 Z1192 87),Z5262,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2213 43),Z6801,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7573 u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1499 94),(R Z5715 u96 96),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨Z2329,Z6969,Z2329,Z2329⟩,Z3351⟩,⟨⟨(R u109 Z657 109),Z4870,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,Z5842,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z7244,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R Z5086 u78 78),Z1023,Z1023⟩,⟨Z2054,Z6526,Z2054,Z2054⟩,⟨Z2827,Z7405,Z2827,Z2827⟩⟩,⟨⟨(R Z297 u78 78),Z4524,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5290,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2234 107),Z6863,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3141 109),(R Z7637 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4708,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1585 27),(R Z5756 u96 96),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2363 109),Z7027,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨Z752,(R Z4900 u56 56),Z752,Z752⟩,⟨Z1887,Z5978,Z1887,Z1887⟩,⟨Z2638,(R Z7299 u16 16),Z2638,Z2638⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4960,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1965,Z6152,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R Z7327 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z183,(R Z4156 u78 78),Z183,Z183⟩,⟨(R u87 Z1083 87),(R Z5165 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2094,Z6742,Z2094,Z2094⟩,⟨(R u113 Z2924 113),Z7440,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,(R Z4570 u96 96),Z353,Z353⟩,⟨(R u26 Z1327 26),Z5384,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6917 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u94 Z3204 94),Z7752,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4763 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1754,(R Z5781 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7178 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z968 87),Z5035,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1991,Z6308,Z1991,Z1991⟩,⟨(R Z2756 u56 56),(R Z7349 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4214 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,(R Z5186 u78 78),Z1131,Z1131⟩,⟨Z2180,(R Z6777 u16 16),Z2180,Z2180⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7506 u88 88),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z384,Z4596,Z384,Z384⟩,⟨(R u27 Z1421 27),Z5493,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2315 109),Z6939,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z613,Z4812,Z613,Z613⟩,⟨(R u43 Z1792 43),Z5823,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),Z7216,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,⟨Z1001,(R Z5066 u78 78),Z1001,Z1001⟩,⟨Z2035,Z6430,Z2035,Z2035⟩,⟨Z2785,(R Z7383 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z272,Z4308,Z272,Z272⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5269 u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2218 43),(R Z6819 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7582,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4668,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1554 94),Z5732,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2333 45),(R Z6978 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3359⟩,⟨⟨(R u109 Z664 109),(R Z4879 u56 56),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1859,Z5852,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z7253,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,⟨Z1030,(R Z5142 u78 78),Z1030,Z1030⟩,⟨Z2062,Z6564,Z2062,Z2062⟩,⟨(R u87 Z2833 87),Z7412,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z309,Z4536,Z309,Z309⟩,⟨(R u27 (R u26 Z1258 26) 27),(R Z5299 u56 56),(R u27 (R u26 Z1258 26) 27),(R u27 (R u26 Z1258 26) 27)⟩,⟨(R u107 Z2238 107),Z6872,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),(R Z7647 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4730,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u87 Z1613 87),(R Z5761 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3454⟩,⟨⟨Z772,(R (R Z4911 u78 78) u96 96),Z772,Z772⟩,⟨(R u45 Z1892 45),Z6006,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7303 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1975,(R Z6240 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z187,(R Z4168 u78 78),Z187,Z187⟩,⟨Z1098,(R Z5170 u78 78),Z1098,Z1098⟩,⟨Z2100,Z6758,Z2100,Z2100⟩,⟨Z2942,Z7448,Z2942,Z2942⟩⟩,⟨⟨Z359,(R (R Z4574 u56 56) u96 96),Z359,Z359⟩,⟨(R u27 Z1365 27),Z5402,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6921 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z3235 u64 64),Z7803,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z596,(R Z4774 u96 96),Z596,Z596⟩,⟨Z1769,(R Z5788 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z7183 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5045,Z989,Z989⟩,⟨Z1995,Z6328,Z1995,Z1995⟩,⟨Z2764,(R Z7356 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z4224,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1141 94),(R Z5198 u96 96),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2201,Z6783,Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z7520,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z392,Z4616,Z392,Z392⟩,⟨(R (R (R Z1460 u90 90) u91 91) u96 96),(R Z5499 u56 56),(R (R (R Z1460 u90 90) u91 91) u96 96),(R (R (R Z1460 u90 90) u91 91) u96 96)⟩,⟨(R u109 Z2320 109),Z6946,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩,⟨⟨Z617,(R Z4860 u96 96),Z617,Z617⟩,⟨(R u107 Z1815 107),(R Z5828 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z7225,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R Z5071 u78 78),Z1005,Z1005⟩,⟨Z2044,Z6442,Z2044,Z2044⟩,⟨Z2804,(R Z7388 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z283,Z4338,Z283,Z283⟩,⟨Z1212,(R (R Z5273 u56 56) u96 96),Z1212,Z1212⟩,⟨(R u43 Z2224 43),Z6833,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3105,Z7593,Z3105,Z3105⟩⟩,⟨⟨(R u26 Z471 26),(R Z4679 u56 56),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1572,Z5742,Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z6988,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3380⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4889,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1875,(R Z5858 u56 56),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z7278,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩⟩,⟨⟨⟨Z165,Z4104,Z165,Z165⟩,⟨(R Z1038 u88 88),(R (R Z5148 u78 78) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2077,Z6713,Z2077,Z2077⟩,⟨Z2869,Z7421,Z2869,Z2869⟩⟩,⟨⟨(R u87 Z329 87),(R Z4556 u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5305,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2242,Z6895,Z2242,Z2242⟩,⟨Z3163,(R Z7673 u88 88),Z3163,Z3163⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4743,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1630,(R Z5766 u96 96),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨Z776,(R (R Z4917 u56 56) u78 78),Z776,Z776⟩,⟨(R u109 Z1924 109),(R Z6040 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2662 124),(R (R Z7308 u16 16) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4932,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1939,Z6076,Z1939,Z1939⟩,⟨(R u124 Z2669 124),(R Z7316 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z174,(R Z4124 u78 78),Z174,Z174⟩,⟨(R Z1065 u23 23),(R (R (R Z5153 u56 56) u78 78) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2082,Z6721,Z2082,Z2082⟩,⟨Z2878,(R Z7430 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z335,(R Z4562 u96 96),Z335,Z335⟩,⟨(R u26 Z1311 26),Z5319,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2249 43),(R Z6905 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z7693,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4752 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1678,(R Z5772 u96 96),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7112 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u90 90),(R Z5016 u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1984,(R Z6264 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z193,(R Z4182 u78 78),Z193,Z193⟩,⟨Z1107,(R Z5176 u78 78),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6767 u16 16) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2965 26),Z7469,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z369,(R Z4583 u96 96),Z369,Z369⟩,⟨(R u27 Z1386 27),(R Z5413 u56 56),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2308 45),(R Z6927 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3242 128)⟩,⟨⟨Z605,Z4782,Z605,Z605⟩,⟨Z1775,Z5806,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7191,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z994,(R Z5052 u56 56),Z994,Z994⟩,⟨Z2022,(R Z6402 u88 88),Z2022,Z2022⟩,⟨Z2775,(R Z7371 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z262,(R Z4240 u56 56),Z262,Z262⟩,⟨(R u87 Z1189 87),(R Z5218 u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2206,Z6795,Z2206,Z2206⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7567 u88 88),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4636 u56 56),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 Z1496 94),(R Z5711 u96 96),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u109 Z2326 109),Z6964,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3326⟩,⟨⟨(R u45 Z628 45),(R Z4866 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1833,Z5837,Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z7236 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,(R Z5082 u78 78),Z1017,Z1017⟩,⟨Z2050,(R Z6476 u88 88),Z2050,Z2050⟩,⟨(R u87 Z2820 87),Z7400,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4514 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5284,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2230 107),Z6843,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3119 45),Z7623,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z489,Z4702,Z489,Z489⟩,⟨(R u27 Z1579 27),(R Z5753 u96 96),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2358 109),Z7016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3399⟩,⟨⟨(R Z747 u16 16),Z4896,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1884,(R Z5871 u56 56),Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4942 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,(R Z6105 u16 16),Z1959,Z1959⟩,⟨(R u124 Z2674 124),(R Z7322 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z179,(R (R Z4150 u78 78) u96 96),Z179,Z179⟩,⟨Z1076,(R (R Z5161 u56 56) u78 78),Z1076,Z1076⟩,⟨Z2088,Z6729,Z2088,Z2088⟩,⟨Z2893,Z7437,Z2893,Z2893⟩⟩,⟨⟨(R u87 Z343 87),(R Z4567 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1321 26),(R (R Z5378 u56 56) u96 96),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6911,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 (R u94 Z3199 94) 128),Z7718,(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4760 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5777 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7175 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z934 u90 90),Z5028,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1988,Z6300,Z1988,Z1988⟩,⟨Z2742,(R Z7346 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z4196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1126 94),(R Z5182 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2176,(R Z6773 u16 16),Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R Z7489 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4587 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z5473,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u45 Z2312 45),(R Z6934 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3292 128)⟩,⟨⟨Z609,Z4793,Z609,Z609⟩,⟨Z1782,Z5816,Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z7198,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3966,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R (R Z5063 u78 78) u96 96),Z998,Z998⟩,⟨Z2029,Z6422,Z2029,Z2029⟩,⟨Z2780,(R Z7377 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z268,Z4252,Z268,Z268⟩,⟨(R u87 Z1193 87),(R Z5264 u56 56),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2214 43),Z6804,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7574 u88 88),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1500 94),(R Z5716 u96 96),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2330 45),(R Z6971 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352⟩,⟨⟨(R u109 Z659 109),(R Z4872 u56 56),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,(R Z5843 u56 56),Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z7246,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨Z1024,(R Z5087 u78 78),Z1024,Z1024⟩,⟨Z2056,Z6528,Z2056,Z2056⟩,⟨(R u87 Z2828 87),Z7406,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z298 u78 78),Z4528,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1227 u56 56),Z5291,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2235 107),Z6869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),(R Z7639 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4716 u56 56),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1588,(R (R Z5757 u56 56) u96 96),Z1588,Z1588⟩,⟨(R Z2381 u78 78),Z7032,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3439⟩,⟨⟨Z755,Z4903,Z755,Z755⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7300 u16 16),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4962 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1967,Z6182,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z7328 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z184,(R Z4160 u78 78),Z184,Z184⟩,⟨Z1093,(R Z5166 u78 78),Z1093,Z1093⟩,⟨Z2096,(R Z6748 u16 16),Z2096,Z2096⟩,⟨(R u113 Z2928 113),Z7441,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,(R Z4571 u96 96),Z354,Z354⟩,⟨(R (R u26 Z1330 26) u30 30),Z5391,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2275 107),(R Z6918 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,Z7754,Z3211,Z3211⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4764 u56 56) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1755,(R Z5782 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7180 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z969 87),Z5040,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1992,Z6310,Z1992,Z1992⟩,⟨(R Z2757 u56 56),(R Z7351 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4215 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 Z1138 94),(R (R Z5188 u56 56) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2195,Z6779,Z2195,Z2195⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7507 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z386,Z4600,Z386,Z386⟩,⟨(R u26 Z1424 26),Z5494,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2316 109),Z6940,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z614,(R Z4849 u96 96),Z614,Z614⟩,⟨(R u43 Z1793 43),(R Z5824 u56 56),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),Z7217,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3992,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R Z5067 u78 78),Z1002,Z1002⟩,⟨Z2038,Z6432,Z2038,Z2038⟩,⟨Z2786,(R Z7384 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z273,Z4310,Z273,Z273⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5270 u96 96),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2221 43),(R Z6823 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7584,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z455,Z4672,Z455,Z455⟩,⟨(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),Z5738,(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 Z2334 45),(R Z6980 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372⟩,⟨⟨(R Z665 u78 78),Z4882,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1867,(R Z5853 u56 56),Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z7255,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3660⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,⟨Z1031,(R Z5143 u78 78),Z1031,Z1031⟩,⟨Z2064,Z6660,Z2064,Z2064⟩,⟨Z2834,Z7413,Z2834,Z2834⟩⟩,⟨⟨Z318,(R Z4540 u56 56),Z318,Z318⟩,⟨Z1299,Z5301,Z1299,Z1299⟩,⟨(R u107 Z2239 107),Z6876,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),(R Z7648 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨Z1614,(R Z5762 u96 96),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7056 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3456⟩,⟨⟨Z773,(R Z4912 u78 78),Z773,Z773⟩,⟨(R u45 Z1904 45),Z6008,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7304 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z5012 u96 96),Z906,Z906⟩,⟨Z1976,(R (R Z6248 u16 16) u88 88),Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z189,(R Z4170 u78 78),Z189,Z189⟩,⟨Z1099,(R Z5171 u78 78),Z1099,Z1099⟩,⟨Z2101,Z6762,Z2101,Z2101⟩,⟨Z2946,Z7449,Z2946,Z2946⟩⟩,⟨⟨Z360,(R (R Z4575 u56 56) u96 96),Z360,Z360⟩,⟨(R u27 Z1366 27),(R Z5404 u56 56),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2299 45),(R Z6922 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3236 u64 64),Z7806,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z597,Z4776,Z597,Z597⟩,⟨Z1770,(R Z5792 u56 56),Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z7184 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,Z5046,Z990,Z990⟩,⟨Z2017,Z6336,Z2017,Z2017⟩,⟨Z2770,(R Z7357 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z4228,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z5203,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2202,Z6786,Z2202,Z2202⟩,⟨(R u107 Z3042 107),Z7523,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z394,Z4618,Z394,Z394⟩,⟨Z1466,Z5502,Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z6955,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨Z618,(R Z4861 u96 96),Z618,Z618⟩,⟨(R u107 Z1818 107),Z5830,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z7227 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,(R Z5072 u78 78),Z1006,Z1006⟩,⟨Z2046,Z6444,Z2046,Z2046⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7390 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z285,Z4339,Z285,Z285⟩,⟨Z1213,(R Z5275 u96 96),Z1213,Z1213⟩,⟨(R u43 Z2225 43),Z6834,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3108 45),Z7595,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z472,(R Z4680 u56 56),Z472,Z472⟩,⟨(R u27 Z1573 27),(R Z5743 u56 56),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2338 45),Z6990,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3385⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4890 u56 56),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1876,(R Z5859 u56 56),Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z7281,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3680⟩⟩,⟨⟨⟨Z166,(R Z4108 u56 56),Z166,Z166⟩,⟨(R Z1040 u88 88),(R (R Z5149 u78 78) u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2078,Z6714,Z2078,Z2078⟩,⟨(R u128 Z2871 128),(R Z7423 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z331,(R Z4557 u96 96),Z331,Z331⟩,⟨(R Z1305 u90 90),Z5306,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2243 43),Z6897,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7676 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4745,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5767 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3463⟩,⟨⟨Z808,(R Z4919 u78 78),Z808,Z808⟩,⟨(R u109 Z1925 109),Z6044,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2663 124),(R Z7309 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4933 u56 56),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1943,Z6078,Z1943,Z1943⟩,⟨(R u124 Z2671 124),(R Z7318 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z175,(R Z4132 u78 78),Z175,Z175⟩,⟨Z1067,(R (R Z5155 u78 78) u96 96),Z1067,Z1067⟩,⟨Z2085,Z6724,Z2085,Z2085⟩,⟨(R u128 Z2880 128),(R Z7432 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4564 u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1315 26),(R Z5373 u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2251 43),Z6906,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u94 Z3191 94),Z7695,(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4757 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5773 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7126,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z931 u90 90),(R (R Z5017 u56 56) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1985,(R Z6276 u16 16),Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4184 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R Z5177 u78 78),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6768 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2966 26),Z7474,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z372,(R Z4584 u96 96),Z372,Z372⟩,⟨Z1413,(R Z5414 u56 56),Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R Z6928 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z606,Z4783,Z606,Z606⟩,⟨Z1779,(R Z5807 u56 56),Z1779,Z1779⟩,⟨(R u113 Z2520 113),Z7192,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R Z5053 u56 56),Z995,Z995⟩,⟨Z2023,Z6406,Z2023,Z2023⟩,⟨Z2776,(R Z7372 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z263,Z4248,Z263,Z263⟩,⟨(R u87 Z1190 87),Z5221,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2210 43),Z6796,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3087 124),(R Z7568 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z404 u88 88),Z4644,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u94 Z1497 94),(R Z5712 u96 96),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2327 109),Z6966,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328⟩,⟨⟨(R u45 Z633 45),(R Z4867 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1837,(R Z5839 u56 56),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z7238,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R Z5083 u78 78),Z1018,Z1018⟩,⟨Z2051,Z6494,Z2051,Z2051⟩,⟨(R u87 Z2822 87),Z7401,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4516 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5286,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2232 107),Z6846,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),Z7628,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z500,Z4704,Z500,Z500⟩,⟨Z1582,(R Z5754 u96 96),Z1582,Z1582⟩,⟨(R u109 Z2360 109),Z7018,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩,⟨⟨(R Z748 u16 16),Z4897,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨Z2626,(R Z7296 u16 16),Z2626,Z2626⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4944,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,(R Z6108 u16 16),Z1962,Z1962⟩,⟨Z2677,(R Z7325 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z180,(R (R Z4151 u78 78) u96 96),Z180,Z180⟩,⟨Z1077,(R Z5163 u78 78),Z1077,Z1077⟩,⟨Z2090,(R Z6732 u16 16),Z2090,Z2090⟩,⟨(R u49 Z2902 49),Z7438,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4568 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1322 26),(R Z5380 u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2272 107),Z6913,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u94 Z3200 94) 128),Z7721,(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4761 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R Z5778 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z5030,Z936,Z936⟩,⟨Z1989,(R Z6304 u88 88),Z1989,Z1989⟩,⟨Z2751,(R Z7347 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z225 65),Z4212,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1129 94),(R (R Z5183 u56 56) u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2177,(R Z6774 u16 16),Z2177,Z2177⟩,⟨(R Z2997 u90 90),Z7497,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z380,(R Z4588 u96 96),Z380,Z380⟩,⟨(R u27 Z1418 27),(R Z5484 u56 56),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2313 109),Z6935,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z610,Z4794,Z610,Z610⟩,⟨Z1784,(R Z5819 u56 56),Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z7200,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z5064 u78 78),Z999,Z999⟩,⟨Z2032,Z6424,Z2032,Z2032⟩,⟨Z2781,(R Z7378 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z270,(R Z4274 u96 96),Z270,Z270⟩,⟨(R u87 Z1194 87),Z5267,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2216 43),Z6812,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3093 124),(R Z7576 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1501 94),Z5719,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2331 45),(R Z6972 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3353⟩,⟨⟨(R u109 Z660 109),Z4875,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1853,Z5846,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z7250,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩⟩,⟨⟨⟨Z158,(R Z4082 u96 96),Z158,Z158⟩,⟨Z1025,(R (R Z5098 u56 56) u78 78),Z1025,Z1025⟩,⟨Z2058,Z6548,Z2058,Z2058⟩,⟨Z2830,Z7409,Z2830,Z2830⟩⟩,⟨⟨(R Z299 u78 78),Z4530,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R Z5294 u56 56),Z1254,Z1254⟩,⟨(R u107 Z2236 107),Z6870,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R Z7641 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4718 u56 56),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u27 Z1591 27),(R Z5759 u96 96),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7037 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3451⟩,⟨⟨Z758,(R Z4904 u78 78),Z758,Z758⟩,⟨Z1889,(R Z5984 u88 88),Z1889,Z1889⟩,⟨(R Z2651 u56 56),(R Z7301 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4965,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z7330 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z185,(R Z4164 u78 78),Z185,Z185⟩,⟨Z1095,(R Z5167 u78 78),Z1095,Z1095⟩,⟨Z2097,Z6753,Z2097,Z2097⟩,⟨(R u113 Z2934 113),Z7442,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z356,(R Z4572 u96 96),Z356,Z356⟩,⟨(R (R u26 Z1333 26) u30 30),Z5396,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6919 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3232 u64 64),Z7757,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z592,(R Z4766 u78 78),Z592,Z592⟩,⟨Z1756,(R (R Z5784 u56 56) u96 96),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7181 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z981 87),Z5041,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1993,Z6312,Z1993,Z1993⟩,⟨Z2759,(R Z7354 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z232 65),(R Z4216 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1139 94),(R (R Z5189 u56 56) u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2199,(R Z6781 u88 88),Z2199,Z2199⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7512,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z388,Z4604,Z388,Z388⟩,⟨(R u26 Z1425 26),(R Z5495 u56 56),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2317 109),Z6942,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z615,Z4853,Z615,Z615⟩,⟨(R u43 Z1801 43),Z5826,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),Z7221,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,(R Z5068 u78 78),Z1003,Z1003⟩,⟨Z2041,Z6434,Z2041,Z2041⟩,⟨Z2787,(R Z7385 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z276,Z4312,Z276,Z276⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5271 u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2222 43),(R Z6824 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3098 124),Z7586,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R Z5739 u56 56),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 Z2335 45),Z6982,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3375⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4885 u56 56),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1869,Z5855,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7266,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3671⟩⟩,⟨⟨⟨Z162,Z4096,Z162,Z162⟩,⟨(R Z1036 u88 88),(R (R Z5144 u56 56) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2067,Z6668,Z2067,Z2067⟩,⟨Z2867,Z7417,Z2867,Z2867⟩⟩,⟨⟨(R Z321 u23 23),Z4548,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1301 u90 90) u91 91),Z5302,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u107 Z2240 107),(R Z6885 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3153,(R Z7650 u88 88),Z3153,Z3153⟩⟩,⟨⟨(R u43 Z519 43),(R Z4733 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1618 87),(R Z5763 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7057 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3458⟩,⟨⟨Z774,(R Z4915 u78 78),Z774,Z774⟩,⟨(R u45 Z1905 45),Z6012,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2659 124),(R Z7305 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R Z5013 u96 96),Z921,Z921⟩,⟨Z1979,(R Z6252 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z190,(R Z4172 u78 78),Z190,Z190⟩,⟨Z1101,(R Z5172 u78 78),Z1101,Z1101⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2953 26),Z7451,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z363,(R (R Z4576 u56 56) u96 96),Z363,Z363⟩,⟨(R u27 Z1371 27),Z5407,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2300 45),(R Z6924 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,Z7835,Z3237,Z3237⟩⟩,⟨⟨Z602,Z4778,Z602,Z602⟩,⟨Z1771,Z5795,Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R Z7186 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,(R Z5047 u56 56),Z991,Z991⟩,⟨Z2018,Z6342,Z2018,Z2018⟩,⟨Z2772,(R Z7358 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z244,Z4232,Z244,Z244⟩,⟨(R u87 Z1185 87),(R Z5204 u56 56),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2203,Z6787,Z2203,Z2203⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7526,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z397,Z4620,Z397,Z397⟩,⟨(R Z1489 u30 30),(R Z5505 u56 56),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),(R Z6959 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R u45 Z622 45),(R Z4862 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1819 107),Z5831,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z7228 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1007,(R (R Z5078 u78 78) u96 96),Z1007,Z1007⟩,⟨Z2047,(R Z6456 u88 88),Z2047,Z2047⟩,⟨Z2816,(R Z7393 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z286,Z4344,Z286,Z286⟩,⟨Z1215,(R Z5276 u96 96),Z1215,Z1215⟩,⟨(R u107 Z2226 107),Z6837,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3111 45),Z7612,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u26 Z475 26),Z4688,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1575,Z5746,Z1575,Z1575⟩,⟨(R u45 Z2339 45),Z6997,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3392⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4892,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1878,(R Z5864 u56 56),Z1878,Z1878⟩,⟨(R u113 Z2613 113),Z7288,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3682⟩⟩,⟨⟨⟨Z167,Z4116,Z167,Z167⟩,⟨(R Z1041 u88 88),(R (R Z5150 u78 78) u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2079,(R Z6715 u16 16),Z2079,Z2079⟩,⟨Z2872,(R Z7424 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z332 87),(R Z4558 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1306 u91 91),(R Z5308 u56 56),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2244 43),(R Z6901 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7683 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4747 u56 56),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5768 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R Z7062 u16 16),Z2435,Z2435⟩,Z3464⟩,⟨⟨Z810,(R Z4920 u78 78),Z810,Z810⟩,⟨(R u109 Z1930 109),Z6050,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2665 124),(R Z7310 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3767,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z828 u96 96),Z4935,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1955,Z6088,Z1955,Z1955⟩,⟨(R u124 Z2672 124),(R (R Z7320 u16 16) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z176,(R Z4148 u78 78),Z176,Z176⟩,⟨(R u87 Z1070 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2086,Z6725,Z2086,Z2086⟩,⟨(R u128 Z2883 128),Z7434,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4565 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1316 26),(R Z5376 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2269 107),Z6907,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u94 Z3193 94),Z7710,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z565,(R (R Z4758 u78 78) u96 96),Z565,Z565⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7173 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z932,(R Z5019 u96 96),Z932,Z932⟩,⟨Z1986,(R Z6288 u16 16),Z1986,Z1986⟩,⟨Z2731,(R Z7343 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),(R Z4186 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R (R Z5179 u56 56) u78 78),Z1111,Z1111⟩,⟨Z2155,(R Z6769 u16 16),Z2155,Z2155⟩,⟨(R u124 Z2975 124),Z7477,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4585 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5417,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u45 Z2310 45),(R Z6930 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263⟩,⟨⟨Z607,(R Z4789 u96 96),Z607,Z607⟩,⟨Z1780,Z5810,Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z7195,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,Z5056,Z996,Z996⟩,⟨Z2025,Z6410,Z2025,Z2025⟩,⟨Z2778,(R Z7373 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z265,Z4250,Z265,Z265⟩,⟨(R u87 Z1191 87),(R Z5258 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2212 43),Z6800,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7571 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z405 u88 88),Z4646,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 Z1498 94),(R (R Z5713 u56 56) u96 96),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2328 109),Z6967,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3339⟩,⟨⟨(R u45 Z634 45),Z4868,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1848,Z5841,Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z7242,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4052 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R (R Z5084 u56 56) u78 78),Z1019,Z1019⟩,⟨Z2053,Z6496,Z2053,Z2053⟩,⟨(R u87 Z2823 87),Z7404,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z296,Z4520,Z296,Z296⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5288 u56 56),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2233 107),Z6857,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3134 109),(R Z7633 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4706,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u27 Z1584 27),(R Z5755 u96 96),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2361 109),Z7025,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3433⟩,⟨⟨(R Z749 u16 16),(R Z4899 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨Z2628,(R Z7297 u16 16),Z2628,Z2628⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4948 u56 56),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1964,(R Z6124 u88 88),Z1964,Z1964⟩,⟨Z2681,(R Z7326 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z181,(R (R Z4152 u78 78) u96 96),Z181,Z181⟩,⟨(R u87 Z1082 87),(R Z5164 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2091,(R Z6736 u88 88),Z2091,Z2091⟩,⟨(R u113 Z2921 113),Z7439,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z348,(R Z4569 u96 96),Z348,Z348⟩,⟨(R u26 Z1323 26),(R Z5381 u96 96),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2273 107),Z6915,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u94 Z3202 94),Z7728,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4762 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1742,(R (R Z5779 u56 56) u96 96),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z7177 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u23 23),(R Z5032 u56 56),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1990,Z6306,Z1990,Z1990⟩,⟨Z2754,(R Z7348 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),(R Z4213 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1130 94),(R Z5185 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2178,(R Z6775 u16 16),Z2178,Z2178⟩,⟨Z2999,(R Z7502 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z381,Z4592,Z381,Z381⟩,⟨(R u27 Z1419 27),Z5487,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2314 109),Z6936,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z612,Z4805,Z612,Z612⟩,⟨(R u43 Z1789 43),Z5822,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z7215 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3980 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R Z5065 u78 78),Z1000,Z1000⟩,⟨Z2034,Z6426,Z2034,Z2034⟩,⟨Z2784,(R Z7379 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z271,(R Z4300 u56 56),Z271,Z271⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5268 u96 96),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2217 43),Z6814,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7578,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4660 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,Z5726,Z1518,Z1518⟩,⟨(R u45 Z2332 45),(R Z6976 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3357⟩,⟨⟨(R u109 Z663 109),Z4878,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1856,(R Z5849 u56 56),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z7251,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩,⟨⟨⟨Z159,(R Z4084 u96 96),Z159,Z159⟩,⟨Z1029,(R (R Z5138 u78 78) u96 96),Z1029,Z1029⟩,⟨Z2060,Z6562,Z2060,Z2060⟩,⟨(R u87 Z2831 87),(R Z7411 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R u27 (R u26 Z1255 26) 27),Z5297,(R u27 (R u26 Z1255 26) 27),(R u27 (R u26 Z1255 26) 27)⟩,⟨(R u107 Z2237 107),Z6871,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3147 109),(R Z7646 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4720 u56 56),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u87 Z1612 87),(R Z5760 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3452⟩,⟨⟨Z764,(R Z4905 u78 78),Z764,Z764⟩,⟨Z1890,Z5992,Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z7302 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5002 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1973,(R Z6236 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z186,(R Z4166 u78 78),Z186,Z186⟩,⟨Z1096,(R (R Z5168 u56 56) u78 78),Z1096,Z1096⟩,⟨Z2099,Z6754,Z2099,Z2099⟩,⟨(R u113 Z2937 113),Z7447,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z357,(R (R Z4573 u56 56) u96 96),Z357,Z357⟩,⟨(R u27 Z1362 27),(R Z5399 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2277 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3234 u64 64),Z7764,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z594,(R Z4767 u78 78),Z594,Z594⟩,⟨Z1768,(R (R Z5785 u56 56) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R Z7182 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z986 u91 91),(R Z5043 u56 56),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1994,Z6326,Z1994,Z1994⟩,⟨Z2763,(R Z7355 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z4220,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R Z5192 u78 78),Z1140,Z1140⟩,⟨Z2200,Z6782,Z2200,Z2200⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7517,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z390,(R Z4608 u56 56),Z390,Z390⟩,⟨(R u124 Z1459 124),Z5498,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2319 109),Z6944,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z616,(R Z4859 u96 96),Z616,Z616⟩,⟨(R u43 Z1802 43),Z5827,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z7223,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4010 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R (R Z5069 u56 56) u78 78),Z1004,Z1004⟩,⟨Z2043,Z6436,Z2043,Z2043⟩,⟨Z2801,(R Z7386 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z277,Z4337,Z277,Z277⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5272 u96 96),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2223 43),Z6829,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3102 124),Z7591,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4677 u56 56),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),Z5741,(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 Z2336 45),Z6986,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3378⟩,⟨⟨(R Z693 u16 16),Z4888,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1873,Z5856,Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z7276,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3672⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,⟨(R Z1037 u88 88),(R Z5147 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2076,Z6676,Z2076,Z2076⟩,⟨(R u128 Z2868 128),Z7419,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z328,Z4552,Z328,Z328⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5303 u56 56),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2241 107),(R Z6889 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,(R Z7669 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4741 u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5764 u56 56) u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨Z775,(R Z4916 u78 78),Z775,Z775⟩,⟨(R u109 Z1918 109),Z6032,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,(R Z7307 u16 16),Z2660,Z2660⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5014 u96 96),Z922,Z922⟩,⟨Z1982,(R Z6256 u16 16),Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z191,(R (R Z4174 u56 56) u78 78),Z191,Z191⟩,⟨Z1102,(R Z5173 u78 78),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2956 26),Z7462,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z365,(R Z4581 u96 96),Z365,Z365⟩,⟨(R u27 Z1383 27),(R Z5408 u56 56),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2301 45),(R Z6925 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3238 128)⟩,⟨⟨Z603,Z4779,Z603,Z603⟩,⟨Z1772,(R Z5798 u56 56),Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z7189,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,Z5049,Z992,Z992⟩,⟨Z2020,Z6344,Z2020,Z2020⟩,⟨Z2773,(R Z7359 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z247,Z4236,Z247,Z247⟩,⟨(R u87 Z1186 87),Z5206,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2204,Z6788,Z2204,Z2204⟩,⟨(R u124 Z3082 124),Z7529,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4624,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1493 94),(R Z5708 u96 96),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u109 Z2324 109),Z6960,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3322⟩,⟨⟨(R u45 Z625 45),(R Z4863 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1827 107),(R Z5833 u56 56),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z7232 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,(R Z5079 u78 78),Z1008,Z1008⟩,⟨Z2048,(R Z6466 u88 88),Z2048,Z2048⟩,⟨(R u87 Z2817 87),Z7398,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z289,(R Z4356 u56 56),Z289,Z289⟩,⟨Z1218,(R Z5281 u56 56),Z1218,Z1218⟩,⟨(R u107 Z2228 107),Z6840,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3115 45),Z7614,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u26 Z476 26),Z4692,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1576,(R Z5748 u56 56),Z1576,Z1576⟩,⟨(R u109 Z2356 109),Z6999,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3395⟩,⟨⟨Z724,Z4893,Z724,Z724⟩,⟨Z1879,(R Z5865 u56 56),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R Z7293 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩,⟨⟨⟨Z172,Z4118,Z172,Z172⟩,⟨(R Z1063 u23 23),(R (R Z5151 u78 78) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2080,Z6718,Z2080,Z2080⟩,⟨(R u128 Z2874 128),(R Z7428 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z333,(R Z4559 u96 96),Z333,Z333⟩,⟨(R u26 Z1309 26),(R Z5309 u56 56),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2246 43),Z6902,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7690,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4750,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5769 u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z7063 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3465⟩,⟨⟨Z812,(R Z4927 u96 96),Z812,Z812⟩,⟨(R u109 Z1931 109),Z6052,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2667,(R Z7313 u16 16),Z2667,Z2667⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26422 ok26422)
