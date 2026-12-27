import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s26187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 12215222326) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 91263491948556) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 8707908142365311565886) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16174686381) (lf 8265060184905422045248) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 140747018305550) (lf 132505178546321) (lf 132505178546321)) (lf 62129722695729)) (node (node (lf 1243039678052057092) (lf 13423370312) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184567) (lf 950356289807319082) (lf 136902151184567) (lf 136902151184567)) (node (lf 761883) (lf 7231871364596804927524) (lf 761883) (lf 761883)) (lf 2023655)) (node (node (lf 303139) (lf 15033565280) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7231889363602151653384) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1062946276330930224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 15772115115) (lf 15033794656) (lf 15772115115) (lf 15772115115)) (node (lf 990906280989769924) (lf 17181376524) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943819) (lf 8781713156148537688168) (lf 16040943819) (lf 16040943819))) (node (node (lf 1207006482449645572) (lf 123158389719136) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1466419) (lf 8855355999663247949896) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8560054943508725055508) (lf 1744981) (lf 1744981)) (lf 141303419347177)) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 130856045183086) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 1044925280483246116) (lf 6510321741) (lf 6510321741)) (lf 136904835801273)) (node (node (lf 125905692598437) (lf 100066161770526) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 936849886690279432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1153035865627951152) (lf 16443613413) (lf 16443613413)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 12819243175) (lf 9150485880549023481910) (lf 12819243175) (lf 12819243175)) (node (lf 1071970524325265550) (lf 1071986461069115404) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1080994218402152652)) (node (node (lf 10671497359) (lf 1080971124227833896) (lf 10671497359) (lf 10671497359)) (node (lf 16443187365) (lf 131955086458956) (lf 16443187365) (lf 16443187365)) (node (lf 974871) (lf 1044931881311469616) (lf 974871) (lf 974871)) (lf 1990771)) (node (node (lf 10671579275) (lf 112161729937484) (lf 10671579275) (lf 10671579275)) (node (lf 12953575607) (lf 1071931485486940168) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 8560081975002093977638) (lf 141302345441489) (lf 141302345441489)) (lf 17249001711)) (node (node (lf 12282290311) (lf 8855364983772758523934) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 1153029265873731592) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 140750240546878) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 855780697633505422) (lf 105565599039546) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573325) (lf 8781388847497343172622) (lf 123709085573325) (lf 123709085573325)) (lf 16175194319)) (node (node (lf 114910844690577) (lf 12215148598) (lf 114910844690577) (lf 114910844690577)) (node (lf 101717107957911) (lf 950373879711924232) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 140750240350270) (lf 8120901717) (lf 8120901717)) (lf 136905641205973)) (node (node (lf 720663361889681550) (lf 1080969473349779520) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926223028272) (lf 6125057697579801018376) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 1062942977796046890) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303956119745)) (node (node (lf 101716168335525) (lf 8855337967672552390696) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 738671705165299724) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 1044949469739221052) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3506497) (lf 548871) (lf 548871)) (node (lf 8560081976655523119240) (lf 918844286689706056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 1044928579017981964) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 1153035866970128452) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900812294115631238) (lf 3473785) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12953460881) (lf 8265069192104676802624) (lf 12953460881) (lf 12953460881)) (node (lf 8855378520966094717072) (lf 1153029266276384782) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 13577312605488510992432)) (node (node (lf 14295408773) (lf 13691805772) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 1044951123436044330) (lf 16711622825) (lf 16711622825)) (node (lf 1810635) (lf 6567833613938326896676) (lf 1810635) (lf 1810635)) (lf 1693419988264583256)) (node (node (lf 1351843) (lf 7084306415907579953182) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 792708305234821128) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8707718983484380266544) (lf 7047258181) (lf 7047258181)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 7822257256844736544822) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815684) (lf 127550328635404) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722712141) (lf 1153052362329145452) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 147339658502148) (lf 1179683) (lf 147339658502148) (lf 147339658502148)) (node (lf 12550856883) (lf 9150539933640156676168) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 8781587009179482718228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419347121)) (node (node (lf 153937533648916) (lf 1008893187614048286) (lf 153937533648916) (lf 153937533648916)) (node (lf 1126004372998013082) (lf 17180549180) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843421) (lf 8560145024297365651492) (lf 1843421) (lf 1843421)) (lf 9187586568371679461560)) (node (node (lf 8412490009117514285188) (lf 7379562407478526738462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 1098979473275912200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8781713125362212110384) (lf 16443547813) (lf 16443547813)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 16040583345) (lf 7822347328837284118582) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434573) (lf 6493920524759159963662) (lf 62127843434573) (lf 62127843434573)) (lf 1067481769849749676)) (node (node (lf 10671480967) (lf 13087604776) (lf 10671480967) (lf 10671480967)) (node (lf 134152768077988) (lf 136353267253326) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023641) (lf 936846589766008882) (lf 2023641) (lf 2023641)) (lf 16577880243)) (node (node (lf 14832378005) (lf 1008906381753581622) (lf 14832378005) (lf 14832378005)) (node (lf 1581247) (lf 6493893499862860808200) (lf 1581247) (lf 1581247)) (node (lf 1153045214430691536) (lf 1062940778772791334) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 140754267586798)) (node (node (lf 1384489) (lf 9150666011339979096094) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9002947931467330224136) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 140750643200068) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731336846) (lf 113262180548666) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 9002776797980024717326) (lf 114912858284177) (lf 114912858284177)) (lf 1958123)) (node (node (lf 936845490254913678) (lf 878307492936286266) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 135802505339063) (lf 17181597708) (lf 135802505339063) (lf 135802505339063)) (node (lf 794713) (lf 1044949473497514064) (lf 794713) (lf 794713)) (lf 1117027414004498644)) (node (node (lf 855771350710796430) (lf 1080973871396290632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744825) (lf 7231862342004387381256) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 8560172049193664806954) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 128104984289447) (lf 8855355982071061905448) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 96767761055756) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 140751447654460) (lf 136904835915977) (lf 136904835915977)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 1342104577679573002) (lf 13423181896) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162573) (lf 1044931877552914444) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1153052359644790852) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833321) (lf 9150539929242110165056) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 8781695092272004923406) (lf 1728595) (lf 1728595)) (lf 132507192107217)) (node (node (lf 253975) (lf 1117015865977405536) (lf 253975) (lf 253975)) (node (lf 34638710399019) (lf 116010826203184) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 7231916400593078714404) (lf 2056403) (lf 2056403)) (lf 136905775456441)) (node (node (lf 1351717) (lf 11544018974) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8560081958509419560968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 8560172052492199690288) (lf 7315693605) (lf 7315693605)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 7379562420672666271798) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465414) (lf 936853181466918924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1639370194860933196)) (node (node (lf 1215988393071165446) (lf 756691601501478942) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308920467) (lf 131954818023496) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 936838893184614436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132506789224625)) (node (node (lf 1269787) (lf 837761899331797032) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 140753327775852) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 8707800041680603316260) (lf 794719) (lf 794719)) (lf 2056435)) (node (node (lf 10847144904496058220550) (lf 8265006123018195828766) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302181895) (lf 1044909887320457224) (lf 5302181895) (lf 5302181895)) (node (lf 7986815079) (lf 140749434224690) (lf 7986815079) (lf 7986815079)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 16040419495) (lf 116560447045686) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 882793497424855054) (lf 53331750395977) (lf 53331750395977)) (lf 13503521126143666995278)) (node (node (lf 97316511015049) (lf 1409091) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 107764488863812) (lf 1728663) (lf 1728663)) (lf 66528306045013)) (node (node (lf 14765260954) (lf 900822189719748666) (lf 14765260954) (lf 14765260954)) (node (lf 1564859) (lf 1152999579059339272) (lf 1564859) (lf 1564859)) (node (lf 1153045214162190496) (lf 1153035864956862502) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 137455464202430)) (node (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 8781713103371979554824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 140753327554668) (lf 66528037642313) (lf 66528037642313)) (lf 3309863))) (node (node (node (lf 4899020807) (lf 3457393) (lf 4899020807) (lf 4899020807)) (node (lf 167130062790696) (lf 136351925076026) (lf 167130062790696) (lf 167130062790696)) (node (lf 123709085556937) (lf 8707655914397899292686) (lf 123709085556937) (lf 123709085556937)) (lf 1974385)) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 116009886548010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 140751448309840) (lf 15101272277) (lf 15101272277)) (lf 7986896951)) (node (node (lf 106113677910161) (lf 1080976070419546188) (lf 106113677910161) (lf 106113677910161)) (node (lf 869299194036617376) (lf 1153011673687425032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892547) (lf 7674647272159237783600) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 101716705222821) (lf 8855364989270316662824) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560226109437932765320) (lf 747687700647411724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 1071986461069115452) (lf 132506789388457) (lf 132506789388457)) (lf 3309875)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 13691617356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871749) (lf 140749299908620) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1153049061915164752) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 11543904323) (lf 11476787339) (lf 11476787339)) (node (lf 106114751733905) (lf 123158187999296) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 936836693356052500) (lf 1745107) (lf 1745107)) (lf 132507192074417)) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 67624059232307) (lf 116011631575108) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056347) (lf 9002803831672416895012) (lf 2056347) (lf 2056347)) (lf 136905641238713)) (node (node (lf 10773348921001831055364) (lf 7527091324072197799966) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713432342661) (lf 7674647250169005228040) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 8560226095687728234544) (lf 15906709733) (lf 15906709733)) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 11879669927) (lf 9150449851752004452406) (lf 11879669927) (lf 11879669927)) (node (lf 1071971074416656582) (lf 1044949469739221004) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132507057823949)) (node (node (lf 113809185431691) (lf 10940039198) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187379) (lf 113263388508236) (lf 16443187379) (lf 16443187379)) (node (lf 680007) (lf 936842191719497770) (lf 680007) (lf 680007)) (lf 8892402629997261095088)) (node (node (lf 1302683) (lf 1008898685172187176) (lf 1302683) (lf 1302683)) (node (lf 34638576148511) (lf 101164196659208) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 828759099599880230) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846250171)) (node (node (lf 11342766215) (lf 109961766567966) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 7674701293364533772296) (lf 15503843527) (lf 15503843527)) (node (lf 7986798631) (lf 127555697705020) (lf 7986798631) (lf 7986798631)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 12819161231) (lf 136351656640566) (lf 12819161231) (lf 12819161231)) (node (lf 12396716465226540220488) (lf 6125057700878335901710) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16175194347)) (node (node (lf 114910844559503) (lf 900819991971561526) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503578646) (lf 136355548954736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004269683425430) (lf 129753110380604) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1675405039932047444)) (node (node (lf 10551960965571011592206) (lf 1080966174814896186) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564831) (lf 101165808287752) (lf 1564831) (lf 1564831)) (node (lf 876647) (lf 8560081977201117233194) (lf 876647) (lf 876647)) (lf 17248952545)) (node (node (lf 57727649128485) (lf 8265006128515753967656) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 747675606019325964) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 936856480001851452) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244331))) (node (node (node (lf 110510650499207) (lf 3195253) (lf 110510650499207) (lf 110510650499207)) (node (lf 1369155863667154984) (lf 8265042170506912530496) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085556881) (lf 882806691564388366) (lf 123709085556881) (lf 123709085556881)) (lf 62129856913489)) (node (node (lf 7748434236364146507923) (lf 1080969474624847936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 950352990869733412) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 1071986464424575084) (lf 16711950553) (lf 16711950553)) (lf 16712130791)) (node (node (lf 15100813457) (lf 13825605710) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933327044768) (lf 8560036922513145774088) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925283) (lf 1044936280431722544) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 128105521160357) (lf 123156577386536) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 1044925280483049484) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 140753863868476) (lf 136905372803273) (lf 136905372803273)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 1008908582655885370) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 855775192826560524) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 8781695118660283990078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900799099506311300) (lf 3408249) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460905) (lf 9150503900445091135552) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353681) (lf 8560145012202737745934) (lf 132506252353681) (lf 132506252353681)) (lf 62129722499121)) (node (node (lf 1220755) (lf 1008918479804039244) (lf 1220755) (lf 1220755)) (node (lf 136901614297257) (lf 116010826154026) (lf 136901614297257) (lf 136901614297257)) (node (lf 679963) (lf 7674593222366639472676) (lf 679963) (lf 679963)) (lf 2023607)) (node (node (lf 319523) (lf 1117024658647875696) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7674611221371986198536) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 140749300006960) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3539273) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 16107536496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697860) (lf 104457765879820) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 1153051262549065832) (lf 16040943787) (lf 16040943787))) (node (node (lf 1207006482449645572) (lf 131954482741360) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289920815357227327522) (lf 9150503904843137646664) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 7674638249566820237332) (lf 64327135043605) (lf 64327135043605)) (lf 132507057856721)) (node (node (lf 819742003734659206) (lf 756691608480841758) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 134154580066420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 1062939679261163556) (lf 6241820749) (lf 6241820749)) (lf 9445854497302812360920)) (node (node (lf 15369314469) (lf 7527109338470707314718) (lf 15369314469) (lf 15369314469)) (node (lf 7822338331541218279556) (lf 1044936277747367944) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 8707908134668730171440) (lf 15906676933) (lf 15906676933)) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 11879637135) (lf 109963377180726) (lf 11879637135) (lf 11879637135)) (node (lf 1712209) (lf 140753326931980) (lf 1712209) (lf 1712209)) (lf 1080994218402152620)) (node (node (lf 13892722831) (lf 1116999921246863400) (lf 13892722831) (lf 13892722831)) (node (lf 16443187349) (lf 136353133035596) (lf 16443187349) (lf 16443187349)) (node (lf 103367511432038938879508502) (lf 1062946279820984368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7852679219)) (node (node (lf 12550627475) (lf 113261241565262) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 140746615259144) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622460577) (lf 1153018272770555942) (lf 123709622460577) (lf 123709622460577)) (lf 17249001663)) (node (node (lf 15503646887) (lf 113260301500446) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 8560226073697495678984) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 936856486981271620) (lf 15638257831) (lf 15638257831)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731369638) (lf 109963645616186) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595533) (lf 6494001589552452780046) (lf 132505178595533) (lf 132505178595533)) (lf 1974511)) (node (node (lf 792721505079378056) (lf 12214362166) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 135802102669491) (lf 116009885581324) (lf 135802102669491) (lf 135802102669491)) (node (lf 729173) (lf 936856485370658884) (lf 729173) (lf 729173)) (lf 16712114405)) (node (node (lf 855771900802187414) (lf 12886081600) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926223011888) (lf 6493992579054663139336) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892581) (lf 140748897353770) (lf 1892581) (lf 1892581)) (lf 141303419248833)) (node (node (lf 92919941079177) (lf 9150485872852442087464) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 792714901499052044) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 1062963868517138492) (lf 136905372803303) (lf 136905372803303)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 8560118009301034123400) (lf 927851485944463432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 855780690384781324) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 9003056050843736145988) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812294115631236) (lf 3506553) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174817457) (lf 8855365002464456196160) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906966672) (lf 8560226076996030562318) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13577312604388730732592)) (node (node (lf 1745045) (lf 13826023502) (lf 1745045) (lf 1745045)) (node (lf 1116998273120780456) (lf 1062965521945559082) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056413) (lf 828759099465662500) (lf 2056413) (lf 2056413)) (lf 1693419988264484952)) (node (node (lf 1368227) (lf 7527028273677414498334) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 7010555456314998652936) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8781505959779352690736) (lf 7047258149) (lf 7047258149)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 8264979114614571089974) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 129749620326412) (lf 1695823) (lf 1695823)) (lf 1639371844329750628)) (node (node (lf 1171471) (lf 1335440) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 747687708834709540) (lf 134704470204565) (lf 134704470204565)) (lf 132507057660081)) (node (node (lf 1261056275651919880) (lf 1080950781652107294) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1126002723126591642) (lf 17181597756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 7674728330355460833316) (lf 14832804045) (lf 14832804045)) (lf 9445854497302006923448)) (node (node (lf 1368103) (lf 7527136360068471586846) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 140749837500424) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1153051258790969392) (lf 15369543845) (lf 15369543845)) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 16040468623) (lf 113261912113206) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 7674512145478718750734) (lf 53331750412361) (lf 53331750412361)) (lf 1080994217999302828)) (node (node (lf 13892706439) (lf 131952938975299) (lf 13892706439) (lf 13892706439)) (node (lf 134152768077972) (lf 9150593983432754987092) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777815) (lf 140749435043890) (lf 1777815) (lf 1777815)) (lf 9224480056519836713138)) (node (node (lf 10738679956) (lf 1116992772810670134) (lf 10738679956) (lf 10738679956)) (node (lf 12953575583) (lf 828740405888663560) (lf 12953575583) (lf 12953575583)) (node (lf 1013430876934635680) (lf 140748628918310) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 140754267586750)) (node (node (lf 26940786663461) (lf 131951999451166) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1153035862943596552) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1062963873617641552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176328683662) (lf 116560715481146) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353743) (lf 7231916388498450808846) (lf 132506252353743) (lf 132506252353743)) (lf 16040911055)) (node (node (lf 936845490254913672) (lf 918836589504331834) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 101717107859607) (lf 950352989393338382) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1062963872007028816) (lf 8120901705) (lf 8120901705)) (lf 2023543)) (node (node (lf 10805829777) (lf 13422952520) (lf 10805829777) (lf 10805829777)) (node (lf 106115288670369) (lf 7674584199774221926408) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876131) (lf 8560226092389193351210) (lf 1876131) (lf 1876131)) (lf 3195139)) (node (node (lf 101716168335497) (lf 9150503887250951602216) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906121) (lf 114359947362316) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 1062977062656868412) (lf 136904835915945) (lf 136904835915945)) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 1342130966965346338) (lf 927853684967718988) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928551661581) (lf 1062946276330831884) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1153055658179723332) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 106114751766673) (lf 116561118134336) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 1153049057485979662) (lf 696403) (lf 696403)) (lf 132507192107185)) (node (node (lf 188423) (lf 15033172003) (lf 188423) (lf 188423)) (node (lf 67624193466427) (lf 950373882396278832) (lf 67624193466427) (lf 67624193466427)) (node (lf 1728667) (lf 7674638258362913259556) (lf 1728667) (lf 1728667)) (lf 141303956283625)) (node (node (lf 55528088969221) (lf 6863008537417445982238) (lf 55528088969221) (lf 55528088969221)) (node (lf 97926681115943859833552900) (lf 8707655911099364409352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8707746005082144538672) (lf 7852564549) (lf 7852564549)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 129754184655018) (lf 7527136373262611120182) (lf 129754184655018) (lf 129754184655018)) (node (lf 100948774286038799349235726) (lf 1044939574134423564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1639371844329701452)) (node (node (lf 1216014781350232070) (lf 756691603313459230) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 8929061901273685835922) (lf 136352864600136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 1071946882005975076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303419117745)) (node (node (lf 2080595987) (lf 864783497096069160) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244535) (lf 639585914816921608) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 8781587017975575740452) (lf 778319) (lf 778319)) (lf 2056427)) (node (node (lf 88859811120682653817520134) (lf 105563719991326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 1062924286098374664) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 1153025970157371442) (lf 7047274567) (lf 7047274567)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 12819193999) (lf 9150593966940080570422) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 936836692953399310) (lf 62127843418185) (lf 62127843418185)) (lf 1648379043718709326)) (node (node (lf 114908697059465) (lf 1597612) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 136353669906516) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 114361558630480) (lf 2023623) (lf 2023623)) (lf 1675405039932162148)) (node (node (lf 14765211796) (lf 927843787484020794) (lf 14765211796) (lf 14765211796)) (node (lf 12819292319) (lf 828743704423596040) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1153051258119880742) (lf 843877) (lf 843877)) (lf 17249018097)) (node (node (lf 57727649128487) (lf 7084387486198430908456) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 1153051256106614792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 140753461772398) (lf 66528037642281) (lf 66528037642281)) (lf 3326247))) (node (node (node (lf 4899282953) (lf 3482023) (lf 4899282953) (lf 4899282953)) (node (lf 1369155863667154984) (lf 7527172407557188288576) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178579145) (lf 9002803819577788989454) (lf 132505178579145) (lf 132505178579145)) (lf 62129856946281)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 114359947386960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 1062977066146562152) (lf 14564368585) (lf 14564368585)) (lf 7986798647)) (node (node (lf 123705863954577) (lf 13691387980) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027620231119024) (lf 6494001586253917896712) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 101166881407024) (lf 1892515) (lf 1892515)) (lf 3260675)) (node (node (lf 97318121808009) (lf 113260972589096) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 792723697592205324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1099008059235991612) (lf 136904835899593) (lf 136904835899593)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 1008919577772163150) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 107764488110092) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 8781713142954398154832) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 13087637648) (lf 13624500363) (lf 13624500363)) (node (lf 132504104607913) (lf 131954281152576) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728707) (lf 6493992585651732906004) (lf 1728707) (lf 1728707)) (lf 141303419363537)) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 116012436881488) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020867216195738) (lf 1153018272636338212) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 141303956185305)) (node (node (lf 1315106069256880132) (lf 7822239229252087496734) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111478853765) (lf 101164197052424) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 8707800048277673082928) (lf 16443580645) (lf 16443580645)) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (node (lf 12819243179) (lf 105565330604086) (lf 12819243179) (lf 12819243179)) (node (lf 936862535504150670) (lf 1071971067906097164) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507057823917)) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (node (lf 12013838485) (lf 116561923440716) (lf 12013838485) (lf 12013838485)) (node (lf 974931) (lf 101166882226224) (lf 974931) (lf 974931)) (lf 9445818464107209818288)) (node (node (lf 1269907) (lf 1080956279210246184) (lf 1269907) (lf 1269907)) (node (lf 106115691405495) (lf 74770817318920) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 7010555472807673069606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249034487)) (node (node (lf 15503532199) (lf 9150503881753393463326) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 8560145008904202862600) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 129754720993340) (lf 6912794663) (lf 6912794663)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 16040583335) (lf 7379562422871689527354) (lf 16040583335) (lf 16040583335)) (node (lf 12396716473473078771784) (lf 6493992582353198022670) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16175194343)) (node (node (lf 97317584773257) (lf 1008906383028650038) (lf 97317584773257) (lf 97317584773257)) (node (lf 11437512780695877238806) (lf 116009886015530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 17181179964) (lf 1777753) (lf 1777753)) (lf 136905641320661)) (node (node (lf 10551960982613777399830) (lf 1116994971833925690) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 936836692550746120) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1153018273038991402) (lf 942183) (lf 942183)) (lf 17248952513)) (node (node (lf 57727112224777) (lf 8855301938875533361192) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 792711602964119564) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1044942872669356092) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260715))) (node (node (node (lf 92918464454789) (lf 3277173) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686313) (lf 8855337980866691924032) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579089) (lf 882783596854083598) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913457)) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 950356289404665892) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 6494001601647080685604) (lf 16711885001) (lf 16711885001)) (lf 16712130743)) (node (node (lf 15101075617) (lf 14228258900) (lf 15101075617) (lf 15101075617)) (node (lf 1153027619828400288) (lf 1153012773199069192) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990851) (lf 140749837828144) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 128104447385737) (lf 131952670539816) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 1062939679260966924) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 7674728344649111994430) (lf 136905372803241) (lf 136905372803241)) (lf 3178813))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 12483657786) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893197963) (lf 1062940778772611084) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 8781713133058793504830) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653521) (lf 112163071557696) (lf 11879653521) (lf 11879653521)) (node (lf 8855446076609906966728) (lf 7674728318260832927758) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129454063665)) (node (node (lf 14295408787) (lf 1080976073842098252) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 950367284923760682) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 8560036937906308562980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 352291) (lf 16107307120) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8560054936911655288840) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 7231979457584931782704) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 16644407416) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298815690) (lf 107756703416332) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15772246187) (lf 1153052362060709992) (lf 15772246187) (lf 15772246187))) (node (node (lf 147339658502154) (lf 136350381768824) (lf 147339658502154) (lf 147339658502154)) (node (lf 11289920813158002606098) (lf 112163608428616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632900) (lf 1062930883168141332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057856689)) (node (node (lf 153933104447496) (lf 837756401773658142) (lf 153933104447496) (lf 153933104447496)) (node (lf 1126004372998078634) (lf 17181597880) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 140748494700580) (lf 15101305045) (lf 15101305045)) (lf 9445854497302812360888)) (node (node (lf 11611185285) (lf 7822257243650597011486) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1062950676256882696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 8781695110963702595632) (lf 15906676901) (lf 15906676901)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 16040468647) (lf 9150503894947532996662) (lf 16040468647) (lf 16040468647)) (node (lf 44535523156041) (lf 140753461166092) (lf 44535523156041) (lf 44535523156041)) (lf 8855504637150434525356)) (node (node (lf 10671480971) (lf 11275624488) (lf 10671480971) (lf 10671480971)) (node (lf 16443023509) (lf 9150539936938691559502) (lf 16443023509) (lf 16443023509)) (node (lf 1777875) (lf 1071953479075741744) (lf 1777875) (lf 1777875)) (lf 16577896691)) (node (node (lf 12550627467) (lf 1409168) (lf 12550627467) (lf 12550627467)) (node (lf 12953575607) (lf 6051171642093026263048) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441441) (lf 1044936279760633894) (lf 141302345441441) (lf 141302345441441)) (lf 17248936127)) (node (node (lf 15503515783) (lf 116558836432926) (lf 15503515783) (lf 15503515783)) (node (lf 57729259986953) (lf 8707800026287440527368) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1044942878038360132) (lf 16040911015) (lf 16040911015)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 1071953479747289230) (lf 112162668904506) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858316945) (lf 6494019603950962294798) (lf 114912858316945) (lf 114912858316945)) (lf 16175194319)) (node (node (lf 936836693155233928) (lf 13087719478) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015777091751) (lf 116010288283660) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 1044942876427747396) (lf 6510288969) (lf 6510288969)) (lf 16712114389)) (node (node (lf 855771900802187406) (lf 918844284810657864) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115691389105) (lf 828752500516749320) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 1153025969620500522) (lf 1925349) (lf 1925349)) (lf 1157561459784024256)) (node (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 882786895388639244) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1071971067906097212) (lf 132506789404873) (lf 132506789404873)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034107016) (lf 1008916279237279816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 882802288551657484) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1153049061109858372) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 113262583201856) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 9002947934765865107470) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192107241)) (node (node (lf 14295408773) (lf 1008922877850550356) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1071972721200316458) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 792723698397610020) (lf 1810587) (lf 1810587)) (lf 1693419988130267224)) (node (node (lf 1400995) (lf 8264898036627138740254) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 7231916385199915925512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1153025970023153712) (lf 7852630117) (lf 7852630117)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 96768634470564) (lf 9150422830154240180278) (lf 96768634470564) (lf 96768634470564)) (node (lf 61028331806735) (lf 130849266171916) (lf 61028331806735) (lf 61028331806735)) (lf 13429734148749317144652)) (node (node (lf 43432789794827) (lf 1179715) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308953267) (lf 123158724870216) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 792723705108496420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419314385)) (node (node (lf 153937533648904) (lf 1116979578671136798) (lf 153937533648904) (lf 153937533648904)) (node (lf 173727132655674) (lf 17180647484) (lf 173727132655674) (lf 173727132655674)) (node (lf 1810645) (lf 8781532974780047196196) (lf 1810645) (lf 1810645)) (lf 9445854496202495295672)) (node (node (lf 10846928731713944436742) (lf 7600923336363444011038) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 882780298319200264) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 1153052358302613552) (lf 1892455) (lf 1892455)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 12819194023) (lf 8855392018564662329398) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434569) (lf 738678309348737038) (lf 62127843434569) (lf 62127843434569)) (lf 1957999)) (node (node (lf 13892837519) (lf 1409059) (lf 13892837519) (lf 13892837519)) (node (lf 134152365310100) (lf 123159530176596) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728711) (lf 12349341756) (lf 1728711) (lf 1728711)) (lf 2007157)) (node (node (lf 120957017735316) (lf 12214992950) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819325111) (lf 7674485120582419595272) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430691488) (lf 8560145025396877279270) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 140754267521214)) (node (node (lf 22542605918217) (lf 136350046027806) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 8781695088973470040072) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 140751448506448) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 7674638246268285353998) (lf 123709085573265) (lf 123709085573265)) (lf 1958119)) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 116010825924622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729161) (lf 1071971071261786192) (lf 729161) (lf 729161)) (lf 8121147495)) (node (node (lf 12953329823) (lf 927853683088670796) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695665) (lf 8560027915313891016712) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 1153035865225297962) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 128105521160359) (lf 112161460944936) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 130852622024716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 1071984262045827132) (lf 128108608430249) (lf 128108608430249)) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 1342130965958639626) (lf 1008918478260535372) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947140) (lf 1071953475719790604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255266859) (lf 8707908152260916215888) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607917) (lf 8855446067257749012544) (lf 132504104607917) (lf 132504104607917)) (node (lf 942163) (lf 8781713106670514438158) (lf 942163) (lf 942163)) (lf 141303419363561)) (node (node (lf 450583) (lf 15033720928) (lf 450583) (lf 450583)) (node (lf 33539064487979) (lf 116010826219570) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 8560081973902582349860) (lf 2056395) (lf 2056395)) (lf 141303956283609)) (node (node (lf 1315073083908046852) (lf 7084369466302363254814) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 117111747322053) (lf 8781442887394336833544) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 8781532981377116962864) (lf 7852564517) (lf 7852564517)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303844) (lf 7822284278442500816950) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644899552838074382) (lf 1071964470836232204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 1008913529518686238) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416606373) (lf 8855365009061525962828) (lf 12416606373) (lf 12416606373)) (node (lf 9003002017000365523092) (lf 140748495519780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818464107210014928)) (node (node (lf 2080595979) (lf 900812294115098664) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 738665108095467528) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 1153049058962374692) (lf 778271) (lf 778271)) (lf 2056379)) (node (node (lf 10847144912192639614982) (lf 7527172388865490616350) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 140746615652360) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 8560226096787239862322) (lf 7047274535) (lf 7047274535)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 16040583339) (lf 123157516910646) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192781) (lf 1098966279539032078) (lf 62128917192781) (lf 62128917192781)) (lf 1648379043718676558)) (node (node (lf 97317584773263) (lf 864791194952532022) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437260579116744491030) (lf 131956428636256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1630359) (lf 17181376672) (lf 1630359) (lf 1630359)) (lf 13724918087124272316500)) (node (node (lf 14765260948) (lf 954865385248292922) (lf 14765260948) (lf 14765260948)) (node (lf 1564855) (lf 7674512142180183867400) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 7231916403891613597738) (lf 876645) (lf 876645)) (lf 17249018081)) (node (node (lf 57727112241161) (lf 7379535391378320605224) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 87970459795468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1062953972912341052) (lf 62129453998121) (lf 62129453998121)) (lf 3162411))) (node (node (node (lf 9740205152082650513412) (lf 3506545) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 167133284016168) (lf 7600959383852160712768) (lf 167133284016168) (lf 167133284016168)) (node (lf 114912724066449) (lf 1153018271159943182) (lf 114912724066449) (lf 114912724066449)) (lf 62129856946257)) (node (node (lf 12013707411) (lf 954868685058244672) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 116012436684880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1071984265401319528) (lf 16711885013) (lf 16711885013)) (lf 16712130803)) (node (node (lf 123708011454623) (lf 1008919575893114958) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231119008) (lf 828753600028393480) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 882806693846089776) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 128104984289445) (lf 9150539916047970631720) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 882795691481792524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 140753326932028) (lf 136904835899561) (lf 136904835899561)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 13825835086) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 114361557975052) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1153051260938453072) (lf 15906726059) (lf 15906726059))) (node (node (lf 909820593553129611) (lf 107214598701110) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 132503030800529) (lf 136352327729216) (lf 132503030800529) (lf 132503030800529)) (node (lf 1990867) (lf 7231862348601457147924) (lf 1990867) (lf 1990867)) (lf 141303419363505)) (node (node (lf 10671546503) (lf 16107044931) (lf 10671546503) (lf 10671546503)) (node (lf 34638576050203) (lf 127557510299752) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 1044936279626416164) (lf 1810525) (lf 1810525)) (lf 141303956185273)) (node (node (lf 11611218085) (lf 8264961087021922041886) (lf 11611218085) (lf 11611218085)) (node (lf 125908377247941) (lf 855785093397463048) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8781587024572645507120) (lf 15638241477) (lf 15638241477)) (lf 3326223))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 11879669903) (lf 7527172402059630149686) (lf 11879669903) (lf 11879669903)) (node (lf 1071971074416656526) (lf 140751447654412) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507057627309)) (node (node (lf 9731956871) (lf 900827139132686376) (lf 9731956871) (lf 9731956871)) (node (lf 16443138213) (lf 123158993305676) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 882802294725836848) (lf 974919) (lf 974919)) (lf 9445818464106941382832)) (node (node (lf 1269899) (lf 11275468840) (lf 1269899) (lf 1269899)) (node (lf 12953575611) (lf 882780298318807048) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348696) (lf 7231916401692590342182) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249034479)) (node (node (lf 100616656707719) (lf 112160789856286) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 8781505937789120135176) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 17181376572) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 16040386703) (lf 7822284280641524072506) (lf 16040386703) (lf 16040386703)) (node (lf 12396716473473078755400) (lf 7231862345302922264590) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507192058063)) (node (node (lf 114909770817673) (lf 1008913531129298998) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512784544503480342) (lf 950352988990685192) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 936853186835775550) (lf 6510288981) (lf 6510288981)) (lf 16712114419)) (node (node (lf 10551960982613777367054) (lf 12483428410) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260913) (lf 1044923083607834632) (lf 35738356260913) (lf 35738356260913)) (node (lf 843843) (lf 1153019372550635562) (lf 843843) (lf 843843)) (lf 17248821441)) (node (node (lf 57727649128457) (lf 105564391079976) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 936826793187459084) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 1062957271447273532) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3309941) (lf 110510650499205) (lf 110510650499205)) (node (lf 12953460909) (lf 9150485886046581620800) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 1044913185855340558) (lf 132506252353737) (lf 132506252353737)) (lf 62129856716849)) (node (node (lf 5704425491) (lf 12886237248) (lf 5704425491) (lf 5704425491)) (node (lf 16711622839) (lf 950352991003951142) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454554312) (lf 828753601907441700) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2023667)) (node (node (lf 123708011454609) (lf 1080987065535823968) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 6494019600652427411464) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 936845484885508144) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 101716705222793) (lf 136350717116456) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302214667) (lf 1071946878649925644) (lf 5302214667) (lf 5302214667)) (node (lf 132506789159081) (lf 8560172060188781084734) (lf 132506789159081) (lf 132506789159081)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 90119) (lf 90119)) (node (lf 8560118009301034123428) (lf 12886310976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 792726996127137804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 8781587035567761784900) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174686377) (lf 7822347334334842257472) (lf 16174686377) (lf 16174686377)) (node (lf 8265082710607389065360) (lf 8781532962685419290638) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13577312605488510992464)) (node (node (lf 1220741) (lf 13691543628) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 950373881993625642) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 1153012775078117412) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312)) (node (node (lf 417827) (lf 16644178040) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 828759097586614280) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8560145030894435418160) (lf 7852597349) (lf 7852597349)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 7527109351664846848054) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464516) (lf 114354578489356) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1153055660595642472) (lf 1941613) (lf 1941613))) (node (node (lf 1207006482449645572) (lf 136352529252472) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289920815357025861650) (lf 8855365006862502707272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 140747420958740) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347153)) (node (node (lf 1261056275651919880) (lf 900806796556959774) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1126004372998078618) (lf 129756532932668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 7674701308757696561188) (lf 15101305037) (lf 15101305037)) (lf 9445854497302812229816)) (node (node (lf 15369347237) (lf 102265185058846) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 1071957875511640072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1153049059767681072) (lf 16443547845) (lf 16443547845)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 12819243151) (lf 112162400469046) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412365) (lf 6272559595874242691086) (lf 53331750412365) (lf 53331750412365)) (lf 1080994218401956012)) (node (node (lf 13892706443) (lf 11274838056) (lf 13892706443) (lf 13892706443)) (node (lf 101167016476820) (lf 123159127523406) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777863) (lf 140749300826160) (lf 1777863) (lf 1777863)) (lf 16443662515)) (node (node (lf 10805797013) (lf 837769595913191478) (lf 10805797013) (lf 10805797013)) (node (lf 12953575583) (lf 6124958618387998687240) (lf 12953575583) (lf 12953575583)) (node (lf 141302345375905) (lf 140749837746214) (lf 141302345375905) (lf 141302345375905)) (lf 16846282943)) (node (node (lf 8486322021408760414342) (lf 123155906297886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 8781587002582412951560) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1062957276547874884) (lf 16577781927) (lf 16577781927)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176731369614) (lf 8855364999165921312826) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 7231889366900686536718) (lf 132505178595529) (lf 132505178595529)) (lf 16040943823)) (node (node (lf 936845489248256136) (lf 864793393975787578) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091735) (lf 14161477644) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 140750643003460) (lf 8120967257) (lf 8120967257)) (lf 16443547861)) (node (node (lf 855771900802154638) (lf 927851484065415240) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691389089) (lf 738665109706276872) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 7674728333653995716650) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 101716705222823) (lf 8265060171711282511912) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107668971721) (lf 90170691190796) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 1098992666072973372) (lf 132506789404841) (lf 132506789404841)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1080973873275338824) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 936845484885409804) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1153051260133146692) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 97318390276241) (lf 8855392024062220468288) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609772716176) (lf 1153035863346249742) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363565)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 140751649718314) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 7010555471708161441828) (lf 1728715) (lf 1728715)) (lf 141303956300009)) (node (node (lf 1466531) (lf 92369580261406) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7674638242969750470664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 7674728336952530599984) (lf 7315693637) (lf 7315693637)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 102266795671606) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 43435743043599) (lf 17180360716) (lf 43435743043599) (lf 43435743043599)) (lf 1639371844329750604)) (node (node (lf 43432789794823) (lf 1597584) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308986035) (lf 9150666034429723279432) (lf 16308986035) (lf 16308986035)) (node (lf 8117540287063797563540) (lf 882795697656070180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419314353)) (node (node (lf 153937533632520) (lf 10604380190) (lf 153937533632520) (lf 153937533632520)) (node (lf 21206900794) (lf 140751649931332) (lf 21206900794) (lf 21206900794)) (node (lf 1810637) (lf 8560226089090658467876) (lf 1810637) (lf 1810637)) (lf 2056315)) (node (node (lf 10847144912192706764834) (lf 7822284265248361283614) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6912860231) (lf 936823494652952584) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 1062947375842558002) (lf 7449944167) (lf 7449944167)) (lf 3522841))) (node (node (node (lf 882795696851320965) (lf 3539297) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11476983951) (lf 9150539923744552026166) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192783) (lf 792721504877281294) (lf 62128917192783) (lf 62128917192783)) (lf 1648379043718709350)) (node (node (lf 88520417992841) (lf 1409187) (lf 88520417992841) (lf 88520417992841)) (node (lf 134152767963284) (lf 9150666041026793046100) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023635) (lf 104465953980478) (lf 2023635) (lf 2023635)) (lf 66528306159701)) (node (node (lf 120957017735316) (lf 864793392700719162) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819325111) (lf 8781289765007005958152) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430625952) (lf 8560226090190170095654) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 140753999085758)) (node (node (lf 57727112241189) (lf 11544100904) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 1153049057083326472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642341) (lf 140753059119208) (lf 66528037642341) (lf 66528037642341)) (lf 3260711))) (node (node (node (lf 2751537159) (lf 3441009) (lf 2751537159) (lf 2751537159)) (node (lf 62126769446953) (lf 131953878499386) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595473) (lf 8560081961807954444302) (lf 132505178595473) (lf 132505178595473)) (lf 1958095)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 950352989795991572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991321) (lf 1098992669026058320) (lf 991321) (lf 991321)) (lf 8121147447)) (node (node (lf 15100813471) (lf 1008918476381487180) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695649) (lf 8781388844198808289288) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 9003056036550084984874) (lf 1990887) (lf 1990887)) (lf 3227907)) (node (node (lf 128104447402121) (lf 8265069178910537269288) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 17181179916) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 140753058463804) (lf 136905372803301) (lf 136905372803301)) (lf 3277107)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 1080976072298594380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 1098975073886666764) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 8781695128555888640080) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 107213659177000) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833297) (lf 9150593972437638709312) (lf 132503030833297) (lf 132503030833297)) (node (lf 679955) (lf 1153051256509267982) (lf 679955) (lf 679955)) (lf 132507192074449)) (node (node (lf 3691241495) (lf 15033172035) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487963) (lf 14161477692) (lf 33539064487963) (lf 33539064487963)) (node (lf 1663131) (lf 8781442902787499622436) (lf 1663131) (lf 1663131)) (lf 141303956283577)) (node (node (lf 1315106069458231330) (lf 7379517371482252951582) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 125907840344261) (lf 1153018270757289992) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1153029268558086192) (lf 6778560549) (lf 6778560549)) (lf 3211535))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 129754184655012) (lf 8855301946572114755638) (lf 129754184655012) (lf 129754184655012)) (node (lf 131405666967695) (lf 140750642249740) (lf 131405666967695) (lf 131405666967695)) (lf 130307900154029)) (node (node (lf 9731956875) (lf 1116999920575774750) (lf 9731956875) (lf 9731956875)) (node (lf 12416606357) (lf 9150512914241415659596) (lf 12416606357) (lf 12416606357)) (node (lf 729111) (lf 936839992696242214) (lf 729111) (lf 729111)) (lf 9445818464107210014896)) (node (node (lf 3959676955) (lf 927833891879370792) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 792708304429219848) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 8781713118765142343716) (lf 1843297) (lf 1843297)) (lf 16846315707)) (node (node (lf 12282306727) (lf 9150485867354883948574) (lf 12282306727) (lf 12282306727)) (node (lf 13490512007) (lf 7231979435594699227144) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 1153035865762168882) (lf 7449927719) (lf 7449927719)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 16040419471) (lf 131953610063926) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 140748226936846) (lf 62128917192777) (lf 62128917192777)) (lf 1648378493627318350)) (node (node (lf 114909770817679) (lf 878307492667850806) (lf 114909770817679) (lf 114909770817679)) (node (lf 11437512784544503578662) (lf 136354475212896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 114359947362364) (lf 2023575) (lf 2023575)) (lf 1675403390463279188)) (node (node (lf 1302559) (lf 1008908580776837178) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 792721504474628104) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 7674638261661448142890) (lf 942181) (lf 942181)) (lf 17249018049)) (node (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 738668406630367244) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 140750239547452) (lf 66527500509225) (lf 66527500509225)) (lf 3195179))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 92918464454791) (lf 92918464454791)) (node (lf 167133284139057) (lf 7822320312737077985344) (lf 167133284139057) (lf 167133284139057)) (node (lf 132506252353741) (lf 7674647253467540111374) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946225)) (node (node (lf 12013723795) (lf 954870336271843392) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 17181179987) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 140753058922600) (lf 15101272265) (lf 15101272265)) (lf 2040055)) (node (node (lf 12953329809) (lf 1080977169931173966) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231053472) (lf 7674593206973476683784) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925315) (lf 936849889374634032) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 101716168319113) (lf 9150593959243499175976) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 936838887815544844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 140753461166140) (lf 128108474212521) (lf 128108474212521)) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 14228488276) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 129754720993292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 1153052360450097232) (lf 16846282987) (lf 16846282987))) (node (node (lf 147335430619140) (lf 112163273441356) (lf 147335430619140) (lf 147335430619140)) (node (lf 132504104607889) (lf 7600977402648716738632) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728659) (lf 6494019607249497178132) (lf 1728659) (lf 1728659)) (lf 132507191877809)) (node (node (lf 12282224791) (lf 16107724912) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 129756533555308) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 140749837729828) (lf 6510321749) (lf 6510321749)) (lf 141303956054201)) (node (node (lf 95119098552453) (lf 9150404802561591132190) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 882806691161735176) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 9002947953457562779696) (lf 15638241445) (lf 15638241445)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 16040468651) (lf 7822320307239519846454) (lf 16040468651) (lf 16040468651)) (node (lf 1071971074416623758) (lf 140753058463756) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 130307497500845)) (node (node (lf 113809185431687) (lf 1008913530189774888) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416491669) (lf 9150666036628746534988) (lf 12416491669) (lf 12416491669)) (node (lf 581655) (lf 936845490254381104) (lf 581655) (lf 581655)) (lf 9445818463007429755056)) (node (node (lf 1532059) (lf 109962706681928) (lf 1532059) (lf 1532059)) (node (lf 12953575611) (lf 936823494652559368) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457315920) (lf 7674638259462424887334) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17249034431)) (node (node (lf 127005875314855) (lf 8265069173412979130398) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 7674728314962298044424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 936853188446388286) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 16040583311) (lf 8855301948771138011194) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 7674584203072756809742) (lf 114912858317001) (lf 114912858317001)) (lf 16175194343)) (node (node (lf 114910844559497) (lf 12214255651) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 116010825875464) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 1044939577892864062) (lf 5973385289) (lf 5973385289)) (lf 16443662549)) (node (node (lf 105014166282391) (lf 900825488254632000) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926223028284) (lf 140748226887688) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 140749837778986) (lf 942187) (lf 942187)) (lf 141303956250849)) (node (node (lf 97318121824421) (lf 7527172394363048755240) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 1071934784021839884) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487591464) (lf 140750642249788) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 109964048269376) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 1062927584633257998) (lf 123709085524113) (lf 123709085524113)) (lf 62129722695761)) (node (node (lf 5704425477) (lf 13087801408) (lf 5704425477) (lf 5704425477)) (node (lf 106115288719529) (lf 116010826121254) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 7010510435711887654948) (lf 761939) (lf 761939)) (lf 16577880247)) (node (node (lf 1008911880453079184) (lf 1117015862554853472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 565315) (lf 828755799051681800) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1044931877553012784) (lf 1597603) (lf 1597603)) (lf 3178761)) (node (node (lf 128105521225897) (lf 1008906383632629814) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893214411) (lf 792724797103849484) (lf 13893214411) (lf 13893214411)) (node (lf 136904835670185) (lf 8560226103384309628990) (lf 136904835670185) (lf 136904835670185)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p26187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc1ae80a704e6102442ac6710c811db638c8ba08ed31a34302472d80d2071a392c04b09550da639284c90e59085e3f281af90fe21620a2c369035e07845d04143828a050c01541af97420ad45cc8b7706d2072442a8b83030a085c5d081f9178616d472c87d70eda1f2c0d782d31772395c5a687d50ed21f845c7825f178e19ec13a4e5996ee0da45d081f9178616d442a8b8303923964738c315175d39660c282130422157c003800b036210a4153491d830a1f243ea81b1000e0852465c8910f1518c63188bc4918f1f643b88e569133184c5e347678ece003242acba11132188c42a489986d207845bb818303f22f0c10b8b8f178e19ec0ce82c1056a2f245cc85870d86215430e8bc50d72232c3fd4855975e215415a8b99061e2ee415f8b5501de0da40ce830d03f22f0c0f08b770b6a060c0e482170312088c43e8253011a1f2c5a680e7167e1db402b8899006e1dae3b5800c90ab231c42a491b8b4a190a463c8c706d207845bb818305820afc5e48b550d8603bc15348c786d207240f08b7703f22f0c2da87eb0eda1f2c43ec183035e06c41698057177221e61298b4c8fd321e4448885684f33a3413c439386fe164c25183928f5f107420c851a86d33a645e48ba110fa0da40248b551d322f240268bbf09462ebc01680111742069415a8b99030e03bc080879f0ed21fa415383151cb22e0a3bec12d0efa1eba1b4c369179521f63618855856a2e621b4c85506d121de28a84248ef31b5c080877910f921567388b5517422ebc74c8bc9031216940d48229056a2e0c5cc8185062a1b0c07782a71d0e1fb443f87d886d339c45aa8ba1175e3a645e48217171e2f142c6836910aa2f0c340891d1446246c48f82b5034e2e6436180ef0ff62f1c46387e90ed2217c43b86330dae102475548c7854e0c5475747fb8c1e16bc3fd485586d23a645e48bc50b1a2e8410b859f0e3a180c15a85ad0b7a2e645e38e2f030e1b0c307891d0ff718ac2b0885f111e21421b4ce9917922ebc5e2858d1ce22d545d086710ff62f0c38e8695178e0ad43078b990c56061c36180ef10be1da43f482a7054a0c3c1688bb906d20c2a3fdce9917922ebc5e28b551742085c5c785cd0d720ad45cc81870d8603bc42a8bb9061e0d74153832d0ff61fa242ace9917921b0c5d7858d042e2e3c0c3825504b62e0c5bb831503a616d446388549d5f0c3c5c1825517713ab601b809e8e1f170c0e3860300ce01a438d870f09b139763ea87691cb93aae25084a307522efa754c38307513a9e39886ca9d4b16f43024ea38b7a180a40ac8151d4321a443d47fb911e1fea74fc25b17713a763c58e9b91221f8a72ccb3f177e085c5c78189061a0c3c1118bb90c3a094c5e284231cb13a661608ba09cbb1e2404f48659cba08523bdc77b10c93a5e44787c89cb3104c72c4e958362015c5a64e938812029a3b8c7710f99215674886110fbe15843bd88549d2318441094e8f8c82186430d851a9d1b1f2444787e09d17048417a4e898fc209d2743cb3f1d0b02441084e838f963a0644887d68eeb1dd43f74e7f9cd21e2273ec383009a16ac1d24e77848e2d323d1c383009a16ac1d347798ef21e8a734c88f0fa9085e10b8e69174110a63e588910fd5108e2148509084539be7228152842f39bc5df85ab04562f145d78b3f044a2e0c0d286111ce22d5410b8b99057a2f242c68b55006e02443088ae11cee18c473dc0a71cf3218c3c8c8430f2139de1c18409074a0ea473ac4f31ce714b42584217806e0e0c0488185062a03bc10b87d50ed21e243cf80a70202102425083a89ce30afc5d04e6f967e08945c1809104562f143088185175e163c209803b1cde2e6418a82171cbb1f543b48e5c9cdf00ec1bf82bb057a2d545e484a3014e0e4c735c78d102721fc4094e6983e2399c5df8e6b005a01245aa82b505822e645e48baf030e03bc36184a3020239a43cf4e6d8122029a735c1f11cce2efc0c481a9057e0ad4160858316aa2e645e48baf01de128c0c386c30dae21dc734c7690fd20a9c18a830f170608ec5dc4e67831201342d581a89ccb2184731c87f0f8139862c8803d0335397e312809b044539763c480a69cb718b43ea888f10bd396613680e71281192e29284f10a95191e32385650c95395e0c28057036125b644a87b092cf259c4b68453088a25da4b3c96d12d211244b3496d92da25c422689649cab01542da81b09ca7063c722802b01ea0532728c20b040a167c3004e4f834a041c1674e4d827a026c28d454582f60c141bd45438a8a150c3a4851508712226444882190e62082725c4f708fe152a724c0bb07c1182e15b81548c13182c2b186089c8f126427884d896db074c0e58b6c8e7313e43af854c87c304e40b043d787c20f5c26c47378656188639c87370b010fde0a0802a87e30fdc26383f089570e0c25585a70751187e310861f0a35391609d813d0055390e42385e1912620ca2efc5e10aa6177a720c3b307fe117c21d4e3f84360ca271ec3b3087d38ee39a874c905f11c4293854890231ec444a87a4864b2044448882e86470c9428c83229c7313bc3844e31866e38c271bc6790cea37aa71ac53109ba147c29e4e338272058a718c11702b538be5e38bc50cee2e3a29cc4e90a7138b60c28311042538ae0c08198967b38ac01c8033167938ae5fa802f16d1) (q (ReplayFast.packedGroup 6 0x8e4122824317062f1c5a6831b0b5e02545e182190e321f6442b887f178a1f04255455b8b5a064c5dc8009173205145b581810ab62f1c11f824504962e0c5bb8b4d063616d402b8095178608642cd86990fb221fc3e681ad03921db4301455b8ab6064c5dc8009173205145b581810b6e2ddc11c824317062d3418d809504321f6443f82e18fda0a8a0cdc30f175d0016002819a84b3060418d8e9080d324745d78009173205145b5819317720c3c0c0819b0f7a223c3e487d504260b845c18b77047a0b4c0348b4c847706d40038218832708ec0c98b8284771b240a28b6b047609345c781cb16ed064e364814516d606040c9887f0fb2205c5c781cb16ee096c12c87fe895705145b5818110c9064e0c987c1095521961618e6116a912ae0a28b6b030224740cd41938fda00245cc814516d606042ab819316aa03bc73882a6832705145b585951792165c5df86c9032615540c0804b0956102459f809110c91b260a28b6b03021b245bb824d04b609645c18bc7169a1fec3ec887f0f8218c243cc1810f821f340cc800103591b2643d8b83028a2dac31886c90f7a2d34447825f10f121ee0048b9904aa2f1c2db887d10f61f22004c0091741205e1248899028a2dac0c08247102d0b8611c82e1170521ee44787bd0c61215e35285990b8607a430148178c522d323ffcbc7169a1fee30986288c6305145b581810c611b2602b81810d9206c42a98559032e177431446c983021f243e5888f11221ef43eb81970aaa18a2318c91d0329018603084d88a87131c26485428c5721a43ff4629812a085218fc4fb0bfe1ca2170c14516d6060417042b98ab206d2004c14516d60c7c0a28b6b05722f242ca8009061a06040cd87c110fe1ff41978bae8bbb39a43de42e19c5a0b8410843a99086205a196ce970f790c7e01e82b716a90b8e0c0819a85c302545e3824b169903de2da85dc80d3015c0da4009863e05145b5818105722f242ca82b716aa00f40cd87c51086205c3e188690f421f0443f878d10c21ef444787d5175e01a40c78ae1167e00243188b770c52073c5e1862b05c20acc009802901da03dc08084a109462efc171859d074e0f5c2df858085c71594196840907510b860a28b6b05722f242ca82b716aa00f457082fd05c20b8c30483c107ae3a1a318c069048a090411c8bc7177238b45c14629856e2d540a28b6b03020ae45e48595007a066c3de888f0f9201a431486310b6e08fc5e34631828a2dac0c0823d1d2918a659f87d50f922ebc0a28b6b03022e0c04882151d3215641888e571cee2ee2196c60d028a2dac2ca80a701222e0c30e863080130adc5aa831f028a2dac0c082b91792165401e819b0f8621a43d08069031e07240ff81e705f62f0c5bb82b3002600a4076810109462efc25085b5028a2dac0c08595007a066c3e0887f0f1a1efc44888570f7a223c3e4832d014e10241d483a30b460f045e285dd0bb61b3c004431f80d20adc5aa82b91792159c2ba857b0d821b240e481ff1786079c5bb8bcb0c522f140a28b6b0302165401e819b0f8221fc430831f0b6a1e343de888f0f922cfc19680a7081209ec322432d828a2dac0c0832c8c5305145b581810b2a00f40cd87c110fe21842da87c310d221ec3df889110ae1b5c25084a3177e1fec59f8009828a2dac0c0803d03361f0443f85b50f1a1ef444788510f923a6c00480070ac218a40534e9b8b6a05145b5818103611fee2ed8633078210241d0431f828a2dac2ca86710d3a1aa418f46c980d20adc5aa82b917921b2438282ad17960db4185470f8ce61fea369c3b700551b26360814516d606042ca803d03361f0c434887b0da518ae0a28b6b0b2a19c434c86a5063f2f1c3158bc480d3063c0a28b6b03022b845c7831f0392072c0ec8b7717860b7c2e181c7003601a4033870f05660adc15c85670d922d545e484d9007a16540cd87210f8a181c42183c107ae205c743cbbf10b30dfc25183908e1f2e3c0a28b6b063e072c5bb81c905be063c0ec8bc30b86071c0318b4d003e060418682af056e0ae45aa8bc9007a16543878b83033608843de87c10b02223c43f85990faa1ff47438bc48e1f060404a82110fb221fc3e0819a863f0c7c42c8b8f063e0b7c0c78ae104a209345e38bb9175e3a6c3388e2f0cf62f0c5e5859903da1c3a72cc0951cb121665c18baf10b21ef444787d51d3e02545a6825d04b22f1c5dc8e2d8c2638b274dc85906ba1efc74d82729d3f05145b58181042a396430983111d3e2f1a18fc31f111e1ef442cc14516d6216415c8bc8923b05145b58039167d21660c08595032d0c7e5bb818f028a2dac0c087c9056e0ae45aa8baf17920c7c42c8b831d320c445dc8bcb0e8a21e65e385b70c26247242cc14516d6060401e81950f8221fc430859510b2188c30e8eae90b305145b58181171e2ebc01e81950f8221fc3c687bf11221f8c59f8eab169a02641118879046e095c5dc8bc706ba16dc13981b10cf6001c5e1859910b13abe5e28bc71c5e18ae307862a90f305145b5803d10f23aae047809e863f05145b58181171e2d5401e81950f8221fc3fe8b77061a3a6418f8b829d331f543e4821304221564196c00703610c7e186831f065a2ee2743c30d028a2dac0c08e9117060c7c5dc8baf065b0d741964e598302084242cc14516d600f41298bb9167e) (ReplayFast.packedGroup 6 0xf42785c11907c13c26297814c89631b942584f07822a14e62748531025a39dc29c4f0589d238d45e2c77d109d21be0888bc490670d5c419484d81ba0222425c11505b91b2638086c8903f149c238854a8f9f21bc40f46878c9a1a1a3dcc59f0c091db639a876c8f531ee41e740bb8a621f3c4258849109a221c44587a91de902d605a80bb00553bd627780730bae3bd229ec5310a7901a627780730bae04b4034870a8fdf14d43f74f03910e207a780ce7702493bfe276812c9deb3bd40964a15888a285277bc6631ded3bf62e4870a9df70d543a84ef98dde1c2a77bc3590e99129e24984a69d9714d47654ef589821c2a779c3ad07a521be443886e8f631ec444a88810e153bc613783609ddf1bdc3934eed87160f3a775c28d01d11dde00688430eed3ba62cc85809dcf04440944ee589021af2771c49301f612a2414c8210f5504be44a8828824b04bc25b8124895b126425645578932155a438c87310e13b8637b874a9dbf045416d81d50259171e29a85c68abf0cd4088835f0abe1f22724c25105d904360868e4883371c0c1a7819b1dbb1cd476dc7510cc61d9276cc75d05f20dd276bc32305df08e4176c2ed09ae0bba76ac13f05523b4e39a83269da30d3c0cd4ecf827e053a766c13f02a13b2e0ad855f06c13b263b18eb29ceb126473a4ec786920dc2762c52917921d74265854c9d87124c1c584a48fe722543f94ec18cd23aea75fc34919c13af62658bc8906f225441b84c29d771bf438085808faf1f5c1b04e73893239ca75cc6cd0e113ade23e84f70a9120361a8832690172034405482d90e620b275ac47b08493ace241854e9d6313ac757c5d10e153a9e0b78e9a82c704e40b14e9f8b86181274dc11f06a638ca74cc52708ee15223ddc80d0f753a5629384790a951fd644387f49d0f04a473bc8491ce3221c3d44e618df21bd42c04e598a522d32724c1050055171e2e3815a9c87200c4048895109a1ec4425815b0a0214f2717c661087138b608a833917892f261a58e3286870d0c3d84bc589d214c409b887902b52efe39987310b012e6624e8ea696ef126429584b096d704fc5aac52f02a52d3624c84b0895b0e542564b3f8a621f3a570c52f08ca0ffc210491d80da04b2419c11f1065226624c84ac90fb2134425487b82f2153243cc8110251219608887c8906705ac71945ef86b2022e331874e81130224007808a8bc717bc2f147698b7a16643b448178cd219b42c047ff8dba1b8c2c047f98cc61d223e6c4f90eaa1f3232dc2a90645196632c865b0b011fbe088815a8687225442241638686047c0b14161823a39220a0c141016a05823d3c4e309261e9a3f6c80d0ff11fae71a835f0faf212c42688088fab13ec2fc872a8ec313e40bd87608f9f13a429e47cd8a5215323e4c535066a04dc0ad47618a521d842a647c187aa1ee6419889310391eb624984dd0952390c71a47a7895204a43c5c83311261e9a3b6c3510e951cb639a86f70eae0cfc3a546c98b7a1d222f1c6f70bc6160439986590e9118c642687b88b93212c426888a8b8f0d7c2afc7b1112a200a0ccc0410331156e279852d095d155e2958395095d12ae277812c85c301d43e4888f0efd09de2e485c709b1066e39a87030e95064e0c585c90e59051610f858080d3222c004c84d0f5900160028193177201a45c7835d175d00160cd8069171e064c5dc8009173205145b58181174200145a682e116ee09741278bc71706184c10987d711221f8c1388277039207643388e2f178612ac5e542e185a6072c13887e510fe0b8443c400580d22e3c0c98bb900122e640a28b6b030200145bb82d30396015c1388e8d035900165d08bcb0aae21fc002455797422f2c0cd8069171e05145b587d90fca39641388277170607240ec867104a22f0c71784ab8b861c7415cc5990c0500160cd8069171e00245cc814516d606043e087ed0c6207645e185c3000a1c7431881c90b36180c35084ab178900165e485950d860012135c59b0c0508ee448878b1d55066e0c98bb90012066c5cc406983262ee40048b99033600245cc806917921b0c0a28b6b0b2a06041358b8304762ddc121855b169a025410c87d910fe1f043f68005800a0a9a11dc26b170600245cc806917921b0c0a28b6b03262ee40c082d305461fbc43487cf0fb60ae45a6824b178e184c2db823a8573025402b82b9043109ae0048b9900d22f24361814516d6064c5dc8181047a08e411f8b4d16ee2f1c16980570b6e0a8c21481b480d305145b5855f00d2160c2c8858b178a2f0c352826b044e1874321426b8abe01a40c98bb900122e640a28b6b17060c6c1358b4d04862ddc2ab82d30fb221fc170455783262ee40048b99063605145b5855f0302084a170c55703020b82135c1930d9205145b5855f00d2162c5e18591178a02ac135876d10ad1b262af80690aa6064c5dc8009173205145b58181047e09141258b8316ee2d3418d82d300ae02540da8e830431157e0c98bb900122e640a28b6b030215642ad8b7705a6157c5e3823f04962e0c5a6831b00ae02540da87cb11221f5c108455f80122e640c98bb9033605145b581810ab62ddc2ac80091732064c5dc82d30c262e0c11e8b4d00ae06d43e588910fd6157c151455b8472091444c8b8280d3064c5dc8009173205145b5818100d2156c1698b771742))) (q (q (ReplayFast.packedGroup 6 0x3ae21b3c367198d4026202802aa00f10fc21e84d50a2e05a22abc4f30aad401630d840682ab1d6c1a58376821314b40848154a00702f407140b5823202d21fbc599041102d605a811d8232059c0b2811d07ed400675d874e9fff02dc05e802a9ffb04f409d807b00ee00aa0a5c14b0a1a05527fdc13902953fe65df8ec18e963b043a64ff78bb63fd642087c69f5b132c26a83f29d933eb476440bf877602fc21d4ff38b1638ac7f8c32d03613fbe424853c9f1b3e341c74fed83560b727f5c48101d5046608c8e329fd305dc1bb4fe78bb601d47f2c78510b53f8e21b848a9fc314543a6499f822a267a798c11d1e613f7e06081649fbb149c7ee455189ee11fc2a846878c4e1a1a7eec4790a9d3f6e1a4837690f3045c43c8ec89fb31ccc3a84fd79cc61e32078c0f102453f5608888790fdd0f9e0258ea887b30f9c1ec84d89fa717042df84d8959713a45654fd1822a04a27e7c38b094d3f3638485c98b9214ea7e5c4ef108639c438584c10251267e088899e9f9302541084fc788d6153a43dc52910f53f1619e8e3e9f8713dc2a64e819d021f8a233c3b308ce0fd2769c337022e21a41af455b827e3b4a1cdc39b0212156a7e0c77b0c590d0e1a18fae9f7f39c44248e349e3f02ac78f4fbd88f6039a413c4df104d026604c802a8ac315844074fbb8c3a246a7dcc6ab0a913ede381808a9f6b0e1c28d4fb38eb60cfc7d8c6631c753ebe28f853a9f5b0d0c71a4fab869219bc3a74fa98e561d2c3a786e31f4f16f45df4fa589ae05a27d1c1c100550cee17c833a9f4338d47cfc3391f3b04dc422896d1d913e6e0db82069f33185c2c04f97940e3b5e0bb894486770cec1548ed706e53e563378268906b004441a4f939cd60e3a7c8c5d30e193e3e4248e71108a1fcc08a8129025a03ec03682cb04160a840d582da9f1b20643e3466b8bf60da2333c66b0cce16027c5c5a307493bbe3aa8eee9f13100c213488d8f7622327c3c7350ea13e161d9843899a30e2c6684f8387f214127c0c6f50d953dfe28b84248b4f169c1d34f7d875a395279bc51f09ba11441c58f369ef714bc57083ff1ef30e9c2d184249eef05a4064c0c5019200aa7bac7530dee1caa7b9c1b900d53dc61a1853a9edf1bdc3a445f58bea16027b6c66f08813dae2d58ea89ed333a465b81cf19613d9e2238e549ecb0ce409b8ec89ec7185c3224e8b86623a2a7b0c83f0c9d3d7e26984409ebb19b42e547c18716148c3e084a69eb714a40a84f5988fa14a427b854a9eaf18ac0064f499e920f427aac515084d3d4e38183570ea13ae675c8b4c9ea301640414f4f8dca0c243934ee38d9a3b8a3c5c78b02493d3620085809e330d4c78c46ff8dfe0ab4365487f89e221fa7a5c04301053cb6337843c8237046c7964f49897e04b27a3c3b308753d1620184209e8704540964f41875a10ca79fc04707451d7e27c875f0aa121ae090886a9e7b13e43af85489e7704c407d81529e73110c07548358a5e39ba413c38b094e105441388349e6f129c2f088470a751ea6291838b0f52129a79ac13902a13cce09c814c9e6304640154f2f89d214fa796c2ab01f13cae2d383a49e5313e4294854a9e4f162c7154887910e12d218cc3190a093c961e288369e4716741d24f218f16049a78fc64d036e09a278cc1b705e93a2e0de8e8a9d23210c7488f1907121b3425a4f1d8fce09c23cfc7670f3d3c6e2e4853e9e3317443864f1792da211429f4e919e06210c2e883cf097a1c2a742c4ef0a7d39561fc84309c870aa41764b6d80960e9244ac59d0741224e3e288918f2202a2447c6fb0e51221e73e82ce8ed700c407e80750ed61e02442c05f09b121fe292854890e70a3435c486b823600aa434c5311c85178e3a985e28f5b147c3d641998b2e0662314c1830c51219e0e88b6c90bb075472a4853830a3a12428c1851d2106b60c181ac8a7f14c429f42a5830e0a92151c18705450a9e0c382a68363060c0d841b5830606d210ac185042908460c28210842706141094219830a08621c7c37f071d0e461bf8390871b0dfc1c641978302065a219c533086512a624984a8894b124c25241598a6a05620aec53502b910d62998434886314cc2184195830206523b7c87f0edd1e0e43f87828ed722443b547bf91221efa413c873104d1dce44387729087221c442483b912620ea412c8931049141644a85049003200443548419002217240cc801103120c642188308f37210c3cd478590861e123d0c8690f41158644785608ecf223c3b3483f911e219a3cac88f0f2915864288560907b214c2b04505907e141241dc8410a09130e41d84c2907320f426147739072130a006c77300191dbe3b7800c8367060c0d94ec9822e056e29a815a8a7714c429d44ad89e614ac2564e398dde38e2718c5351c6105f60be8ec8979305b45e4455b8932156a1c9c03f07251fee0c287fa87430e0c1d043a787060e9a365c49d0d9503e624f80f8835306240d441c78316071a25ac499096912be24c84ae896712642594407870e101a1d1c38307450e961c183a4877f0e141df4223831a088a159c18f0565207e27b881e82c705b40b14b998dfa2e6272fc18d1cbd20be27b882e9d6714a40bc8eb29e2b14a40bc84830eb2153a789c04708413c4627c85290eaa21ea787c331011512c627a852d0932042c2584f0d8716) (ReplayFast.packedGroup 6 0x43d454d43e78b460f9a882c05d01093f6633787510a2a10f422083b3091d2d368168fd90c81187e28d861f1699440e13e8372969b19bc2034887910e2d32880c0fb1dcd43fe0bb814aa1fb042c3cf488789e6221a87ac9cb15aa43bc422884912da1fcc4218e7121fa295c17c90f513093e560db82831f2943f608884e70dde3d3c7b28a6f067e156c1508edf05b627ec0d58283060a43c287dce7d096943e60c482c6a1ef11444b450f5868242ca879c51902a543c6277812d0e1601b42e6820aa16705dc85950ef8a422cfa876ce77167d14e6290853890e309bc49e480790e2201a1d1d0df074543060ce81150dde210c3fa90c11c720b6407d86cd05420b32875c137066a3b2a874cdf50a8e378a408c3350222424c40884aa9c870d3472150b98a5213c485c45f18826363a2f3c5e70be22efa873c66306aa09a2872c3510e6a38fa871ce4521ba053c43580f0a1c309ec0db886b043a098271fc13f1c7d437e083814aa1bb04f40a850db85f643660ce8204a1af09141208750984337246e8841318413dce05e83b71ee52de62858b78a1ab0e2c2eb8e0ca1a714640a84edd86a23b743b64db79ada36dc18a8de895db2bb426c497588aa11244ba50d18926148c41d47c188a617443e050cf859e0b1c36382b2a19b09bc4e74947866a0cdc4a350cb81f6052a864c52d027e042c0a74f4788d23d1a862c5292189431e061866f087d1c365a68ec50d9a0e243868889079d4316278810b1699430e2918fcea183045437784ef108639c43fa8f4f02560b742e6806d03560674104503583a640d27c8c6ef1df92a9e2778f908f83137c3e047a989be1ea2322c61d0c892a7e54f8aa6a13f010c04048c18b162302565c4ef15953d3e2778ef89d6b14bc75a4f4389de3d0a7a2c4f51e9d118629384609ddf14bc7a24ed5869e3b520ccc4f91ddd06060c081989c9714a47254ec589e2427a0bac1751d8905860b58160855f0abc5cc5009887e10f41dd9008a17f1d6c1b950bd8e021bf45df86590e99392e0bc8e4aa1770e0c29690b9821612ba55ac3f9156942de667835d19753f7e0b581391fbd05c609c81708f9f01cc3e750b588821212859c28906e142c62978150a15f0a4c11b50ad87060e1c297847b084142ae2788525113142a61c183850ae215a427b847f07da0fbc03f86029c2f11e42104e159c2a366433b8e169a8311d42104d0583e606a25bcc519029d219e5b98d4110ce34140eb8b789c5f11bc1c383851c5d429e24080809a832dcc5c88d15039a3502852c4f5095d0d0e1a1815a8c8b089c32247cf889a3bcc3e7868a817302e4202843aa1471d4c7b750a1a05a190430c8748a13f149425745f58bd617d27d4c4f90eaa1bdc7d48eeea13b040c015509b831e0634195485d8306217284cc0ef00621b0c3bc509780ba020284ac86906c141fe01c907ea12704dc3f7508d8b3e4232848c7cb211f232c051508d83f601140d4507583de41d2845c07520f71e143e25065843e087483d9065038d42262e281c6a10f3f5c7555085805e027a841c6a10571420601c808f20ff41a4171507d80763aaa83dc571038a00aa83cc5c3038d41de02e805904c93e8e10e8fa2935f26bc1c589a88bbb1fec2ee82e2a0eb170c839c05d038d41c63088214a0df183c316506d80860212835ce630981230e1e0848486330cb482741b9831e06dc0dc88c30af600aa18bc317063141a67eb809ea0cf1e447555065803e1602831c791013d418602a9048a0bf1efc3f18274a0bb025410a505b879a176a82cc35d04e1415e3098214a0ab19ec2d785daa0a719f413a5051800e01d2827c0572091413602b81b09d1b001c746504b8ee206c2824c5b70361411e31b85809f370bec7cd503380ae16d40d84faf80ae40ca26ec4dd1f5d3dc62908f70a08b21043e944c18072065216bc5dd04290b5616b84c105a9410e0ec81db170d410601d903f871e39ac050503d806638aa732c591207639943164ff78b5e3fda740c0911d013fde2c58ff7207700e4715503987be39f2740c61304ea3a0410a503580ae40d281bc2751d3a028a81ac5b5206709d4746ce8d036140c62a985590c5940be048821482e30d1c0b84ab5875a112c219417182e23f7a553caa71542112c55a4a9f88aa113c22b8a9e954f111c2288aa6a05b185c320502b81a6123a814c05b2045197632e83b90871118e29583ff08c618e41ce841ea04f0f942ce8047074d03ce2cc85a10e45025e079809700554096272853e8e1f16143874cf9808e16741f283a499eb18742d282290c89331667c8cc50d0233d27f4c29f1fd133ee1e0860096e72dcc0ec81d303ba2d825b9ccfb03b6073c5b94cfb99f62d8a811c043010d408616788c381ea0aca460c1cf032d22f62e6801f002e0e0c46088c301020fcc2e888bca03f007400f8ebaa03b051c28d501b839e074c6875019807a010401c8be49acb0c546b2434389ba0d0a230c4610a9117262e4870a99f7075467d4efd89ce174c77e853ca02f3f5c71550158a4a13c42a64f3582da3cd2809c74d0e9e1c045df50118a4214ea78dc52108aa14ea3cfc13f02a50e0601887ef02ba140c09a813300a61dcc08083810f3d3abe27384571e363aba807c183030e0b6a806c7a10201402e27781289d73142c286832890f31bbc2778f65026e1ed443c884301f6)) (q (ReplayFast.packedGroup 6 0x1c3c4a2489589e23962441c19d06151b4e1c286d28f53148c2e88fcf0f52178425e88831d61201e17d81b71c851c3e29481791d991c3640383628cc3232c3c0446d89de1984387895d0812392c0bc8f1514c629bc2e884530e1a29ac1c5889508da29a41d6912b0f511c367258a6302f214a4278810b0c961c3423683ad14d11c3e08883350f9243ac40887b30f6a1edc03688250bc23c0c738882d201644ac387826d128a261443887ed2182253243cc87113f51c3e277912b01f614a42048eb708d621e44bd85231d8a1b3c251896b115a22a44bc83f9075a111472a84150e1e0f3a762c52309de12941c5896a90f314a475b90c5217213c443c8e731d8a1b7c1c1894d002a1c0c0a98519224544ae07d912982f2052a893cce919a60bec3044efb8e063bea88cc70306aa022a7e3c7590115198633089631526102472581791e2a29fc54d838b08a6174444a846d151a0eb486587a8912b338c44a8ce88cc344644b1454384f61fb2235c7590cc211ac7e385430a9144960db828721cd448e32c87590e9144660bc8dc0a21f11b405f4eb78eb23ada7b5c04b1f153b6e38183550e9d38e637787088c03166430041bd85f6067414781bc89570fe48684429908639c43fa8f4f1c72402c25582d905ba1b0c0778428945703ec8608a2a93ff217402a82e0922f1e1403a49159fae06523f6c1b721b5140e07d900a878b3b6c08884ef02fa14d4382910f13fe246448b8913122a29543778f6b027e1cd41a88edd0ab60ca426486fd0e020a84110858105b21fdc3f987ed001218c44018881201612ac718815d06c23d3c07d8503026a014c7398839159a07741e24429854e10a442e4f6ba21e295476d89ff022205f43828f3f144229b487587c904da1ed47b58a2b8616357a4ffc335066e28ac87289fea21f3b54887817d0e0a3cfc86ac35521a9443e76d83351daa29b286ac7031b8a3f6e28590f2878b0f143b54f6b82221f2452a90c10f693cfe08880fb20161e944b6909314d93cae28b81529db705f454c4e738dce39ca6e2cedb0e953706085814a924f06dc14282608c8f11a471e44b987f204bc28284b91ca911be330846e8a9f158c88745458ad215c4300429f844e191a0becf2b124e153c0be852902f60a7c3ae8fc30ce21c141418609127a174c67b429f8a9e05f4338852902f61c143ae8fc30a8a0224304829e998f01347b5454f851237020becdc1223205f44c2852902f61d8c7ac854f01121ac414fc93d198e25aa0bec4090e0a0a7c725817d15a227ec3048ab10bae01cc1c58dc51e7e2e8a6e0c75d02f63f6a663c5d700e62f3a0bec705060a14a40be8e4b0c1205ec2048ad113f62ac41d1875d21a9249e4c08927198e2882493c927060a29b417c8dc0924f249c4c05021a0420b22763c1771d8d447e2968152910f14b408588869e5743c488f4ec589e239647958ec4a23f042c88f41bd80ee06f41025121831206341164dc19b82295288fd0ff1301223671c888d1ec944760ce822c9e470f74791511b83820bda19fc5d30e160cfc4455119860a05ec3ae828306f5444e1829112a22f03d41785115827e1cd4194511385060dc2888c61d0c81443e2b68640a213016404043758eba0dd287dc22b0c8d43c60bd875d20293ec629682c11f6142fe4b690929fdb1ccc1114fe98ace15d43204fb3868a09f613e8370924f0d24859429b8536249c7f48fb29fd7111c8084fe981f63f1608b90ef1cee402a7d9d0f51f66249c14d80fb022e402c3d2896d1eca29b2493c29b1f8a249a19ec75b06793f1627380fb21de21247388ee6924f43d47d98926998f05dc09f8ecd0a163f12493ca5505f2249a4aac6a701d10cfe0048ee685370cfc6638955067e43d47d9829a88df11bc21e4fb19cea43ea19ec33d1fd10a6e536829b1b830ce427781170dde3d943da88431ce21fd47a7812d05ba07544fc4d5f8dde210c3fa8e3905b21b3415082ca85370ce408b86ef05360c147b287b5108639c43fa8fed21e1331e87f8928940714b428d49d58436098a4aac33f21ea3edc87f8948924f0d143ad8703217e37043a78dbd052a08fc6af83111405248e065802a867f442487a8feb067e1d6c4aa84e7124640442288926924721244218e390d9a3d3c2e686ef09ce3ec449385d71245255614f81771fb50e0629684b4867f139c37790ef1092210c71c86cd1e9e17347d881171ce204b4422896d1eca14c43ad8381053e05dc57b8cc706ee1dcc0ee833f078a27521c0d0ef1092210c71c86cd09ce1bbc7a785cd1f62045c738812d108a25b47b287f30a620e04249895d0ee60cfc2ad83c505423b7c4f243818eb643bc42488431c721b3408b84e71ce204b477386ef108a1fcc807896d0a620e044aa83311ce613240454feba21243d47f590ff125d3fae87788491ce23d0c036910f053e05dc7f5510f908a25b47b28fb312b93ec614d8f8e92ab139c4248e711dce3d0c3778117108a1fcc807896d1eca14c41c083311f6225527c7c3051f1d3ec63ad8fb0a17f0d1485f5109a21243d2886c1a5046d442e31a8580a17b0d243ad90bd2215046e09d811aa2171d6c1a4808aa2133edc884400da01a00327d1c2691f46099a7dbc3450eb63eda884c94d053e05dc883c75b1fb50dd61a48374a1eb43d48838a9a9e67042c296816d1e65441e0b88984a1eb) (ReplayFast.packedGroup 6 0x48417640ad815e02b436786d1092639c40888535085e0fec3b986ed107a3b9c07e80ff0eed12b6256810b12d62ddc77a84cb226624f2254ce350a7e3bac4bd8443089e25ac4bc83ff095117de45788ab068a04dc0888845109225b44218159154e02ac2fb893c9e9705dc4ae411b8206046a2fbc283036e0bfc1768269055a048440b85a90b363e6a090c2ff226604840db8283055a205c0d182cf1f3608142fb8f4aa1c714bc31f82370b56109a41cc83902a5438623986ba895314bc1ca8420894b14bc25284a9071203ec866cf2b08410cfe273833ea13727442e98a569a9f115c84d4bc3978634bc0e68d4e94eb113c53a50c78ba63be2860ca371eca297a47dd0ad11f5426e2258a8a9fbb168c7544fc7827e426a789ce4b1e253f160a58f7b81f638b27bcc0331e7f16447154f1388f242c428b88789e1343bc0be4eeb88ae14fa767cfd51dce14048764eb184ae1ae2744ce971d113a561d69025108a04bc7b349e782fa279a72cc117066e0572729c0e301d602ac221843299bf337c4224dc583a24182670c1212235337e4b687c899770ecc8634b5d831e063419144b59c6212d43da4af3a1963f52444c8891d6120a6285874a8dcf167430143d1875a11141e8464384ce11b603181c68853168c2d08898873b04ac4148ef286c706f423686e7037a0e7454c846d103e29fc7ee8759153617442778705026e2a6c40f8a7f1d2a13c423c85270852190c07d81071faa3dec19c8a8d06c628ea373ce3914c1182e071806d1de511b60de839d153211b4542446f84fe038a1cec7050a6e0e743b281bd153611bc3058a3b0dde3354757830b14fe01fc23a828501d5182e3828537073a1d942378ce10e060cc43a5851921610e762378e3908de11ec0de88fd11fe13bc088870514c22d743da896d1ce2211471a8a9302522bcc1ce80fb19aa1c0c373830a873b14bc0948af301f633545bc860b073a1d225aec137022205640558eea95e711ec2978129025a03ec0368f0901d6145c354842488df06f4542846f1476432c7e2446f837a2a142378ed514c111be87788491ce2210c422896d108e148429b8111037a1c1429a8f65212604dc51d833102b21c0c0558dc50e5e1454237876515ee1d3c282866f1cb111be290828d08de439c54689dd088e0fe477a883b14fe120457947ed84fe44cc3f6807b21c120e629785171e2639123f4c5171d691eee28b8150873f01b47ff80e280cb14bc28b8e45073e1082030c06500c11ea65188f6514b5196622987a88c873a5426484790c96392c2948f0916f23c5428b8421084a168c32183a70c2e011c3a880eb048e0392214c14b21be05440858517084a108431f83a6837b1fa40de8335085214dc43287b512da39c4401836104da1eec0be8839103e2d744b584eb0cb12d7640f85291d2a11e485884f101d6145c03d88799ef2108241cca47218228623ddc1bd0fd20cd4432896d10060d8409b842906b61c1418587bb0eb233523f4c1bd0fd2201608890ea8fd31c0c0de8335026e10a41aa8ccf1f8e0bec3ddc7e90f7621e23f4c26f130a1eee277912b1fa91c3623c864a8ab743345114363889a449a0dec429037a0d8c3868351199e3b3c15b855a8e1b0cdc36fd0e514010d8e5178529096a1ed4718813102a106f62148ed5037a0d6c2368a65103e298c381870506aa3f1c6678a6f05f6174466f41bd9daa0cc4381835b02ae11b47e38a6514de207c53181bd0dbe20141b1870d05f642dc142895c8e1b29bc53185d10e0a275c304807319822d74044827f14091b7e4218e711dea275c17d895d050a32ea0dec52911de23cc137895d13ae281423c9129037a437c87190dd1ca510a6214870d061a1b7a386ca6d02fa38e455e46df94da0cd479f44298e1a139c29a8429066a21943da896d0f76210c3fa8803108a0d8471a853f0a7a13fc36f86ef022e18c4440870b05ba20e436185870d0a074c2dd83c30daf1b5c3f485da8dbf370452844298dbe10a439a8351027e139c194832704360a843188a008853139c51786ef022e10a43da884922621fba36fc4e7066e28bc8648a510dbe38d2386c70d227644f40a550e7836e439a89ec0fb09ce44f409b83351fa944f65358fbf9f7e3b9a89dc10b06b61c14296814f0a323f3a7fec47b08453f3e38183551b891b9e23d8ffc8dbf21247388659a1963b9a25ac1111f9d0e7629586df0cb21b9c1ce84b48dbf1b7c3654f3f9e7e052a89cc0fb1f953ff614e8f091ffa03aa89bc59705c53b3e2948ece9efb11147be5135902e3bea899c1b70e060d5417a46d3872a13cc369807907dd27a63b8904893bf277c55085d713d1277e2e985d113bd33861aa8ce099bf182466f47f7840633a2318c6ef022e0b643fb887d0c6244ca71cc13f2161220671c8881111625b443e91339c6244c6280853c9f9b139c7e6512f8cc63bea896c1ff0c11446e381911a9ca706dc14282f701d6010c72951238cde3bea862c6ef066e045c16e870b06c240d40ae50b98a6e05f2386c70306b61c1476e46898e1a1a2275cc21b1d713f3e377833708513bb619883609d8b139c7694e5987f22a3272ac5d321e90d3e381834f1f0d0f162d183a082fb05f423683c49c871dc43c64a69836e08224fdc4531dd91c3e07d82ce8c4b1c0c1aa8fc6880f1894203446b8a5211aa236c46d21ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1429b90d50222291c5178cdf1e110a1611083ab1daa1b7a110c5fd015a04440328a850a42139c1fd88491ce2210c422896d108e1c1429b85350442298409b8f652126056451d833101563f3c3978515050a277405d812d1dce29fc0188f47151a0fe428284bb21a2125424b87090e16161c3bc42859f9e142c14290e70785088603280ad0bfa139c1fd88491ce2210c42287f3027e3b5408888ff11fa139c382853714761cd476e83510dde3d3c7a1832706521bf438085cd00da0a8411085811dbe0b6c4ee81ab050a068c10444039daa25721fdc53d0a422a121b9c04d074d0bfe201809c836f126c7da4065815a0dcc03284e7036e04dc19a82fe836f3b540db80fb021618e453542ff836e03ec7ea4223a17e211205fc42708460ffc24640b9831e43e2032c373023602b4273853702ae05fc032822305fe38d429f8eeb11ea23dc53b8443089e2a1c57083ff076602fc05c839900550f0e381876521e61d2a17fc8491ce202b41b984e7220206de38281b684471c1408581b78a6e0fec7e7415b87fe10f2032c1570a6e02b40bf837300ca056c71a8a9282b702b41b981570a6e05fc03288fb0a5e1c14422884912da210c73882ff0782056c1868137078623e408890931dea056419889db01560bec0db8927050a1fb413486230446397c336801110f2037472843c388f60f0a17fc0ad02ae14dc0bf84e705fe0c3425a847515360f0e2738137109239c4422896d07850bfe056815b82b603ec17f415b8a5e1e7c530406591f6139c0ad853f088613fc2258a9b093223f45468ae107fe197423180bf1d6a01945df87ae89ff042c2ab8a7e82b7042c2ab852f21fa23ec2738845109225b44218e71096a056c09b84ff11f2044477a909302b2276c19880ab05f60a140db913305da09a426582ad1ce6205a27fc13702223bd40ac80ab13ba0a34873415b89ce14bc87e810b0aae12d44248e71108623ec52f847b1dea274c17d81110a5e43f4473884512da042c381815302620194745815a896b2124738884512da29ec52d847b026e0f0e088815901560a3448e80e686e712d41b983ab8756139c08b833710d20d8476286ef04de0f0c29e853f0a021a143d88e3087871bbc08b8845109225b43f988431eca057416e870b065e015c2da904b0ff90eae2738881066e18c4361811710d20d843778535075614f471a853f0a0213fc71887b510861fd43b9870b05ba0f0c2c385b303a61b5a1d5c845109225b43f9884321890dce25a8373015a14dc0ab817f075603ec08585cf0dde139c7738eaf1ce2212471a853f14ee110c2278cbb150d173e2738fbf151d0eae297879f0d9e173c29786ef09ce3abc1d58e350a7e23dc47a8a770886113c543815315c20ffc1d980b902760e6405f802a87571bbc757852f0f3e045c2738535108a21244b688431ce23d943d490c71e9e3d0c4e988e911ce297423a85cd00da124c1f8883707320eac73783f509963dca2e7c55709421bbc08b84a914b61ea444683391c5a1ed44218e710fea3d3c7a182d90b9e4262367c6ef022e139c8608a5f0f6a25b44468339108639c43fa88451c5a1c2c2c38f4305b238d484c44b58bfa0dcc36785fd06e614bc3cf8b5502621bb43838a57096a1baa383cb550262139c2ab8a57096a3bac52144b5908a25b425a46ed94022d5428c8517026217f41b980ad0e0a14dc46b88d50dda28d471a884512da1fbc198827f21c61d9476046ed946e14bc2ab84a914611b3e07d810b0d9e1b44375c4e71c6a14fc7758443089e28fc65d8a488da32124738811120151b3e52686399c6a0bfe4248e7105fd17f60ab8537015a05fa2fbc49f093a0aca256c28d01cd0dce056853702ae05fc1b9852f095a1bbc5178a3b066a21bc07d8a0102a612f631e87e8895b0dcc29784ad097a044427387050bee14f471a850114d6294425a833521d638b43da8a1f04da28aa2fbc845109225b473884b51e763b9a25eca3b15263e8453044ad86e614bc0858557095a054c08884e70262145c75a863d096a1ed44b688431ce22114385812d097314fc1e68a10896b38c44328a2e895b139c51d8a6114fe3d943da896d108639c44228f4f1e860f3429f4373861a14bc87e879f01f6139c7738e71109214f471a8501152612d4528429b88e61ae2145c5fd07d902b6056853706b6055c338829b02ee1d6c1a4828b06e60c144b986630e9a022c38086eb022222ac457893d177e01a431c90e112d512a627385d11dd6115c42491391d21031e0638922885f14bc28b842687f714645aa431389a601aa17fc4e71dcd02b6056835b050743947cb41219c6a2b42057c86b05e902b60bb8985015e02b44ae84e7129a25cc7b284551ee102b60bb8985015e044427385370a6a1c0c1a2895d12e604dc290845520222114423884912da04bc42187ef02b202ac7ec848b12f202b4553893d05fe0a0c0db82ed04d219347b384b9097a0c4c38385cd040e0af46f340ad8d9a25cc29082f9110e02b44bd40af82ee3d2c05784e709523e7c4a640af9e9604dc088817709ce12a44228847109217dc4b6812f108639c4366815901560be4256897b015e147c0568978815f0d147208f9512d63bd449e40ad89261b3445788a9115a22ac1a2870309ce14d422780ad10761cbc3a8864d086212f40578efd127902be17c8345036e) (ReplayFast.packedGroup 6 0x287c71a8ec9108a04dc099813512da28140ae872d140e12547e8812d065e03fc39c42998506289419e899106720cdc502872d140d0a0e0348a2109d20cf44c88299140a04dc7b28339111a38b43da896d07863b2436680fb108621147a18a1f1cea12e47a7406985060cf44c88115065a25141a08a2506c61bbc03489cf060a0dd2141c94502f20cf44c88a21050601945124283867a26443358a050e5a281c19b8351050519ae19e8991026e0ce47648cfe86e704543778f4f1e4a3d0a19ec94502d6234c46790df1e690cee1ac8fde85332644510894500ca28841b184ef21923b5471c833d143e280450c8a230a3e38d43778f9108aa3f342e489cf0d9a173414c8f8e85df0cec1ad8f9705dd088e1968a210dee1d4c78782231c6a33fa111c84f1016212473887530dee0cb451084e906c209b43e68a01022a04b41b98223139d0dce08a8753065a288446988cf0cc6337c772422380da17ec184866b1e8a08343ea86e306e6088c50847cd8ea644623b6c9910ebf3a6c0b589448e73014c7ab432d8f9a05e44a2431f865a4182141ca070dee1db451084e90bfa198c511866f143a113c29f884f101619a433683610ab6251439c828302d62642141ca07144213a45118a1d089e14fc427880b06c2156c46988cf06121ffc1418dbf063e121239cc309199d0dc62948738868328447258944865b0cb481e42ef86820be4154832305de0dc21e8c3d100da394a0b9c1730ebd225608f86fb1e3121fe43f8895215616740258f2307ba11dc302493f9282114449f4fa5970e2dd40e58b648fd300d43f44fa18dee13ec3bc872a9f3f35140ec8d389f371bdc5708fa70e953bfe0398efe9dcb13a4096894500e60a347728a1099ff12c450f4a1583b233fa506c1371fa92826504844b14292826506844714111e761ee8d668ca319d42db842d01661944400879c9f0720fc3284859807e21620d9c0550b6a07540d94f7380a206c22ecc5b500ae17620f4c1e91d3d34160228d049ee3011c7c54f67805e103c3f44f5f881e2592703cbc70796381a729c3ad07f2394a36bcfe10dad3d2e37283269e8f01941b14f3b8182249a79ac35901693c5e1418e3886ef0a241bb4f138a5e3cd2784c4fb07e9395e29787bb084d20a637b88290f610bb60c7818b05d91fa62c487e8946f16dc3098a368c533a5c7348e570ab218a2780c4c709aa13347e9820107b618126b3c1ff0c092f0e6b38d0303aa2f0a6b3c19103b62f0a2ecc1b1208a1762648cc91190e0f2c5a74b839ace0f2c5c14b3d806a2cf277ec06502f93b7e2cc86409da7337c35a4ec586b203343a885150a32110426a81689d6b3c0429e4eaf80723a4630880911d17029c743ce7f04290f3e20a8673079d39de39882b29b1701748364d899b0e362c3398d889ce70f2c8204d3ba03634ea71bc413208137b60c5818d04c9187e39e861e8b7f16fc7e983d7074e13d43044de59bca38dc6f086731bc537966f28ded0cfe37c272fc69719bd394602181fd1c670344884436d8b2240ea177c36d05dd379e17c827c81170d2c3ad808b09ae2f226a7c84521dd1db63aa876c9a8714a40b7854c99bf178c39890a2999b01940de47fd823e1ff265dc4e508ae1a2c43a887d1dd532767d2875097c31b8c2cc836890f3111c808887910892dde85b8ccc918f231c3144ae18dee1d3a40ac59310292b462ce83a6954f184482e4a8f881a0f241c748158946216440a86d885d7128c42c88150da9019e26582eb00cd2a362b68604950f170c0334a7b8c7a108a033c193038e019c26c4a778d4a0ae253ac3e507350c6618c8e2a94bf08a48464a5d8cee41ba52dc67520dd29362c982e3094640343e148f7806a23dc03a4a49812a1fec059879b0fb90046008821d035128fe3e987df146f06c40038214945714640b446d386b219bc066900687371674303409781d603a40a8814b00fa01e404b410d88ea0e6c2ab83951dde0414369810c93b711e438690b10296145c02584208e1b1c34789492782d60f82491c13902d11e2e3c5870691fb07340eb8d4291f72ed41e58dde91f319ec3408e2891ef41ec0c045c989ce172247ac8f51b4e19e46d048f58cfa19ec70c48e980a6239e0178074896f07f404043d3896e12fc1e941b7827206da46bc4f90a521522448c62d1122218a46ac1d9207522f604780a2915301740f18086910f40644438be1007e2fd2443c03700763272440cd0b1a3a074c67e41658272059243cc5330a423e0a41ec35b06c520ee38187508ffb05bc71947ed805e161420987e987960e3a3afc4830ebd1ec627c87550a991ea65df91348ef317cc2f48bbe8e133c5c849470789be430a376c18b20c91bae1c288bc837303d40dc46df82d63fea36bcf5f0e9d1b4635e841b0d6d1b3e2588ad08cbb19bc2fe46398c7a109a239c63d08e61092318ce870a7d17f61a88f868b9f198c85145358bea083227fc1bb041512d62f4872a892f39dc0934283850614bc3cf90fd01f6125c2748fbf1daa294224bc4e9066e3b3a24ac4e91da50f0e3d28e7112da21241e1446388c6353c53d446388ae29d21fdc51f15a50f0e59f85010fdd0c9e27a8b7685b717e41f84285820e054a111cdc90796373a110c2230a7902b6085911e80cb02b407d806509ce042c368853d1c6a148455d40ad850a08841d58065015a)) (q (ReplayFast.packedGroup 6 0xf461e881d103a62e8a1e8cb8703aa35e21e7c3d1079e22021e8cf9f19f90f3e0e581cf1af10ec65d581cd1a3d0df6662837d0cee19ec679437d998619cc660437b9c56154c826434b8f2a1e22109c613062a084a159c66f1d890a2e1ac866f019a1b5c762873b1939053644c82c5095d005e00b88f301174394086408389ca3df4097855a80d3175477940298a56429200fc4a31949005e0348921029a01a41a580290ec605ec2b4828b1d6615c400f808306f6052c18282bf0c0e0be40e3801681071d8c75982951135005e00b801f0106219c44b40298052022c1a5817d07a100a6045806506960df418680290af60acc0a6875b19960ec41878cda87633afc0a6437d86963edc0a6434b923e022c485834b06fa113c742884512da3d94472437d86fa242c1a5844f01163a14422896d029a424c19882f921650df6485834b089e022c032814d1d0a21144b683fd089e3a14422896d21260cc46f3889a86970d2c48c43778a16434a1a5c14d00d21d740bd85290706005c00f8ce71f86151466a8cf7060a021c5af83cb1201022e45d834b011605321a5c14d069605d445d4375821643fa1a5c8bb029a05b41a5911300d215a42b88603029a0df41a58bc906ee0c34014857b02c60acc1ad8383002e007c1d880811f5a12341ba8967079e37fc6da830f1bc10f3e4ef8e550dd50ec60b8814c86fb15dc2b48f130c810dde0a6816d1d790536034814d079e0ddc45790a912310dde1e78377029a23fc485847d07620df21fecf6511390df625484e706fa14fa1d8c47d06ee139c47f83cf029a242c328837d1d0a3fac227890486fb0f041be84f3121d0df61be88e50a3e124c427880b109239c442188450fe6139c29986ef06663d3c08a8f431fa220dc3f58361201e0b640ee83b1062e0ff43b5447d88fa22ba254c44f114511f62548376879f0ddc1e7847d115e12a64198f47117511f61e78377029a0a2c23e90ad120620cc0be88b488fb053414588a0879f05341e789190517392c14543cf86ee053448588e5115e120485684e7079e3fac48443cf8dde0e0c42488431ce21c2c2e683f100da3d0a1bcce3512f50a2e1c18017070a007c27b828b08fa18e21bbc06912410dce199837882cb113c26e88491e06211c412851f09ca0eb41fc838b079e3a520a6c0691242059448c857b0ad205944858069029a1d941b9891f0dd215141c1844f1202243c2e884dd1c1a389c42484a31f950dce48f8069124214b448c84a91201059603488af02f205942eb8920836f14a41c183870aee15a470b864082cb14a40db80c102de0f840b284cb0e7e350a0a6c14d1e2a22ba0a6c901029a0ddc4858069115e24842728feb108a04bc55a80ab109239c4421853309d6249c265811f2176139447283730926243a275c4eb0baf0d8c45d44eb9dfa22ea222c11f12450dde222889f088a0ddc44d4445a15a24221c0c10b070105360a683d0886711ec53d43d187a2240a0a6c069121622842b8856909d6181c45f8911029a20ac4218e711de9053648885d7088a0fe41d68433015605f445a816b124e33dc67486b3029913ae14e891102fa22d40b58f3b029b244427585330996043c08f88dd0dde053485d890c8c7302041f7460b8272182a279c4f321750dde2978383070e18e2145c383070a13dc23e828a80d301a4183806906ee226c329c7570a050dde034875702ee0d241bb406980d223fa328c383070e14bc6a0460b82d642c22adc8451fd5140e1a4910289873b244bd44b984921d2a20fc0a31cfe41c21e8d0ad11410de609b8ec880d301a445d81110f9225b442284b1121e38d448c84f90eaa21ec457406980d2239441988ae86eb0e0c1c3852f083d0d1637b87530bdd01a6199811506ea242c1a284e3092614cc09c89191e0a147c71a87eb00da2114424884f0fe639c440580691fa20d8407d826d16aa24241fc831705aa06ac0e888c9061243621bac4f90eaa350a1a2c90f09ea42ea1a0c51109b10cf632985590ca90cb631d910a8603183c32842ef8b0e0f2c42c429989f21d543914289844a3412141c611205d088e26f8f210e0d05361d68493071620dc261881b105a0f42086c10d144201a45008355065a28943fe8991029a25140aec17906c505360bd8ed8821b01a4500875f021a0574512410d821a281c0a680691402088c2ad833d132204448758ed5140905760ae8990829b01a4500814d144a1db40aec10d00ca0d8c4a2414d829a28140868a0700d228041818895132221944b684b1108a38d450f414d80d2201c500410d80d2280408682ef140904360348a0102c6264408884e9026e0d1476b815d14220a643ad8a23021a20ec4a2866f143a113c29f8845109225b4738815901560a2448e80e2821b25140348a011dae057450885190a16233c4698283144a05348778e351432043450f414d80d228040b1899102222124738850302990a660348a01068a1c0c09b84e915ee1d2c3978fb71f56288c50e844f10f22514678847514310a0e1a2870306021d5c7d0874a82bb01a45008163132204dc08884e91f6e288c7758457108a21244b688431e0639c40ac80ab128a01a450083450512057451283010eae0de20aec28900d228047db8a23068a3bd42e889cf1f2a182c50e4069867a264408a88d1119a01a451084e90506289414c83c30962) (ReplayFast.packedGroup 6 0x20a627a84d8904f167c0fa8604903b005c7fc43d5903a0f5240ac4e315951f563988733102e400218dcdd7063636c2391c18b031a098a18dc31b1ac51b8627a87d50dc21c8a403c0731e091f562ce859b11311e76271897a8ee7004c04246e784ba352a1cec5d507391aa619a8337145d0fde2d283f68d0f21c44c246019d3a09d22ddc6770c1e104c316449b831a127424d85ba8bbf143c24c8507198e1e8c1ee84248b77187477445b983a640ca2aec05703063a5c3b3855d209916ce3c887f08b63074c72190328b5b18a43c444918b2a0b8a246c61320ae19ec2d787df1002193a22ed05720ce1f7222dc057016109fe72e90568463184c74541e7808a07dc040419190321e4c0544113819e442201ecb03007a2be415f881a807b2c0c08981e7161200f45778043032207f4728882915d62bf40e785b500ae3fc4460403d95e208c4575803d03ce2c240c8827f15fa06560e785b500ae3fc40ca427f8226036c58181fd01120dac0f384cd098a20a402383ed0a26134412081690b6205fa0c8c10d032208b2118c10d032208b428884cf048e092c3a84203808e3f720f6c58b039e16d42ed41e783ce044c24c9027160a165c0208b03040602241e083e905c62c1c3e283a9071e103c57141e795e20644086811301b608b2051c0a31cd60e4a089c45b04fe11745838add04622bac02984cd0a1e10ec0f38b01160607b40ff81130066065449b89390f8a112c48b427f821a079c13f8b0084632b740f38b0104862bf40e68033046111760f38b0115ba00cc22e824315fa0734118445d83ce2c04581882703da079c58086b1160607fc089850f099a141c22e845b15e2124458285ad0782123c24684410b7a10d405f45ad8a26143c26684d108fa10240bf848b02d2092422044918d62143c26683dd0b3a1e7424685bd088111760f388071601116e56e81cd15fa079c3ea8b0083db07b45844231832a1ef474b887883db2b7401981e71602076c0ca87c50f0a07b458387bd1d2e04340c88231110208d2118c07500a621e457541ed879a01d4029805515d6090c57e41e795ba00cc0eb81950f7e1f8c0f38b0703da414c58641ed95ba079c583803303ae06543e388410f8a1e140f68b090b161a141e685db08b216d4575825d15f907b656e81e7160e00cc0eb81950f8a1e1424c85bd03da20540c5801515fa015403a83c107922b4458241ed84da04340c8823083cf2b7401981d7032a1efc3f187bd1d2e09b422181ed078216cc584845b03ce2bac02984ed08ba16b457e445d84da04340c88adb092241342dd85b9035a09d408a883710da1a1c11741e795ba09b40f685b31612116c34b83c1022610dc0f3848c88b72b7413681ed0b662c241e0845b161907b656e803303ae06543e2878504da0434581819108b22bac118807500aa2bf42ef8b090b321a8c0f685c308ba180a2efcb0115c60974586867b1fed16ce0868191110208c20f3c0d715e1044e0f3811315b916c62a38b0e82272c0441d81128b5b1a5c58181ed0c12117638e8b0e88b700cc0eb81950f7e1f8c3de8e971606371457e81ed0b8610d4585867704e910d62cc86a30c09044e01981d7032a1f1c42087c510621e143c887bd1d2e14dc5818adb0a1e124424c8507098a2c1c2a4811316121c7421a83c107922c142ce83a10812109457186a10c02028c2d685c3000e06c457e443596061c7401981d7032a1efc3f187c50f0a116403a8aeb00aa2bf40f685c304ba420c5868b0b0cea09d2089c1d70066162c34283cd08b2176c2ef845b00ea11742d785b30b6213bc1fc81130ee620ac21a41e795ba00cc58186a90dce07240ff81e7032a2c2457e87c500aa1e1441d8b07079a239c571483b90762c3a440c49907820f2c582841b07891aa601986710d522c2c2c888811612076c0ca87c710822c3c34e86b3161a2c1c2d7905a9103141c26286af0d621522373c835161e20ec56e80330dce0654583850f099a1ef43e28e970f0a21e4575843b00a624dc49d844d00e921e61258243161a418457e48598b7a205241dc54715e120d613f810c8dcf2b7458184cd098a076c0e68b0915fa1c7430485c30dce0fba414c49b093e062c02e802b0a26143c04080d101391aa628384c50d523ee2413c36b15e1206e289850702a5205624e849b0b323e62403c0e115e11f5628884cf21ad1db6342827488b3014c03a4325871e0c9422c476b80ae10b43b1d04f0ebf1f443cd80b28eb7126450142e989be3b0a173c2e705d20d02206c40d186e38242088e0e8eaf0f247af440d881a38742078c42881b10342098c3c8e97307460f840d18351cee1e08f8a8e73184c8308e8304290c0602b808f06011cb61e583908e1b1a7c7f1470b807e2052033c4d700cd1bae01e8a4c88fb010423e46e989de3f4229fc58f151d12de06d84b6804b149c29f4023804a008a335c2291f750a6637b82988cb305dc86f465580da2cf2328c755105118e602288a8880f0d54670409b8136101a2ebce2f002d15de6f68fa28ae304546af439d89da0e722adc4ef1fa9138627086588a8b05ac074453f82f21c32295c4e91d9d13ce29188268047008c41a44eb89ca3baa273c4e91dcd12be0858fb0895314bc2968ea888fb165c7c6818087fb0ff47eb836c87fb00e420880a285d7164c17543d187a22dd469c81dd1a89))) (q (q (ReplayFast.packedGroup 6 0x259411b83c90aa107a60f483451ee2377c0f48c2f050e0d143558de9144a1a946f7823b00760f1c2c4903e868b0a1c0f48c2f068a37a406f808903fa36f21a2cdf50886289421e80d11902023c1a28def0d6a09146a5829d1bbe39f469281cf07f90a761e3829c887b2894044829112810e361258c80868b1a6467c8df71bbe00ec2c7828d815239e452d428783d230bc0628537051637a454f8a25050e37d4526823b01b603440a590fb008634947c58ddf0b2e41041e38def040216643b48f01087d0a2e06f848e850f07a461780c5082228ac52641e9985e07a41458df5051a0a1a14ec40f051f16248204287976a1aac6f486a51bde0f344b2840f1bbe39f446e828712690a2e3388bb5018a14dc1458de90d621a7c6f78df7051e10ac2438297053a0364640808f068a377c73e891c868b16142098e72851f183c6f785af176a0a3c6ef8e7d1a4a23747bc8f830f790a3e30785af0fda3e0c407428b88220a2c146896485171044338802f079a0f246f78ddf0d3239f46fb8d250c1e164444841e9976a30bc06285370a7e07a46f7828b1bd2123c07080d902963204029828f1ed6377a147d0fb176a0f2c5da8d250e9a23da145cc2f0a7e08ec0f48def176a03142218a9f079a0a2c22a840f068a25a46ef852d1cfa168c7c58b6d02a61d34084851713c2035421e828f1ec50a2e01780a10f1a398c4098f671bbe39f4145423b8122023c50c41e9976a00bc06285370b3219140f48d631a96024402a838d1bd2123c24280d908563204059823b0f2d0e36062838d08aa114420789691bbe39f43a689e1051e283a1c6cbb50b3207a46a580550c8a358c0488185005e0314050878d0f12204c3c18a4d071a377c73e83c51f161d34084862901aa32021c6cbb506fe0f241c68767071e01d407e85930e9a329c1628df88a7f2ed461780c51bea29ec29f8a1f1bd114fe6fa84110a7e37bc33f83cd154114fe6fa8411005e02a43c68e63102614fc6ef8e7d0b3a34940f48591143a40ea53dc537091e37a42088a4d92e2115c4b24a2b81b6336a512c411081e37d47b88dde943f038466d4a19924e3202508c411082637a4502c3df1bbd25d61218d4a8e9b2ed469288dd039a16640f48d4a8bdf095c64045e78b861ee22a8ce7d1bbd0d16208840f1421031604580c4851721e469240c58aa228942a88a1f018907ae81a8d4a818b25d488c8551027225d42f783450cc60d6477b828b0992135c269874d002e2f240628a19050e1c8c6de8a050bce1adc35e863b0b46121c7f683f303d6098a4bac55112ea28960b78cda9447437c84e4a21843a22fa4baca2112ea287c2a84a2192fa154250fc16b19b525f609c828a92eb25f42458de912ea25ba50ec1cd1a95286e1618fda94330c2c6de4a1385fa36f24f3c9e713ed282e69284c1185d26ae1228d4a8aa3154466d817b02ee26022a8ccdb0aa226ac0bc89c68aa3336c2a889ab02f2157c536455193562a640bc85509357258c497855f12b915462a890150746282c6ef8363135528466fa83c51bbd282e2a8901510f60e8c27c8ddf14fa2a0c1c58a909413030c3e29067190109fe67a85a51ac640b4048827f1bed26be54e8363136526ae4d789aa940f0744683495f926601cc4af492384de263a14dc63d053510c622683ad1e823c7c21848d58ea6281a175c03f05d522a645490089133161444c472d8b121cb21fec08f07f91c3606c870c80cf13440334879806621e244bc413112d14fe01a853e8047162c46a40198032008a2dfc5630b7d14d64918534940f22a47694a0586b212ca002cbc30009280e5df87508fab0e141c3890289671f547604327864e12ca500c4e50a790ace10d82b293ff01cc5ac49df86aa3bec1768816855f0abc4eac8170bf9273e5cc881693231bec17e872892cf005c7ff4945928a0b2237ac6f90dea0cb21cbc643084610941cb8f4c928b3b8c163493b84f64472293c527046a109c21284710f45249e11e8d629247062c0c48204837f06fc10349218eb23a62321c63f208d0ace32189d482cf0d6415980cd09ae059a48fc7650e9d1d363a7874d09ae28aa48ec8dd139d205e3378017102d245e5df8f6e9223269c19989a080d3113403448238c7a1ae23bec06900e61df4411490f83ba3be2486c68119d1242e37b80f3214124262858515084124162cf85a90e51240e2208016920318dc10f823291ff1bdc3a848f386b60572444c44d111201a2214c237045a10a4888414d9cfa0532034c4ed00e601a2472c451204923765da8d2503b637ba469c4110e9523462748eb4919f143419548cd8dde172213cc1d304f1230602a85b51fcd09e613c9032917f1424286809c91770f2c415446d83ca170c23648b58f361f9a454c385070e10e400b42e98a460ba2451ca091436284c2288a0a8a67044478244ab8a6612aa450c1d71b4d0476064811c85eb1bec17a42f189a2133c1784731827e0ca2301c59f0c051c0633687010bf91b1639886c50ea1227e35386408e8f14543a38440913b35e40eb8d1c89670e9425946e99ce215c407d86e886a7047c1a98f76913713b47818e711e912266339906e912f163c01d838e910316941158d050836220244ad08f0f01220611587a31cce07d41fa48798b16076c715483b80aa073403a482b83aa20aa418c091039a1ce2415c02f13fd) (ReplayFast.packedGroup 6 0x12bc6de4067976a00bc1e08d2500ce360c0eb8f79018b1f143c8878520a2027a033cd25176a00bc1e080c50a6e019c6f483dd1bde237443c87c50f223aac640870d1bee19cc7fb40679a4a16445da802f1656104414680a91bee1e347318e2b039223740e68dbd0b3a1a6475185bd1a96019c38883d6832304240d783c103220ea46178d83092a37d431483e91bde110c06285370d56358c048831d1902034c16b848d1bed0c762c480912082102c290803b16522cb4755878d0f121dc44098e690b720e4410a90571f92352c26e86151bee211412d8505063a375a355c5a50c9301140fbc229035207dc6de4629985e37a42eec40f00760a7c05485550b121e246f78e6914be15468178d62892b0f041ec43a9832206bc1d48df5091f16941158d04875306bc08483c1185e28442478de907d237bc44b83a910c6163c0628537208222640478df70e1a320214ec08f0539123e44b83a910c6163c8208a5b0122023c13fcdf70bde358a0c8c1af185e00ec08483c1018a14dc6928597032237d413f8d83053e37a41f48def004607643e287c70f2221047559055190237dc06982d78d223f8a14fc03b081e3e4c054427f985e04240d781911bea08ec69285970782031429b9041081e37a435583e91bde0a7c6b1827f1bee123c16b81cf12e90b5e30982d70301123e6fb8597185e00ec1a2c5dd190109fe38682451902352c0e786290f7a06020c8c03b078228440c841af985e04241e083451b062ed401d827f1bde07742c481af0f1a3aac04f8c81000e024403a8d630f0e095c42090551bed06be0ee81af0f06415403a84591bee0f1602a86e7190109fe6178109068a0f045da83c5091e0f646fa803b0d4609fa247c3c107b237d42d2803b1bd2103c054878d0f12204c734838f0aaa40bc6b1861d045219221ecc03b082606460c88896878b30bc6c1803b1a4a075c0c088f70f8a001c831434582120d141e283d90d5643ea23ec2c11b790f661c483f10d4a43ea1e2cc2f007604241e08df50826225c40c87931d56029c6408091124d0d165da8c2f007604241e08d250b2e0d146fa823b078a37a411d80c50a6e0f646f788790f7a1f1473487911d563204386823d1bee415c6b143d984762cac04f878d1cc640f40e481cd1a9636f442b85c300ce1c441ec43c5881e41021a2cd25176a00ec209889708fa20640e687931a963aac0f4c2431901042661781e91b0604241a28ddf1cfa011c67c8d251bde00e401187c50f223aac24a8c811bd2034c7a84345821207a46c18c2f068a0f142a8848e8b77023c2dc80570ebd154602286710aa237a435186911bde37dc2dd87890f2239a43f3874d190201643b387b981a602123b3c1c904e91d362d287fb1ac609d411481c9035116ee2d7804500763aac640805901a602140e481e31a96027c74682748aa300ec51284950f1a1e244098e690aa237bc2c483c7071d15463468a5f1bee14fe6b1809120ad123e1e28671068a30bc01d810903d2360c692843d0f8a1efc3c887e3092a37a43518def03b209d221ecd250b2e00ec17143c5868a30bc08481e9018a14dc21e8cf51ac614fc6f483c5091d14fe048803b092a0a743c48def1cd20a1c82b8df6887b30bc01d8d83018a14dc692843d0f8a1e447558c81092a40ac6f44495944a02a221ec181004607240e58def1a96166474f4345985e00ec6fa858f08260d1433880a90f261dec31943c581ba336a1a2c3451bd230bc6fa84130b1e07a46c1803b0212031429b848f01a602a4640878d0f121e4c7318e690ef62a9c2dd8d631bee0f141438def0d0240d41288d4a850f16f414343c585c634921a2cc2f1bea104c2c781e91b0600ec08480c50a6e1a0c14680a91bee1e343c488130f2a225c22583c71bde16f41a283c5008a07ec043805100b214fc64043c5846e19944514345942e08dc143c1fb0f7104260f48d83185e2ed40178287068a37a421e8ddf1cfa34940eb8551078a3e2c08480d71902421c24a4551976a07a46c1843d1bbe39f469281d707060d146f48287185e00bc6fa8f790f8a1e44755809f1902024406b8d6302960e8c0c6804b020a3ffa21ec3451bd22ed40f48d83185e15446fa874d0ce21a8c3488def087a37da3a6cc2f03d2360c5da83450aa237d46f48287005e031429b848508561d3467a8d630122027c3c48e690f2a415c6fb843719021d5e02980b28e9b30bc5da802f1b0634940eb8597141238aa35acc2f005e360c69281d70b2e405c05445519bd200bc06285370b1e104c054878d0f121e4c40987950ef61fa42dd8def1bee1a5c242842b086e3204029853f811e02ca1a2c287185e2ed401781e91b06031422180eb02ee05ac1a28ddf1cfa34940eb84950f8a1e443c280a9013e114400388e6892b130469243458792103c53989b500ca12545518a1314790a1e0f48d83185e2ed40628537050e0d146f4848f0d461a443388def1bee077421e8ddf1cfa3494243d05f004510f60ee8e811ac600bc1e5858920aa230442d8d4b0f0a23a41278c80868b360c61787571bbe39f469281d7068a19c413a906b0fc90d16526845521ed0a1e6178bb503d2360c0628df514f619c41438de9068a377c73e8d2503ae417c7bc4345818a2ed453d802f0712104c2c78965015223ec3c98def0ef61a5c2dd8df6850f30bc6fa8411127e)) (q (ReplayFast.packedGroup 6 0x9d40e481d31a9636f402e908904b60b7c18d41eb8b4a01141148257035232040f181ea84ff07bc11880851bd2096409981fb0ed230bc1e083e50bba377a0f7cd251b0607bc6f78067081209fa0f7cd251b06019c0998259046207bc6a581cb08120a346b18c2f007202a43c687891cc639a47158555205d07be2de8599031607bc3b4825d08bd0a361188d8300ce1024617803901521e34731877104ae32041288d4b03960dea118cdf700ce1024146823104b216943248132851b358c3098c2f205e0244141c3fd0fb909fe15c8c2e846334941188df71b0632040428de9085a19f40338409185e023c0528789107e0cf2118c0851bd2360c6fb867d00ce10241188d4b039630bc01c8601015108c66fb80670812093c6b18c2f007208c20fbd091209d021612c827f0b4a04cc0c48067185e106c6ef803b1b0610240fb8df703d237bc2c482831ac6024405390410f1a0f043b880851a9616e46408437002e097c2594085808a062402e81e30b8a021412d846510390a0e099827f03ee37dc0f48def04b216940228067185e106c6ef803b1b0608a412b81a91902078c75585b11a9507de12c827f0b4a04cc0228067185e106c6ef803b081208c40fb8d6284630244118427f84b2019c617841b1bbe09fc3c68e63087909fe13f8df704b2019c617841b1bbe00ec2048eab014e320404883c484ff09640338d25185e106c6ef803b1b06102421e87bd0f8a3a5c3c88eab014e320400380911ac6093c6a581cb209109666c18067081237d41728def0d02161412c8de9185e0a346fb827f05050a362c28899051a218c00183fd8f2202921e2c2571ac509fe13f8df48737074c13a42599bea0b946f785851b061a0412c813300ce102461783c5073637dc31c82839a96074c2da82831ac6095c81a8c80873737d403382e51b0637bc34084090c1e16bc1cd43c582661254502439b91320e0e7b0885e85cb09640c4813300ce167c84681fb04660b942de81e90c46108c1c1902714ea160436d8f4b09ea398415f872685cb096409981fb0b3e01140338b2b1bee0b9435d8423204e0f9430286090b7e40a47a542e59bea360c617813304b207ec022806708120fa41728c81011e02943c98dbd0ef60b0452e858d1bf10b9602c87b883d30fa40f442b98072224c01142838c223f0451f427f84ba09446408d630c22396c55342599bea360c6928067081230bc13f8d4b04b237bc34081d91cca183c3088df704a2358a13fc0391b061644033840903963cfc3de87c50f8e39a43c8877b050609fa12cc1331a4a00e46c1859100ce102483a8dbd05ca0b7c6eb8db105c61ef43e287c71cd21e443bd825904ff3aac52e827e82b700bc047889511d104ce1cd83fd176a360c0338409026637a4617802f01521e343c487710f0639a40ad82b91bde07741e688e707520f1215cc06707fa0e6c6c18bb5026630bc017840901521e343b887891cd2056c15c8d63205e156423e8d4b00aa06c60e881b088fb16f42d2818904ba07943b4845f9c82096c40e42b98736019c1fe8d83176a04cc617802f081202a43c687710f1239a40ad868d0cd5056e6178bb51b0637dc6e28d4b0a7e37dc6f48229049e3204073815b085a250a099c0670812106c6ef8c2f006a02a43c687890f221dc44098e690fce1fa46f782b91a9601540e88dc51bee04cc6b1840ba05e15640d842b98d4630bc20d8ddf031210242e181e5086a0ae41e0845f071e005c2aa8593205e37e46b1861d0ffd0e6e1fe8bb51b06019c2048df5185e00bc054878d0f121e4c3c887711cd21dec3f382831ac60e6c2058c2f005e019c20480a90f261dec3c4878d0ee21e443f38e690506358c1cd8de90d0640c41288d4b03a241342f7440b9bd237d46fb8a5b0b1a11f46fc439b88120e6c6fb81338f2a00bc12b8c8100a6023c1288d4b03a206b42ae82710162045409983370b8d0e6e52e8dc51132163c2c68d4b1bde377c6fc85c303ca01341ee839b0dca169a1fecbb51b06019c2048d250066075c1fe8c2f0d6a377c054841b0f1a1e243c88de91cc61dc473487e7207a154c2aa90531bee154412b8251190241346a543fd976a360c69281d70066019c2048df51e7e1f143c880a9185d0b5e019906910f10a2e2c78e36842f0f7473e41e98d2e0a1a0d7c0350b1211647f2905483231ac41f4828a8213415410b8274818b046c01540678322377c03380c5040606bc69281911bbe031467c8def185e04241ef8de900ce080c2968047070607a46c181d90d0a121a0f4c58b185e00e411d809f0f1a398c71581cf1b7a352c0c5805d1c8a12dc0a840c58322377c16b8c2f176a00bc0c88ddf00ce04241e08d2503d2360c0eb80c514150ea6017831d9d56198422c41e9976a168c1e08c2f04763494017809f0f1a1e2473187831cd221e46f781e91902090c41d8d4a83d31a943228d631a4a30bc47487fb039a0ea2033c1911bbe0e0c08483c1185e37d403383df008e33e45088de91bde19fc2c281e9031216ac66384a907fa1afc4b8807906390ff62d582891ac6042c1ebc0910c22329c31680371cf507a66f78df51bd219fc6178d2507fa352c0f482370d7e285a0f4c3d703d10ff60e781ed1fea0db21ebc0390b0a0ff414681cf075326ac6fb4067985e04240c88ddf1bea0b5c033431d821639ba16bccc7035f) (ReplayFast.packedGroup 6 0xa4c0bb90ff01f614dc40a8009213629447e5851f1fdd002629b8815067e045471689c50ad2263c4e5851f1116174c00488cd0b2604aa19fc9a70dde275c19f8a6e898725344ae892f026e0ce426145dd9aca36ca1b3c3671b1917662ee85d911fa281a1dcc3b5077212222eec5d916e2072c5bd45d9972e23f468d45c7883608da2d9c9c7157a05f456b45a793ce2632273d0ed09cd164e0368f388b23272422b89b6892f13a40888bc5167d04ce2748111092e2cfa00bc017018604ca152c8bd0b660a920a2c2370466069c0a2458d80361dca2b4c9cb13422734863898e826715a4099434b869602ca2c2c6e3059d15ee38e8866868f063c0c482c882330d1c08c45778ce63672166c2cd11060b2a2b0c90f1e8506ee0dd825114051576366870e8a4b137c4fd414d8a4a05322acc02f1d5502160ee80848153078c0544555856e052a2a9c4ed0ef915463ea85768a7f075446045059102331a066c1d30bb10326066801701910d0e088834289af25ac039893c855f1bdc4ea86dd055d12e636e86fe888b0d5c22244b786b219bc06686d6892b19bc76d44879832121c6d5448f965e2cc42098ae8891b2f045a1841317a5121e2098d9688fb016c02f8e468447174c344411d80e6088a08cc119023911be377884a88bf0304237443d939605f456044378066076c1e6908b10f10f5e1e0860685730ae41eb441f8ada071a1fec0350e590f865f08916851b19bc00b818d051902e605c87fe87af37845d783cb1bb10f1629790cc874b14bc41c43938296054c09c817e871f0fa442641af835e35ca0d4c1a91a1a2e240ed8d7e871b07941f4804522090e1e31785550c650c4e26b831281ab035466c438580b622121bdc05511cd0db627a84fb0f450d162858876867b1bdc25c8f6e8643142c7aa431f8a1a3dfa180c2c506d10b962cf8ea4826715ec1c3881702650ae615c8ddb079a2eb216fc09120810ae61e383c917610a3e24c8828851b0954259414d89e20532144c2b50d950a0e2cf8ea283d716ac0f542598962331a11dcf3107c105a6798816884630f2c22c41f5864239da054c045212d029604781f48007029400180a883ef133c288874883d7013425883a683bf13e443d41c19cd228da062c1c1018906be6dc81dd173506a60d48b6703ba34820d4c1d903ae2ec2099c3851205029e1e083a4810b0f2c0d74067810a029c0d486930c2e019c115891a80cf029c04281a900ce10246928133039207ac5da82451a96073c6f7876907820f946ef81df0082165c1c78d6310321e4c12c41eb9a4a07344d541339a4a06a4053808500ce10240998bb503be358c617803903de1e347318e2b0302162c6ef8def04020f943b441339a4a029c04281a90d26019c20481331a9601540ef8d63185e07bc0f5878d1bde1e0c2cc85bd11ce0f046b38dbc8353021403384091bea06a46f78585185e07dc11d8bb51b7a08c46f484230cfe16ac14482bf07ae358a118c0a7010a08ec5da82310392019c6fa8c2f0812037c125823f1902358c04790710fba1e44736803b140a0222118c085014e37d40d482311bdd08ee0d48def0266352c0338c2f005e102411d8c81011e02843c6877110b908ee042824b014d08c61228d4b0b6a08fc6b18611118e0e320d4cdf5014e021403386990b7a30bc0fb882703520214053823f1ac602440338409005e107a0fbc067185e37d42048d2503be3abc6b141df810a08fc05341a9976a07a41f284228267029c1228084814f021403384091bee04cc053848f176a06a46f781df1a960754617823b005e424483041f5805e07da0efc1a91bde021409980a7091e08ac033840903be399c6178ddf11f608ec14741a9810a04cc05385a5045637dc033840903ea06a473380491bbe329c1bf82831ac60614309828d1a9616dc6de82c1056a37e46d8859304610a360538133010a08ac2d281f50352003c42b8a1320f10a0e0538133010a1a94335427f83de3f5c81d41eb80ce102443c827f0f89029e6928df7010a019c20480a703d509fe3c8825983de30ba053c085026634946fb8067081208f464082391a96015c617823b0072029c3c687890f2a09646ef841b1bd210b405942599cc644da0f5cc2f1ac608ec3098e8703dd04ce6fb8df5010a019c20481eb1bde226442f88611cd2204c0998259176a07cc022827f1ac61fec7198c8084ff0a242d485ab1bf2377c1c98dbd057e329a12ccdf700ce102444c88630f22217c74b825910ba352a12cc08500ce102411c8d63185e024401780a6826737dc03384091132217c7348e97010a34940998d630ff632041218d4b039e28da0f7c0391cd904ce0338409113221847318d250266352c0e7836d185d07ae6fa8df7010a019c20481eb0b3e30bc0f78bb50512358c048828320ad07be0428c2f1bee019c204802f03de07d42cf860f047208946a581a91cce060c2db80491bbe329c6de837f0b1e0b0415a8df91b6208c61c986c30ac107ae6fa806708123494617803903d607be7488d6283d702146fb8df503d62ed461782010472352c11e8c81060237a406f83e9011107ae69285911bee02140f78d6303d600cc2c88243068907be2c8813303d7352c0e6831e826708e4042cd83010a37a413f8def0d0a07bc11882590266019c2048c2f03d6358c04880a50f121e4473487e710a6))))) (q (q (q (ReplayFast.packedGroup 6 0x38aa32dc89d0cb6076c68540a38076028a333c043214e408a330c0d702fd196e0ee889c89c313847c342f989d21c2207cc0f900550bb612e8f5285d30be4174868105d90a3e2f1828e8cb3167c35c46538b96140a324c589079614fa322c21d0139058e0048f46821b058c0864397872e04320bdc17b021911ce239810c82ab05540864643a21a04322e3c5c702190b36166810c897b12f4086445f88be043214dc29b02190ace159810c8c7f24ec08645278a4e04322fac5f5021917be2f7810c8c7b2404086432d865a0432219c433021918ee871810c8c6f3ae408645438a8604322a8c551021918d686d810c8c67393c086462f8c6e0432115c22b0219067e0cf810c834b0694086422984520432112c2250219089e113810c843f087c086421d843a04320cec19d021918a631a810c852f0a5c086429185220432140c2810219188631e810c846f08dc08646158c7e04320d0c1a10219069e0d3810c845b08b40864429885204320a2c145021918462f187288c07170c30141c19d2e0702157c6230a05005e00b82ae872f005c1cb40af802e02ba0a2c0170289031e00b80c68c0f005c3d441bb802e06ea1f0c01707c102e600b80b8874b005c1d240c5802e0312302c017202508ee00b823a82d3005c0b44601802e245a2fac0170de917be00b86428bc7005c7304353802e0d4a259c01709650cb600b832c8bb3005c7cd45d7802e3cc22e9c01719bd172600b8e5e8b27005c3bc4591802e21aa2c0c0170be915fe00b8fa8816b005c05a457b802e199a2bbc0170ffd15c600b85e28ad3005c75d4561802e2efa2aec0171cdd14ee00b8e448a73005c3104535802e1cda281c0170b0100ae00b802a8233178408c4069802e01a210dc21b021913fe1e0860488c7118c53c8a89089a2a52270ce3b0dee1d921d8c3b11a8d130e12780e2896f114408a8538896b1cd47e34493a2420432117c22f021910f671f810c83633b24422813512da06c472c4099802e063404c43c389d2044419b83c3025909ee13d810c88030e2c67285471c190fee09c816f1eb5005e457857f002d0ebe1e38bba873f095c119400980120432119c23302190e7628b850d08e2108211ac23502190dd604b80e286df1b8c48282ce854f0d3432d41b180a603f40188493022a09f43bb87990fa2014c3f980b3054e20dc16e83af03610a9e3f887d10de21bcc15381b105a90b6e24082da86cf38d44248e71022a13a409443498346161219fc4511e190ca62bd85d88553196c15482fd1c910abe18486f7055e17f43348567034614d20b3c6d302ce151c25b43078a52276a174c26d05d20bb2182c8f51b5a38943428e1e85f30be46cc8da30cea369217cc2f90cfe19e46d442f98aee366a176ce150cfa1a0c71042e98cf61a1470d429588021092149c0fb026505ee23d882282e314243dd41639442437204bc0c312cd002604b829300123b1a08ec5eb09fd025e004811d012e05ec7d940af85da02ba08ec163023a261a057c0c5015d058e4c0809702c605c208cd0cb0e0d025e08c809684fb03fc07e876e836f04ec867417585d2157479b4097823a025a0aac17516a9025e4c3809702e225240b8892902aa05c4004810b02fa25bc5b5895706723d942b887b482db01944d0415582da25fc04b816d129205b400489c721ca29b419c81551ec905d631e831e82db05d404bc16d012d05d640a817107f614f4422896d14b227347b290e514e105c604b8065125d055637487b482870b3c07a82c88233002408c412b8df213ec25a411d8012194a08cc75d0a05025e004834904f901a639a814306510096290851f15750026012816d00120a540aa4025804a43fc00482bf215e18ec14a91210bae42f2012c307130e0094497817b00ca2602012c009052a441a004c307001205b486f802502e222944538118804b00240ba800902da009418290df118a232408c402580123c4c1ad802500123c4c0b885d31e66058c4a6897b130225cc377851f08aa1722004c2f90011009687a8ac0801300241ba898700120dd44a6800921e200944948305004a002408590e502960cfc4ab4025801224bc0328dc080130c14004809706ce0a4c0bb90ff0cb20afc8578069133e00945294069822a2b5c012c10301f644842948e4b004a06dc86e81511446145c8878fff01c603a4036844300d227d44f1878b13d501a60348acf155e047455f406986de138c09587ab104201a408e8ab286df2aa41ce8ac480d32adc0348aa286cf261c04bc009060a025c87f865901f60d9c52b89d114aa294472580251486291c03987c086cf025c87f80fb00120d9c204817d087a271c4e28e4b09c226e21b3c6ef012e43fc15f90af0526448432c817700120c141b385291c9600940db90dd02a22a9421e89ed1446145c444910f15710d9e04b90ff057e42bc149822d02060b0c0bb855522421964004830512322af431f8b990dda3ffc40b834904d1025e4a68009125e025c1828137067213bc579833f89de0ce40bd836f06d63d941b387b5108639c42b08938812f43944ae4009a1ca002419f829302ee43fc32c8a5901f629c4081833f22420fec29b8815022a3dec45b8097109239c41cf812a812f272445b853b1e36110c2c889bb0a5e025a19fc3fb0a6e205429e884512da256c4a58f651259002618290e50986) (q (ReplayFast.packedGroup 6 0x23c0514031806200d45f2436b83ca180a1b2c6af0e3a44b21a0c7170ec90cf6146874886571ad46d58dad0cea368217bc59105ed0bd600388f685cf16542cb8e0a85b320d41ba42cd83120634117429983c641ca0ffc2fd05e9066603289b2818f031c454416d934e0194538416782da29620afc5690e9104ae11e8234824708fc11a40f382be1b943aa80f302be048c0b381990aee04ac1618fdb067904ae3aa88d709f2350c788815f0d9a048c01386f70e5615fc09585c10d920cc424483410a322d5408780fb12f6138c3d385011faa24ba0ccc7330679059e3aa88d709f203cc788815f0246009c37b84610cde1d3c32482470e661d1c1dc857681e714a407982370eaa13e40af86f702ce0b04395416782be16a43aa81230bb21c6427c854901e63c4401386e50dba059c28186c90b7a170409585150f460664129844106c90666079823282cf15b430082af046503ce0cc822d02ce1d5427c86f701e6057c1468a1b0c91059e0cc822d0eaa13e437b81230e5615fc0b3825507c2170c2f58f1101121d541d88f111279059e091857f09f21bdc3aa872b0b26059a0ccc15f03320b147ed41998246066427c86f70eaa1cac0af86490d92185c2bb41998582057a0b3c2550c91057e3aa81df03320c240b382cd053207fc39a895d02ce0b3414c815f03ff009c3aa8ee10c921da41728255045d057e3b0875509f2142c2a487b10a321454288830d02ce0b3414c8123004e07fc19882e71216106c21a846121563f4c087815f16aa03ec19582d885cf059c11b8199057e3f6a0ffcae10bb219bc31d848882cf06643aa8167067a142c3d8836b12c5059e3aa833d0e6a2574166875509f21bdc17380f30532167419e850b0a2a07fc3aa84f90a92009c0b38365884e12220ffc75509f2009c0cc829903fe0cf42858549059a1454173856310fe167437b80f3084e122424a8365125e21943da8e7109ae1e740964365822a04444d042e783320a640ff82cd0246009c3aa86f709f217646b3833106ca091c36487010b820d64285851906821d1c2a4810f091212c45aa80fb05b20b9c195c97b09c604a43d2896d0f9224ba173c95912a224c42a9895285b3253c4af8961126604943d2896d212626a42a989ac859b0a6409187550b260cf401382990be617a409187550bb2180412a819909f220bc485822f056a273a091c75509f221ec45540278eaa1bdc27c846b0a52350c46b8eb7059a00742b98027077e124c34f86b121461d3c7ba834105ce048a166c75511ae1bdc38785c90ff2286c14c42a185420b3437b875515c23b84294866f0e5e1464455892f12f212cc43281370dc21ecc3da897b1ce2138c2558ee712e603ec5aa42cd82de1942150c98706560de443287b50fea04dc08a833305a20d6c377855b05b203ec150888d0d9a0b321bcc3fb125d0cae4a68ea7125e18944c3898510222014036854310e10bce0858b5485e312c41bc42df8a260e1429d42a3833a05d2109c50702a100f601e821309320b14151403d807a084c24c8cc70a260afc5aa403d842600f424c82bb0547331c2898b54807b12641098cc70a261444151826d05be106c1148621007a0cac1788b1d162e2c5458d83150d0a29ba178c229007a12641098cc7031212742f7902710b2170c3b942df801212641098cc70a1e133c28384c50bbe1094239872908e21d7a151c21305462c4424c84cd098a141458f42a38932084c663850f099e141c26286271622002411285df08e6149c3b142138782206c15f821316320f64573421390360aec15f84cf09a20b7c17882f30426093401e4213899e134440d82bf05760b7c17982d1033a0b140248189041e2c5c5918b1f162a1b0c18a8767054621643ba8b210fb6084a16fc45d05be00f222ec81b057e08a458f42df85be067440d82bb057e01240c484cd099e1344262820f04661ddc5738b19012200ec3b3885908da2c8422e8aec8ecf133426283f307da1d9c02e909e8eef1ddc2888513041e0cac58b8b11163a2c5457f831503a6275a3bbc20f046621643b9820f0a26141c132811302a11dce5738b1115fe2b7c590809103a21ce216fc81b0456089401e82bf07821dcc58c82df15cd1dce40d82bf163d0b7e2c7841305bd1d9e289850f093e01e4069809d00551d8e394875f8eca2c923aec05d0dd107160e285ca8e9b01e427e8384877703d401540cb8776032c21d47378092052a035c4c7099601aa396c14b2162010c29d47278d621a8c11b471181364014117470f8ea61bdc29484f91e7a172439546498eaa3dba308c6a9122113d61a38610864f13d419341bf8bd606fa1a6c0350c910aa61a682a88e1b045477f417b852e05ea384c041226d0abe0c682ae86930c241a446c7831e1b1c2814553889a154a062c18b01891bd6196828102891bce28588ce8ddb067411b447788ee248427b84f10dda1e8c378c62108450c1e0bc83068ddb18841408236854f0a9c185409980b202622c6ce3d0b1a22a20cfc19f046d1ba6083810300551b9e08d830a8db7040c08380988cb3169432c46d780aa0b846e242af8b7a0aba369c25701d11b2e02b87628d6b1ad433e86831c511ad670e86771c3d06fe18181be8d57074c50a46a58782021a192c3c70076162420783248d3334b41e58b6e8d2715843a84689a04640a4442466ba0d2) (ReplayFast.packedGroup 6 0x1b145cc403f814a2ecc01f8d810b2608ca01fc0a51b76015c5d982431a9201540508c2b047a091c6b08dd50c26024410a87d90ee206d4169803e814b015c0e4800d008a4422050c5b70141015e02b812b046d02861218d4880af31fc6918c2b046e08d402b80a1019a2ecc35880530072023c00682391a920734365904f08561f443c280750782122420480a4819b08dc050800d07d2080404440a1846a08dc6918deb0142073c06640a1846a08dc11c8d231bd6162c61580390632352202bc18d18fe30ac3268de3085a03545d980571bd637941928ddd014236ea059c58d126d0286023800d03fa1634140897680af03545d98c7f1856378c2168039011e08e46a48057016636ec3cb88cb02ee377420780a082ef0f941b28df481ab31fc615808f1bc603540e680cc81ab31fc3b580cd84723522042c2251ac1003641a800c807f0ad46d7400d846e021463f8d81007e03546a4818300ae03340e481d103a62ecc6dd8deb008a0b0415f859f1856023c0068ddd07ca409c1938608819b021463f80571b0203346f8904f0f961f4446587850f3605dc33e8de303da2ecc6f1808518fe00fc61580e3011e00bc47490e901660f042158e93090905de0428c7f019a37c42db8faf1b0103560428c7f1b0200fc615808f02ee0abc0d680d513c2179c6f58283005e0f2c6ee8e7d081240da0d6c177055e035404280cd0c8e0f046158c7f1be200fc4f8842d1bc607b40d642af9856021463f8d81019a37c401f867d0956378c0f285e707820fa40d6c3a9176505de066803f02ee12ac0d68df485571c746dd41778392360401f81770bce37ac0ee82838c722eca0bbc233049a37540668d81010a00fc32381771bea07b45d981dd1bd606b66dd871d06d505de11980cd1be2021463f803f1bc603a421681771516086c2a28a67066a270206ac1e11b75033606a80cd1a91035666c808518fe360402b828301ba08dc1198bb303a203543bf8e97035a09546ea82d31b5e0ad46dd40d581aa0a0c11b8c2b01ba2ecc0178d8103a2021463f803f08b20f0417281f91b750a0e06a85bd059a021401f8b2701ce08dc1198045050e07ec2cf8623078201e41ed83eb07ca0a0c15787050bc615dc36084d905d608742eb859101e10a962cd86c684f30b1415d89ce81db36041cd8dea81ab33646f580d5176636040428c7f0b723a5c3f081d301ba1db46f140d59b02021463f85b90fa21e143e588cb03a630ac11b802f011e23a445d83c11bba3a4c73e4085854a33640678bb3185600bc06a82331bc636040428ddd079209e2042ccd9019e2ecc615802f01aa08cc6c0808507820aac6f880ed0afd0aae06a839e810b0354119808501aa336411982371cfa102461580cf1766378c6c0857f0cfa00bc0e8834c84f3093c12b8d491be203b60e886d6810b095c6f8403f8ae609b404280ed055600fa042c2791bba03b45d985c91bea37ac359869b1b0237c40428c7f054b035c66c427981da00fc15282791bd61764155c45d04650a9621984811bea39f42ef42798b9a00fc13c8c7f04ba21ca13cc0ed015612b2076c28101da07b606e8cd881db07b401f818b0866378c35c85c319f241d46ee82d1185608dc119840f0076011432c824d049e087c2818551055631fc36080ed054a36ba0f6c03f019b0944119403f886635240f68bb3007e377467c82811bd636040e985b50ce23ebc2e0403f9a9207b45d9803f097a37ac0f68bb31b02033463f80cf01a6118411940cd83a616242da81ed176619c402b85b904f203343e887d306b61e6c42085db078e378c06e8c2b06c60ec201fc5790b9210cc29f8c2a801b0dfc15a82bf003e36bc65280ef007e003229fcde30712103c6dd82c1003e0e0455d434da06e09d400389e90fc9007e16082bf003e37ca0f6c1ed03a207546c085d91bd507b6219853f03da0f041a68ddd1cfa161c6f583cd1bc637d42efc6b3046d161e2198e7d0af337d43578236869b19c41a683c91bd617246f1453f805e30aa0f6c0550ce201d43c388410af237ac0f6853f1a46161c6f982c11b7515e62bc85d98d5e37d22bccd810dae15e22e4c6ad1be9170663f80cf19b115e66f886951be912f606d8cd8886710cc25e85c10af237ac17990268af30a5c6c0823308f619c42e686b904ae31fc81a85788b830a5c6c0823308f637d45d98fbd1d62164c3388695049e37c46a48e891b89164e0e8857f849e35222bcc2511a91133e30e850287b3133c1ec457385023602175cca51be60bac6ee43878cb60e1a2b5c2910419154e5d28b9f08262ce2205c0550815152604890848a4f023c28245018a02389471186771b4d141601c866a8a0323e46d586730d0236b226bc2fd0aee0ab416444d18972140a262c56b0af2190416644c39c1e1a0470641cb839634a205ad0df01690ebe1d78bb91bf60f2c6ff43af875e2edc1e68dfc875f0f241d744ab9b0237ac33d8df0892b331c40f87a288db31cc63584a3189111ae6338c690946311a230c6d30d7106660cc8a98877f36241df86810cee380a1dfc3bf1c01117612780e6839735340e58d86886b1d2c20788d31b8d0f86274863087b3133424e8652870f2e8c8218b6486f30de41c342e18472130a0d9c05505c206ca1dfc67b1c090ee61dc867f0cf234da1dccd310ce634ca1d8c08f01610de673c80028147))) (q (q (ReplayFast.packedGroup 6 0x2ab40798ab300122ab40ae896a829b0cd417c4135825605340798ab3026a23cc4b54135937204d474d414d829a26e44b5815b801204ac5568f4715663b54531886512da21142588e3515550536419896a8283135c281413582de26e2095c00914fd04a62fd8309033a15aa033c0090eca019a08cc11b02720a141a9410d822e13a484a4109975a104c59d40ff8aee0da207cc3bd038903de10e822c818304e40b440b58a7603e2037c20704a208b200ec13f0a6900564e2886514d5001600489d1003a044451d800514ae09bc0048a3b21d6022c51740058012274400a830b003a28ec2588a5102223c5452a8e351e0a201c422806d148625b427d85f909020b6c43284671e1228bc52581931e2e291c66384470009007600480150616274400e80b500de3c544ce406f80120054185816b02e6437c46d806e816b12c452b80c102d602d2060c99b133a392c183817903be3ca44cb83a313321c742ea8400816b043407b401d80120054185801d13a101be0b080c105023c2c2a283750902408c0a5401d801213a4258801d14ae268430580250a7a213c40588e1147602d41378eec803b13a425889a10c16009429e88491ce205ac86f81610dbe0a5c07d8103092604a4015810f0281005608489a10012007400a806f147613a452886a9145e147c110406f802a00744e88f17004a03bc47188df14a20c34274853d09ce125c42280fb01fe03f4037896d0f3e04643f587ef065e04d47ab4119866218da00ac01514a9007600e8015021212c40b38a54803b370400e40ef801228ea00ec015021226845288a550a3e432c2734015821227442948e4b060e05e400a806d003a0e8c07780f3134220f45208a4f19a22912077c00902f20c1c7258995146213b451a811906e203ba08cc00914660e2c52b85d508a604641ea401d8c9613c40a6848301be10a200ac01d0036003c7258179002a048e0bc82d8803b392c0bc8015003a437c29d401d82f23d6a00ac9d1003a005446c808713fd04264708108821b0fec46d410982d603de36f80f70086030402840f782d6117a077c363147102d60b580b481db361c5c583cb1b0903560048a61019b002454c89b3026e0d0a05fcdc31b96104c3a540b38aca2a32054c3690e561be42bb40a593a626244ec846305f1021609e82fe8103162c0e780f6807f10bc5aa403788ee25cc1fd892f0a6e03cc0be8986801b183c2db83830c59000600680011be21d146fa400d801a00244b18df5006e003415080011be21cf401b8dd519b205bc01f800d087a24c4492894705f636ea028c10d047500fe01b80f3001a00dc00480811b7600fc0e480011be20c2c028898304de3604124823f054e3a9c6ea895b066a24b2028c009039200dc00680811b760c2c01f80011be2014476a89590abe37d449587450ff9020600680578012258a028c26f0002088a01fc0370eb237d201bc00919b200046f88057001a00dc01f8ca5072614b46dd897b198e377425182c11be500fe15f8dba806f00046f88409007e0f040288c2b00061e3473187710f06020401b8d23010a2ecc0ad837b18fe09746a44085801a02a46a485b51ee600340f38dba8103102461580030f121e54028800d02fe30ac0068157010a360411b81dd03a602045d94085800237c411f824b048a358463f8d490122116a028c0011be237d46f582ab0d2a1d9201fcdf5000237c4006852f007e02fc0288057824608da028c1eb0ec900fe34e869b046e1bc418f82f30f4500de01c8f26803f00e448a800280030214000803f1a91000602b805117660114042800d000207cc8844001985600dc6f1801f1b0219f413a87e50fc61dc446590490002001c04f4051985600dc6f1801f00ae00bc0528d4900a2360433e86d7069a0f041e484091cfa3772028c057044a01446b040a5810a00fe01f82431b0100fe042826d007d021661580371bc6007c02b864d001a31fc047842d0d9635240428bb300a629246b082251b0219f413a88b50ead02160c4804503c602ca01bc0371b7500fe1278232806f00fc5d980371b02015c326808503f207842558d491b8a3a5c3f080ec810b007c006893c807f007c02b8c2b010a35242db8dbb014a31fc826808f0f96232c01f40a5801a01640f3408580ae011401b8d81003e193400681e3220a0e341e083df1bd612ac6ee8589021100de02b822500ae358401b81f11b7500de3098c2b012208543ec87dd0ee21e440428bb3006e3a4c66c800d1bea02145d986131856024410a87df1002151c3598191091637ac21585af0cad00de00f800d000200dc01d9049194a37746a483df1b1500fe01f8056810b184c6158091042a1f743c880511a92090c2ac8c7e80a3007c39c80911855007e00f8cd8807f027c001803b081240e46ee401f807e31fc0288057185608946b08085003e378a042c7fb0fba1e44047842d013e0004524401f839200340288085007e31fc02b82251ac21fec3ec8813185602241c783c107be37ac6ee8dbb0076162400f8390810b014402b8085007e31fc5d98c2b01431fec3ee87910ab101460288dba810302a46a4405180ae02845d98045007e31fc61581c9001a0afc15a8ca51b5e03bc0c38037115a023c755878d0ede014404040a19b0208cc02b81dd03a236ec6f58d490b3e170c12680570312193410f8503056a) (ReplayFast.packedGroup 6 0xa16768834f055208e2109c21f045907ce5fc8bd70b722fc20f6c5a7131601944f54199833208020e5c9f911ca27b20ddc68d0ba505e60e586ab1a7505de5e788a11a6905062e1818b045a08dc30e8599028100f6266803d216905be1d781ac824f0ccc19c81f28207069406240e9849a06ea059c3cb177902665a88c890796324a04bc6e90ab9021e6c783cb1b3101661f9812a80a33a24824400f82f200da004c2370b42047a002c14b036e010c2498103000a025c8844005806e003c04380050472026466a40058132335404381b70296010c24980590a7601e402f805b00ba04fc0988051013205c437b82df09b61c6c05983cf1eda052c0db806d001e03ec074833106aa0024002898f022e38c407fc7b51ce2049a074c099001e2ddc0ff800903e607b419c80048167124c0a581b700860164043800f0dee0b7c38a871b0a7601e402f805d01d2042c1bb817105761e8c0d38f810166121472b8f5d0bdd02ce2bd8440810f021c3a9814b013203a4043828500b206dc02184930a7602cc11b87270d2218742fa80f901fd021e04c8cd5001e052c02c8513036e010c249853b02161d3402880990e862ddc153405981d201440a5810b013206dc036800f01f60544283851d00b2199c043874d02de2ddc3a18cd482df07840bb813303a5021e0db814b01d20164333805f00ba02642498285010e02cc11b87270d2218742fa85cb01fd02ce0a5809906ee124c16282bb06d23e042b840878ea6016685880e9029602640db8043001e05c4109816f010e1bdc39484c709f60162043c3e90166021c2428edf00be1104143823684270264007823919a901460a581b70086124c028416f8dc60b1408f410781d200da04cc14b057e08b40db80430206026408382c302160ab401b8107036e052c0218103057e08b404c800f092601e40b782390dee1c7c34482df04250ab662b8bef006e01e465a90810b0616542cb83a71c25041e0a582bf045a124c10e86e8817b02f401b40e38206041c07142a18de63b3214dc253045903ae0758036850b08cc11686a70d460c020dbc089092600dc02b814b016e1ba2071c097006d0226801803680b33db4242405781c600da007cf5b036e08dc00785290926052c021853b00b20a6c04482a1023e3fa42d08f5b027e04f40798285080e0d54381855500ad022620d839d060e0222150cf590906022214dc0e90a9613dc044400f9eb604f4249814b001e1ba2091c2e1006d003e7ad813b0926003c091428583be40820dbc1b71eb6069c24987370a76146402c8285099213dc044830701d2120c2a0833d046640b483b42859eb6069c24987370a76144c294854d070a0a143a09076850b087c80f41b78e6e3d6c249813b0247048c01b41838b6a073c7f9417f87e20ae40954173890204aa0abc64b0929053e1e5812a82732d540ce81b6823f08dc888822c82330bf41a38633132204641c48ad1094e17a407d8397055a0b2a08cc90908463bbc21084b90bde16442878fd280af437c0574037806e2604274811f125e25f44bc80571c6a3cbc7f5897b089625cc085818280af00dc4c080570232047c497808b129a2574199897d12f204e408a84e90a622114424884f108639c44058fd1025a0d841af80fb00da09b45aa89730a420fe40b981ab03a224f40ce8209040a17341848f4f130d047e08f808b12b9047e01b8981023225340ab817f1f89046608c8057125e047c19a8402823f046401b817f125e260476a895d026e424c4b6884505e2261c865855a806f03cc01b41198232053c4c34119888a0d5c08f88ab023207fc28582ec83370ecc095414f8e0622ac38280371302066c14183550a1614641428119125e0194667814f21ba0adc06282f683371c1401b88ab00ae066c141895d0a160cd408c892e806f00dc02b829b0542257214dc735087900de4c3803700ae0d64497829b06a2257214dc4ef100a2044432826d0d0e01b43da83550c7e0674421894d049a08242e68ef883d713dc095417b84ae092c11640c98b2e141205fc477092608dc05f85f903d600fc72b8ffd019102fe1198237092611dc05f8257053607ac01f8e570193012408180c902fd02fe12b817a814b10d405f4009801202920ccc00903310b4e00483408567002437342af80121982155c00909c10576004815c854f00244d742978012247a0cdc00903350a0e0048fce84eb002476e417f801205fa11ec009150108ee0048a88847300243b2422380122a6a110c0091531081e0048a928403002454e41fd80122a120f9c009131107c600489dc83db00244e941e7801226c20f0c0091365077e004830a83a7002454b41c5801229820dac499007a1e8a0d6c3f10255064628b850d08e6145c2868427084a1e8c35985c68307155c095415b8cc61c0410d815b0305061e7c2812a83071c041a8834f056505de004836282e71fcc16e82d509760c5a0b7c955046d05ae0ce820c82b70a440ce832d045d04d6119822d0b4a1902095c12b067625aa095c9b9025604d4558412b92d6022c531800902d204dc0958335155a3d1c55984b102b62aac7648a4282d33c5401b41618fae3cba09ac96b067626e409a8a4302d205840958337021a09bc09583c300da0cdc29580fb021a09b44f2811d8612067431f811d059e087c05c4169825605841d58ab282c3)) (q (ReplayFast.packedGroup 6 0x9640c9832882630cec4d3811d0266003c536816b1c6a213c405802704de0d84198815d0a3e139c07d8fdb11fe3f6c08e86f7026228bc477866d0cd20bf41b784d082d705c4535416982e229ac08e813302e20cec0078a6d00da06c437d80db0926033c06e84e90a3e38d478288d1092e211c424810f097e03ec2f08f031fb6206c08d82fd097205a44d1833f02ba01f403c836f09b20e3c2ae802b02c6029426788be82d3206c1d281bd070904ce01381c906c5009e08e84b113ae05ac099852f004e01ec03b81a304f6124c11b872d012e18540b441a380ee01ec297818903461cb404b816986820d22013c9d7026604744eb83090962009c536833b0262050451489930272147c1724133823a0c24258802714da05ac2768131004a14f442385e1026605040ce8a2902ea289a099c1b701b6124c036802714da05ac276811d0962009429e88470bc20c2419d8131033a05a40ba89a5145204cc0df80fb05a105a60db80db00da0474258802714da009419d816913460a4c16841b7804e29b40b584ed023a12c4012853d108e17840a580fb09ce0cec4d287071345009e08e8027001e3ca41ad81b700f601dc06f8f5b098a14ea167c529001e0b620b5c11d05b601fc184816a85230bdc0904283859a0c9208cc52f09620462038c071183631e42ac808f04fa1e320dec4a5078a1b341b682ce836304c45148533132505c6258811c82db14247954169852204c408e8a2711d606fa098c13103620712098c0f3023b04740e2816d0262003c0de4131838a04740b68ccd14d904760e2813102d204740b84131823a04c40b8c33b132504c609881c482db071408e8a2d0262071408e8a2d02d305a40d8411d94e2047419d8a65134e05f485c8efd0a42139c07d8b79050504760b68a6d023a003c0a5411d82da29b4297800f02e204720b6c33b0a6e05b41bbc37705050e5e31086ba85ab07ac16a854a872b15ec21c439380e613ac22b85d510923c0c73883d31dfd0e460ae82f705fa3dd216cc1eb05b1066e061819a81d315a4074438f998e1614754438d800a01fc02b419b83360bec21f4383861204e21bac02b0b22445a0dbc1b705c2003c02b41b78a5213e4007854b01b206da071c05701c6052a1b8c0bd0dd104a6094812082d709ec0b5436982e606b21a9c1730241088e0cd843f0cca0482044c2e1011106c6536853104460cdc1a984b111e223b453584e90786043429581b11c690d4e53683ab14e10cb61408120837f06740df822d046e18741a9832c86cb1f3409042ff823602bc2a8813d043a19a417f8134864b058c19240bf850218841af80bf0de21afc81380e686c70b84002434981ba3bba0a0c27b033a29a40a08634867b010c03b802a8263088c19b833d001e432c007852906923f540988f5a8693136c27682d985b2152a19ec11514d90b460ce8349023d04761ad864b0a96109421081eb0c2a012c1a04115824206ac274811504460f0c19b83ab0a5621a4778806d14e203ec08e89d683570ccc09081ab078621bc08683ab029a01b407d826d04de110c22780e701862b2408e89f28357048419d811511720d8c137898f0c7e08740d5806d00f601dc78280970a5a27120d5c12106760d8c13684e904de263c0ce823706660b4419e89bd0012047c7f48f1b07ee408442281ab06121fcc23789cc867b0cec0ce82370c7e087c45c8537022a048430a83651386113c1f080fb0ad23f6c08e823906790d961ac80c301cd0d8e199816106c2110c22b844f08aa200c40489c3137a25b443e83ff0a5e108471a830b0029088e19d89a682430cec090822282331294366811881cb066c21d403781ca00da180c301006d0bee17d803680fb01f401b417382e600da03fc07f006d01e603c803686bf11ec01b435b88f200da1acc465006d035e06b803681c3038401b40d981b200da06dc0db006d034e069803681bb037401b40df81be00da03dc07b006d030e061803680ef01dc01b40b7816e00da067c0cf006d0346068803686770cec01b40bf8c4202fa09ccb6b027100f6287803c802b0054103411d84f60472086c33702190646310819082b70a040ad435783a2102a1a9c57d09ad06ce0ea81b2869b173432d406996ba01a2018c02f00610b9e2c582e6868f0f0427e434387820e821a0c3c1074d0c9e1e0860882570fd4095432587da04aa18cc3ef02550c5e1ee812a86270f7c095430b872a04aa183c39902550c0623a812a85f711a4095407d80fa04aa17bc5f9025501fe03f812a85e317b409542ed8bca04aa166c5e902550b2e2f9812a85730f8c095407980f204aa142c3b70255058e1da812a82bb13ec0954145859a0512074c18b01d104864e5815d15b203cc56a81631e2e29bc432896d108a12c409041639396057456c80f315aa058c52b8ac121de21144b68865050a29ba0b1c9cb02ba058c0798ad882c7272c0ae8ad515b20ae416589ca82bb00dc0b1815d15a90bae895803685cb03ec27342e1906a00da16ec67104710b6e2ff812a85b304ac23f803685ab11c4095416382c600da165c3730d9d0ae60458a6e855b093c073c0e7006d0aa65c183c7079a2e02153cd6b1ad20f245c2408787e204ac15382a9010e2e3a154c3c7079a2e32153c3f1025636645c883c91b210a1e7118bd30796383a0a7c3f1029d01ae03583130e51) (ReplayFast.packedGroup 6 0x1441148ba506f200b45bf805104522e9459c84090822154c5d085ab009a029c0b9405185022ce40168b7f031a2d9411b80390c42014409582c70592036439287c5173e1e4483e809f1696023403186e880a30a0411b8b65170e19c459c8b751f4a2eac350868f17462e9c2c58051000e1412095c02d16fe0a0411b861d16722d9401c8b8702561f143c88eab049e2d2a095cb390072008c2488ba31752170c15240d996ca0b243848725173d00b610782e1005a08b40c482330b4a03642e2812b004e14e412d8730825705bc5cd40d9841e0b841198b39005a054c1168ba3170e0f441058b75000a2eac34781210d0a2e8409580d7173e2d2c2d6907c805b2e9c0168ba101b20a0409086750cf22e945d1822b02fd03660168ba1174e083c5c3867d02422ce411980910c42415c3ee8791013e3ab401d8b53173e042c1f3402d974e03645c3820f167208b411980910b4a415c3ee8791013e000c016803b08122e7c10b80a7174605cc0e240d9974e083c14080d902422d2c09c8b39012a1f743c8809f000600e401d840916ca2e7c1158217174a19cc5d1417f85c2083c5c3822f0cfa04843508baa82eb08fc0a9cb87167205d45d28233046e05fc0a98ba082ff167c5cd85bd0d2e095c5a5808f04aa2e741ae819102fe085c3c88b9f0fce0a2c13881c909fd06462048301000613fc3c881c91e3905d60c881750d1a16645c38b9b167216f400187910fce071c18084ff03922eac138874506ba2e720e3c5990d1a40b20c8c68d0b321024816417fa0fa3aac5cf802d1e4505d6073825f173a2e6c12b817516fd054e3418153024105be188825b1739054e34a8baa82732d2c5bf87fb174d03160d680c502fe05bc3988190818b0aa4153409d831614ec2d281c7018a027445f85150c36054c28182c50dfd00766ab8d7d1ae2007409c407380e60c6a0e0c143045901ce0e08072839b23fc11c41c1838217720e2c67b02410706188830f1ab906fe2c082f1068e3f4a0dec4571b9e175434285d113ee09ec6bd41b984ae039a0dbc5bd19f506c61a880268357158c2b386150289068e04580268337158c2b386f4831f086c0134171893e143c2898645005505ae35185c309fd0556337819a829f030c796413397a219fc5e6412b8d22169420d902c8233140435b8120818f199406341078b7a13fa034c07f01d500de678810702aa32e4099811900d200dc3de8e6919a604ac7b4824519da052c3fd8e5118a504ae6698133039204ac38e8327028208e201bc155196200dc3848ce280d304cc08c81c902560554658803719c601045ad814f039a32dc66985c30e3a29dc1358ceb19de01a42484133820e32e466b8175026632fc66e816b049233b20b5c155196200dc671810703021ef465c81c1048232da099c155020e09b4116412b82aa32c401b8ce3020e32e43388281023208bc0c087bd107e04ac6748cf10d1e33b430985af0c9d04ae0aa8107050208bc3508cf0806f0554083822d02561f743c88037081205546588107197207bc5f5412b820e32e466b8beb012208541088613062205ac67640698f7a39a40838cb919ae41c442880950622314c1238cdc806f01a467c8b5b020e05546588cb902562fac01b8c53048632dc418824b19d904ae0838155045901a60838155045a05546588ce90b16041c65c8cd7050208d45f585a3012200e403482e30f7a39a4095831119ba37041018037048e314a095c2190c1a1902034c155020e08d46748281024205c457a841d060e0b54678823902ba1bdc09580690e7e1ebc1a8810719ae009c099818f0a7501a60838cb919ae337403481918622009a095c285070a04aa0bac33106224454013417182aa32c42c585d5020e05546588cb9046a2fac2d1903b0f8a1e440b8840904fd05c60838cb90122029c0258ead193105ae1248cdc82ab041c66b814b057604cc1508026829f33a45ad814f19c5050e0ce8004820f05a40a181210502041c075800504ae05520b4c2e119622fac66b8119197e041c075829b000a05ec66e84c119da0d743df87e304e6334c33d87f6806f02ac01b4143844a08a465f80eb19d600140fd814282ab08a40fd80be82871a0c48641418a5207ac2a54139862a009a099ccb9062a3322006c58f001904c61a78026824b0e14352411d9daa009a08cc1c9000902fe17486b9024101ce191802680e301c41b38f3700e626640a0811d131501ce03887ad0d9a38d44248e71108e178426f812500e6263c18486330a5e067413d8141017e050c4a2822d040a07d42fb8e4d037102fe0a0813880e303ec05f80fb1c6a211c2f0884902963f6c08c82fd0282047445988b1131611441c58175113609646e180d700e1047671a88491e06137c0398807097e0cfc4de41199c6a21247388f0309be046403988070e1a12fc19f8998823338d442385e1023a27441848118823b009c2e781aa8233266415189d0817f009c26f80bf024206ac1c981190706274208ccb550a2e3f6c0a58e35108e178417e84b90232038431d89de82330bf40de8118817f0d7c0aa4027823a0cec01381710266003c53684e902d205ac28f8e3510923c0c0e280bf00e60e4c40381b1092e234409084bf01f60bf419f8bab134606445aa40bf823a05740b48171004e0724098812105ee0e44140875302e606b40958f75017e)))) (q (q (q (ReplayFast.packedGroup 6 0x146c0a380290aee12e409f806f0c220c44103846b0146175409389d0814730246b78d6901463282037c1af00c307c419a898e80b701840ce80610b3e0cec170801906be0d6c1808443064e001427f810701ae170c132826904360cc401384b100de016c05fc98f05f227e202dc12104de0e4c02d406f81aa081a030c33b05c2173400c835f02420d6c1ac8301088608dc11686270b32086c013806f00c200140b580d704d20cc4042c08513f20884563826f09da1f3a042d025197621144b6909312460782030c06f05c20064116821b004e08dc2cc833b0c7a124c089835f06b60c04221808500c208e467d856f0b860814364860503ee3f6c19880fb05860e0440a81bf021e0f8450689c6810b0b84249801901ba01ce03b872c80c30b8411b8019045a17ac24d863d0b32124c2f1806f0c0203a4030406f85c208dc2cc8019045a18f4249835f060216f442c828d04a2041c67d856900c31c7438d820501ba0e14396401985c2006202dc027008f20144e34019808e0f1404280190092010c0bd80e6803314bc02384210a1e03ac1e28019001e02140de80bf0c2a185c249805b00de15a4030828d04f208b2030c49304721c4c38d89cf00c20eea037c493035a017e03c86e880b702fc30a849301b212cc249808501d606f400780bf0c2e185400c8047078a14bc21083ff0812242402f850f01b210f4013807304ae039c06282510452178c090833b00b6273c169871500de049202dc0e7092603d4015807700b60adc0ff80c1079e27440938d27003e30c2062c5bd051a13fc38980770776273a039c493045a03fc06282bb139e1c4c03940ff819e09840f1805d0d49036604280eb037a003c05f861504aa08b412f80e701fe011c12d84090a5e10841ff81210e8a064406c40ff8b7a07ec27f405f8242003c249823900be095411682bf036e05d206cce191aa230f46b68c8f0baa16b4001405f801e08e4259404781d6003c04281bd017e185430b8493005a08b406c825701ce0e94023805f00f2016c1a0828f04720a32060c44d08ae03040bc89ee80333bbc06c8018817f04ac211408581fe02141cb80bf01b23bba05fc0eb001e03fc090832b0c2a02fc29781570842143c1ff8117017a039c03c807700b60c9c27f8fd30e4206446e6411789261ba4042c085078903fe24980ff045a00b41e28eef022e0dc40734117892641dc37440ff836a03ac00784930a5e055c10e821b078a108421189090de208a42878615047215a40e68efb02fe093403680fb004e124c19d86e900c201dc26d871b0e3e0f3c4e8898f1eca045c07f4061870a0184073410b82ba0a0a075c493000a03ac026872c81b3055c095802d0b46124c297817b01ee039c025810b01b106f61af82810de2188409541b58a5e18bc14a4173804e2d7429c8730818308ec0608335137d055e1708084820b1af409040cb85da048205fc6bd019502160b9808504c61c8c134821d017a1ba401682130226055c0428723014f15a47ed8750810b05cc042802d0426062c016822d031a044c0ab8047204e0d0475483d9057202fc0238157020a15a416f873f0f5d02160c580470a5a00b407b811302ae084c2498085005606d40538078836b124c0898157036a15a423e41b5805a08dc310805b008e044c03b81b5020a12c411c41b58616126408981570b7e13fa0c5c113005a08b40bfc25301cd05ce016811302e6011c156822c82e7062c0898157005a12a4116824f02e6157402e80e682e700b4116824f022603dc0c5875d01cd05be2b4869282af168c2ce80be8273089c091c12302a503a60c680e88227044c09c8313005a055c1b1827b024608b20abc02d02720c4c18b811305c2054e1048004822700b409c81730602044a09cc2e1005a171c11b85a3014e012c08f8fdb092600b411b822d0c3a168c34886a702bd04ae01682368227038411b85a3023d041636880cb860a0482042c01b020a1572026c07701d500b60428259010a331c0ce833b0216052c00782e1005a07b419d898f1dfa27f2016c085198e042c0a5800f0b56013425481890aba12bc2d5804d014e032c2d5804d014e01e405e802d1af6039c0ee82171b9d032e03c823902e602f40734085810a0d6c0078156810b05bc0c4804d033a054c2d584a90452032c042841b045604aa042c11300f2021404b412b8312039c05b812a819705bc310841b083208a409c804d0b5606241a082f3096214ec0ce82390242009c065817f056a36dc0c8c457089a2b1a0bfc327047204840bac1bd1b9905be2d5804d033a0624170823302de0d7c1808121068212c411c83270a020954259416f846616ac02684a9036a06241a2831f1c9a0bcc04b8341017a01e40734153833a01342d580051b8242c4115834106020c7a09fc2c1051104e639a8b6b027e0aec406412b817a025a06cc34100f2025a028c60d042900b60168b7f16720144090812b170e03645d2822916ca04e45d1820d070e1a142c580050a0a2e8406b808f169504e659c802d16fe03645d2822916ca04ac5c380510242054c5d3867d17422eac09c8ba90b2a42045a580d716b104e62cc8713023e0d6c11c40d982562e1c02880d9024104ae0958ba101c22d62095c02d16fe089c5d28051024219d433f8ba702ea2e8a06cc6770d022e9c0a98ba280a32ce40168b7f0ce2) (ReplayFast.packedGroup 6 0x56e00c8342828b05dc006413382660032004c00d003200220a1c0190395047e0068019023d04d600c8135001900f600c803d0019019e033800c827f0ee4006412d89860032094c16b0019049e00c8710823704fc0064119803216ca08bc5250019042e218800c820b046400640ff801a006408b40f982ca0032076c01901da0032078c0190c3d026e00c809a81b3003400c80d881ab003400c80d481930064064800c81d70df400640e98cf60032071c26f0019038600c8a46819719cc00640c78d02003205ec677001902ee00c8855001902de00c89ec816b006455c40b380322b0a056c019157902a600c8aba814f112400640a388a60032045c685001901ce33f800c80e319e4006406f88aa0032035c5d5001901a62e8800c80cb115c006406385ba003202dc01903f9013e00c8906809b113c00640458d16003201fc0191379009633791230a2a061a006c00d065a124c0a58025007e03dc374403f865a08dc0068005009a01dc02d815300c6015a013c0190e750096006832d0285008603480048027004c0f3401b85ce4202006c00d024e006a009c019007e08f2006c33b008a003405481e0801b0064022832d092605d4009833b004200944de89cd0a4201bc0ab800d02de02ec4c7863f033a082410f80e8804b0064432806512da353c561402180320cec25880250042139429e884512da0054432807080430cb41a980270042039a022c01900260cb4007833b0442271c2d98137066a0444432812909621ed44fc8acd1ce2138c77f8ecb025a009c14881dd03ae00b40c58d28808701b419d898f00fe01ec03b84510a7602b44e2838b113500fe0be81d2804f0a440b7400d80260cb400683530196124c0738145016e02f4374803f00560ac405a84cb09aa0c62006c013065a124c0ba800d0166013c039805b01ce02dc05e86e91fb6057a006c32d092605d40098233046e087c0ce83d700d6170c013808b01d6077c6108dd11a8e37240068dd2804f01ac19682330926039c05e86db04a6029a010c02d02f6055a00dc06f004e1bf40784013865a124c06e80a3019e0cb403780130362063c133401380de0cb406780dd00da0cec085811b0042004c00d81050786059a010c11b02160cec1968493019e01b403f807700f6038c29d816700420dcc1d580ad15a5008600c84b71379006e037832d092601b400980450036008415986a50446010c77d83550e060dd47ed404580de0cb424980c701f2010e00c89bd1386059c29084471e0d004e009804500863f6c07081df01fd046e00c800f067616ca082c11b01f30d542a840a3865a028c03780f902b60412054c0a90217003c05cc33b0331025e2848405012d02a600c81fd21de21144b68f6506ca03ba02ec0dd0009016601680590ac606842d4888f03350166016805d00b2134c0b18729033a06240c980b90aea181a02ec019005a062402e856d02161714054835301ba227c1be405d83c601740d286dd0312181c14c41a589ea223c20f419b832641cc02c41078ce2041a0c8c67109fd05fe33888c2824319c417f40c7818e04820bcc67105a101c61868070822b0c34338811482ef19c40e64175833604820b7c3690241056e0dd8120801319c4004411f8ce2047a09ac671026900f6338803c802b0c3400a40678ce2019a013c02702b604820b5c67106d5051637a8120827f009c33882aa824f12d401341258cba009a00bc017004d04663388296822f19c4747410f861a408207fc30d219d03e646a812081e317f401340ed8ce23b7a075d1190241038e892812081c344bc09040d98ce2153a06ac671169903263388fe8818b09d401340c18e6a009a059c6290241028e3a9812081171ab409040738d1a0482037c663024101ae32f812080b71a8c090404f8d420482024cb4918d60f2c637403f834a013a014c2cb0bc5006600c82e1000a124c03982e10926038c00cc0290032044c19d80e101ae037402d835f02420d64180835b0886102401f822d0092086c013806b00de37f4126808a80df1754037867b186a007c696406f981a007c688406b846e189c09080a300d60934037406b80d603b2051c08b049a0214076408b846e189c037c20900dd02165dd8c33190634a404781d7019101ae33d80b280930064070803f046e189c11680290676037402d835f02420d64180835b08860944104821b00de009a01fc0290032044c29780e101ae037402d835f06b6021401f8f89009208cc24981210116093412a81190472025c16282bf00d5022e1df866d028a0b1415d8b98810b022c013801906be189c014833b02420d6c1ac830108860674037c0850baa02fa014c01901c2037402d835f06020d6c31e8029046e08b430a806f01d20822037c21b01c20cc419d849301ae0374090806f04a2028c2ea8177070e08e42b481cd0e3e05bc07c85111fb6070c07882768147009c198812702de070c4e8406f804e0cc419d849310ce09a409384b3102e274439e84b9047100a619880190226038424980d7005209a41308229007e0b1415d89cf003203840d5402986620064070806f04661694014406f8032044c070805b06be0d6c114825102320c840e64029833a0064070863d0662044c19d852f0926035c06e805b06be0484180835b081208cc1338417011615a4259866d102e009c11c873d093a)) (q (ReplayFast.packedGroup 6 0x4c37b80f3034601bc02684dd108a25b419d803903c203340888137004e0cc40ac80ef007e02ac17e8643024100e60d3801300aa0bf419d803880ab004c37185670dee068c07b810f0c660d54057404f991630e48408d2e809b004c25882068097005c61384131bb101068778016807f1bdc06a4033802e17c46cd4013806614dc0094033802e08040be833b03c1004e19d8013006600e607781e1004e068a019c0b906ed00ae05180368053143c1ca4027802e0ce47ce90ee804b03ec0b1401780b60cec01f8017034602b401280f30165009609b833505d6156a00bc03f002e053408a844300ca013407080250169005e027811d01c204341e183ab04da038c03680b3002e02da011c00f01be3d6c0a58005027a04ec19e401f846e04e411640118352047c11682370b06000c6148c7d0a4e3482006c147029203fa005c5a1017500262498233046e00b4243840d001204b461b8e0f0b3e02f4708825703d2002c644848d0856023c0788558801308dc016840d090e08cc24980091886031c05e8c3f188a167c00582fb001a07e4610400b8b7a095440e4009846e00b4247840d090e08cc249803b08261bb400280d701ba325c246855900a61e343b887830012388c14381dd00e900262cf80091aa6170c094801102ca087c0ae802902062a1a004c1d120920dec0068e28800f2f2c1148d6d012215243c687890ee239a41ab90571aa2097470f400380e6162c02481d90006149c0748071000e30b46138113184a06043de8e970b72094460040078006012403981d90b1601c484081970f7a1efc74b87e30b72001c82c825504a2300a003c1d90b16065c3e28785210203a461d8113186a010400380dd04622d02003c0e917d9000e00382270006012403981d900ba01fc034858b044e017403f80dd01a6089c114800918aa044c6288bd5032e1f0c750801f07161b62003c003000e089c0058057022601242e680990a8e0064074807303b219bc0114007809203a403981d90006044c00580230b1609440138b33168e00e428280070305009e2c5887900661f143c2812500ea01545ec40238b9a2d3c6438c9117be0bd416b400b8452089c2e6808a8007012403981d90b1603a403880030056008c01c87c50f0a002c09280a9178d002e02480e9044e01c400581b91c0d002e024807301d200ac01187c30f42162c0ec8505001600e403885a3004e056c02584a101520404654402b80e202a461d4003809201cc114861d044e01c40c6816700be01dc03f807b018201a40ec858b0c4e2f7464280230a0a00243e187c5011a002c0498c8d1d421e4401586eb0006312c27980f50daa1b0c63b405f8c3a059c024807303b2162c11482270c4e01c400280cf17ba3214011850500121f0c3e2808d0016024c6468ea10f221bac0018c4b00be01a427986d880bf063402f40738c3a059c02480e9045201c40408d3317ee34ac1288d0300e6034462f407380e208a404080730183033c0b4408180e60124074822901ba32cc03980dd0c3a059c1148caf04a201cc06e80490452020465580d117cd0206114807301ba034c6264073809203a411482270b9a01cc04081130d32030412880da81e3014c1a540db80ae003c00c842b01b60f2c5a28b350b762d8206dcd0117ea16ec62e40c181ae09740a94081809203a41148071010101ce02480e9045201c40398081815234ca039c0490452089c2e68113018201cc1288b7301022d145b48b3516c2034601d85b11d5502062e6865501022f5c62c88bb18b9020622c877f0f023a5c4658eab03e501ce0748d2d16de31845fe803b03ba0c72024c229044e01c42e680491a26044c688807316c60f2c17d809b0102030606b8229044e093c0a94081822634445b183cb001234645f98afb18b6015c2ac878d10261e0c17788e919360d34040808782924072040cd1b1a1a030439f82b71a1e0c3c6844073844e012411480711a26037465640498092089c0388c0f00e62cdc06e8be880e7089c0248071181e044c60683cb03b623dc0298bdb01ae2fa2024c2270b9a01cc02480870152055a024c081044e01cc089808f01a2012463580d71979034611482270b9a076c433824f1691012604780070b9a089c039811301a20f2c02480d716ad0346114822711ee2d24045c0d7024501ce113803900e20204003808f0306022c0698072811731b41278d3e8103162c83f407381ba313a038c08b010201cc113861d045201c40b38c0d1a22162c8408c6b019e32f2038c0730452089c0458071088602a460a8d17172a0b5c00384368153089c0dc40738116020403980a90256364a054c225047e01c403984430b9a310409f858b210241fc64a800701a210dc0994081815217341c48443078e06b42c4807100e60a7c0788225188631045fd8245180a073c0c087c71082036c04081410e0a018a078c0a900e6022c2c483c7053e304a054c3c70b12022c0388227053e30541148227031a095c10e82510cde05ac00485cd0712110c1e381ad0116049c010807900fa05c429d873d01e21d6c0a4888701522ffc5f9819517b502a61c4808b081e0a7423680a882d7022c60c829d18e9059e2d180ba824b414428241078dee0492006c107001905960c8800c8033003400c817e824304840064163803205e4006415f8726003208ac1150019) (ReplayFast.packedGroup 5 0x8b409a8617000e01fc067807d00f202741324007800204d430b822d005a001c0d680d7007a099c19880010b4a002c02a833b02aa005c0d18029001a02fc0b18066800f000409a86170c3208b400580550676055400b8013055e001c031814503460b6c19880be800f001c61e4013800204d430b822d0016015419d8155002e099413381e5066202fc0d1400b8676000406c862702aa005c009811301ae002c11685a500361734022886d10ea25b443e8041138e01bc0d8817280370004009811301ae0374005822d026a185c01e85a5003600745ed8c0d166e301c006809506fe00c4029818500a22f8c3ec88130ede03f41fe401d8026035c06e80010226002c09a8617003608b401e85a5003a31d46358b4918ca018c006803b105602440ae809f18c61e3402c88130e2e11b41fe401d8002004c08980d701ba002c11681350c2e00f430c85a502aa005c047801d0f1a1e244098e6900a2356c5be8d55028a0034029837f07fa0cc464f8081122609f200ec08f0ab2027c01d8b8c803735646378c11172202846d2400b8c3a08a402480ed001631bc608801b1a29004e0008155002e368403180130c3a01240768d9880271c1458980d9092608b401685a51b1e003400e8ca3057a1c2c6cf40018002124c0aa80170676002411b8063005a004c02a80bd018e00a40d1804b01ae037403b802700d200bc18e8c7a804f30b4614874505b6018461140138e0a08cc04d8237005a009c06b80dd00262b9460680330e26167c1668c170ac21c2c0438be28067303459b80351822032c60a874504a2302c5ff81a3009a06ca009c069171a31ac02985590f1a1e0c4738d750e3a36440ea80cb1a7a09446ca40018002055400b833b046e004c014c05500ae068c0ce80be80270cec0008155002e366c60980d701ba31c45c9808f00a615643c4878f0f2a18ac197801300f602c200bc02900662b1a004c009002d004e02380128087010c00b4083822a004a040c161002501ee0a6801280ef042400b4075822e005a039c083002d01c607c801680df2194009406d9efa005a035c707002d01a6209801680cb0e2c00b405f87f2005a02ec523002d016e290801680af0d74009405581c6004a026c333002500fe19b80128073105400b4033814e005a015c0a3002d00a6037801680430b84010802b002e028c11b822d0c3a000c08f80ed0b0600a46978c390a4e030c645402b8926030c07380e500f201f404b4021805a00840b6814e8053005c00980a301c601ac6cc4021802e00a40158020805300cc2d28493001a032426680288067005c15f80a4804f00cc607401385c2004c0798221002e))) (q (q (ReplayFast.packedGroup 3 0x8419d80010056002400180730c9a002c03d80831341002e0d8811a80070cec00189c3007e292a004c021067600040af802b0e060d5400489c313e601ec13d80c5060635da004c70300b60004500884512da0cec03980710c9a04c408284b10029001e000802b001e00dc01180df0925000616780008007005c0408ac680030b84000800700060702003c0010719000e000800304520014004806305b6095c0754003800208dc30e80ed000a01fc00f400182aa005c000833b0016001c30e8229000603b405d85830b46003415780cf035900360c780550676013c06e801100ae02fc104824d010a37f2003c00101b2) (ReplayFast.packedGroup 2 0x39c44228acd1dfe050c03582e10049000e000800300320cec08381188007068c000802100062b1c1d6805f067604644e3802b00de1ecc3da87b709622094781882d159a01b402e806500ea032c01c40038042016c0008a01108a04bc19d815f0056000c13681a300f6020c4e1898f1342017c1aa810a8007)) (q (ReplayFast.packedGroup 1 0x7a000c2e10346124c001805b00022804424833b02be00ac03d8083131e2684021854280070cec00089c702320444001806f0f661ed44b684b10bc2) (ReplayFast.packedGroup 0 0x10a52003c0a8800705c2124c00280890a761cdc0cf821301da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26187 : (runProg 6 (evenMask 217) (s26187,get4 s26187 0) p26187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h62 h64 h70 h78 h87 h90 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,(R (R (R Z5452 u22 22) u62 62) u126 126),Z1034,Z1034⟩,⟨(R u109 Z1924 109),(R (R Z6950 u70 70) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2675,Z7808,Z2675,Z2675⟩⟩,⟨⟨(R Z188 u76 76),Z3858,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1231 87),Z5763,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2094,(R (R Z7144 u64 64) u94 94),Z2094,Z2094⟩,Z2853⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4616 u62 62) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1446,Z6402,Z1446,Z1446⟩,⟨(R u45 Z2301 45),Z7404,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6811,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7656 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5501 u22 22) u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1991 u70 70),(R (R (R Z7000 u28 28) u64 64) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2719 113),Z7843,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4032 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1254,Z5792,Z1254,Z1254⟩,⟨Z2155,Z7222,Z2155,Z2155⟩,Z2877⟩,⟨⟨(R u107 Z558 107),(R (R Z4724 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1510,(R Z6558 u28 28),Z1510,Z1510⟩,⟨(R u45 Z2331 45),(R Z7456 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3098⟩,⟨⟨Z922,(R (R Z5256 u62 62) u126 126),Z922,Z922⟩,⟨Z1778,(R Z6842 u28 28),Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R Z7677 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1179 87),Z5677,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2048 u111 111),(R Z7031 u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u87 Z334 87),Z4300,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1348 90),(R (R Z5833 u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2224 43),(R Z7338 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2893⟩,⟨⟨(R u109 Z659 109),(R (R Z4805 u8 8) u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1603 87),(R Z6728 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2478,Z7507,Z2478,Z2478⟩,(R u127 Z3242 127)⟩,⟨⟨(R u87 Z979 87),Z5294,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,(R Z6868 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1195 87),(R (R Z5715 u62 62) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2077,Z7079,Z2077,Z2077⟩,(R u127 Z2821 127)⟩,⟨⟨Z399,(R (R Z4506 u62 62) u126 126),Z399,Z399⟩,⟨Z1389,Z6006,Z1389,Z1389⟩,⟨(R u43 Z2245 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2986⟩,⟨⟨(R Z772 u111 111),(R Z4864 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6779,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7601 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3309⟩,⟨⟨Z1017,Z5386,Z1017,Z1017⟩,⟨Z1877,(R Z6902 u70 70),Z1877,Z1877⟩,⟨Z2654,(R Z7782 u94 94),Z2654,Z2654⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1038,(R Z5473 u22 22),Z1038,Z1038⟩,⟨Z1943,(R Z6966 u70 70),Z1943,Z1943⟩,⟨Z2679,(R Z7822 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R Z192 u76 76),Z3862,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1235 87),Z5769,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2098,(R Z7157 u64 64),Z2098,Z2098⟩,(R Z2862 u64 64)⟩,⟨⟨(R u78 Z503 78),(R (R Z4644 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1454 90),Z6430,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2315 109),Z7423,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5198,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R Z6820 u94 94),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z7663,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5657,Z1128,Z1128⟩,⟨(R Z1995 u70 70),(R (R Z7004 u70 70) u94 94),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2737,(R Z7850 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z4041 u8 8) u62 62) u126 126),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1281 90),Z5804,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,Z7280,Z2178,Z2178⟩,Z2881⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4779 u8 8),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R Z1516 u94 94),(R (R Z6597 u64 64) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7463,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3102⟩,⟨⟨Z932,Z5268,Z932,Z932⟩,⟨Z1782,(R Z6846 u28 28),Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7682,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1183 87),Z5687,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2052,Z7041,Z2052,Z2052⟩,(R Z2785 u126 126)⟩,⟨⟨(R u87 Z343 87),(R (R Z4308 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5850 u62 62) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2229 107),(R Z7347 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z710 78),(R Z4844 u8 8),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z6736,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R Z2482 u111 111),(R Z7535 u94 94),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨Z989,Z5307,Z989,Z989⟩,⟨Z1850,Z6872,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1199 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,Z7105,Z2082,Z2082⟩,(R u127 (R u87 Z2828 87) 127)⟩,⟨⟨(R Z403 u70 70),Z4516,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1393,(R (R Z6098 u64 64) u70 70),Z1393,Z1393⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7383 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z776 u111 111),(R Z4872 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1658,Z6786,Z1658,Z1658⟩,⟨(R u113 Z2509 113),Z7613,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3318⟩,⟨⟨Z1022,Z5393,Z1022,Z1022⟩,⟨Z1882,(R (R Z6920 u16 16) u70 70),Z1882,Z1882⟩,⟨Z2662,(R (R Z7786 u64 64) u94 94),Z2662,Z2662⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5479 u22 22) u62 62) u126 126),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1959,(R Z6977 u70 70),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R Z7831 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1240,Z5776,Z1240,Z1240⟩,⟨Z2102,Z7164,Z2102,Z2102⟩,Z2869⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4700,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1468,(R Z6454 u28 28),Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z7427,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3087⟩,⟨⟨Z883,(R (R (R Z5220 u22 22) u62 62) u126 126),Z883,Z883⟩,⟨Z1755,Z6824,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z7668,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u70 70),Z5663,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2017,(R Z7010 u70 70),Z2017,Z2017⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4189,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u90 Z1290 90),(R (R Z5812 u62 62) u126 126),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2204,(R Z7301 u16 16),Z2204,Z2204⟩,Z2885⟩,⟨⟨Z618,(R Z4788 u8 8),Z618,Z618⟩,⟨Z1572,(R Z6698 u64 64),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7475,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z959 u23 23),Z5272,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1802 43),(R Z6851 u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2577 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u87 Z1187 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,(R Z7061 u16 16),Z2060,Z2060⟩,(R Z2810 u23 23)⟩,⟨⟨Z385,(R (R (R Z4363 u22 22) u62 62) u126 126),Z385,Z385⟩,⟨Z1360,(R (R Z5858 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R (R Z7355 u16 16) u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2960⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R Z4850 u8 8),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z6747 u64 64),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R Z2486 u111 111),(R Z7556 u64 64),(R Z2486 u111 111),(R Z2486 u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z995,(R (R Z5361 u62 62) u126 126),Z995,Z995⟩,⟨Z1859,Z6878,Z1859,Z1859⟩,⟨Z2645,(R (R Z7765 u28 28) u64 64),Z2645,Z2645⟩,Z3505⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3829,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z5750 u62 62) u126 126),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2086,Z7114,Z2086,Z2086⟩,Z2840⟩,⟨⟨(R u65 Z434 65),(R (R Z4547 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z6242 u16 16),Z1409,Z1409⟩,⟨(R u107 Z2269 107),(R (R Z7387 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3015 43)⟩,⟨⟨Z811,(R Z4879 u8 8),Z811,Z811⟩,⟨(R Z1672 u94 94),(R Z6792 u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2513 113),Z7637,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩,⟨⟨Z1026,Z5399,Z1026,Z1026⟩,⟨Z1886,(R Z6932 u70 70),Z1886,Z1886⟩,⟨Z2667,(R Z7791 u94 94),Z2667,Z2667⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5486 u22 22) u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1975,(R (R Z6981 u64 64) u70 70),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R Z7836 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3991 u8 8) u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1244,(R (R Z5781 u62 62) u126 126),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7182 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2873⟩,⟨⟨(R u107 Z551 107),(R (R Z4704 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1473,(R Z6542 u28 28),Z1473,Z1473⟩,⟨(R u109 Z2327 109),Z7432,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3093⟩,⟨⟨(R Z906 u22 22),Z5250,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1770,Z6833,Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z7673,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1175 87),Z5669,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2043 u111 111),(R Z7022 u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2772⟩,⟨⟨Z330,(R (R Z4246 u62 62) u126 126),Z330,Z330⟩,⟨(R u90 Z1337 90),(R (R Z5821 u62 62) u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2216 43),(R Z7326 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2889⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4794 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1584,(R (R Z6721 u28 28) u70 70),Z1584,Z1584⟩,⟨(R Z2456 u64 64),(R Z7502 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u87 Z968 87),(R (R Z5283 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1827 107),Z6857,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2590 49),(R (R Z7736 u28 28) u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1191 87),(R (R Z5705 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2072 u8 8),Z7068,(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u127 Z2815 127)⟩,⟨⟨Z389,Z4478,Z389,Z389⟩,⟨(R Z1383 u28 28),(R (R Z5869 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7366 u16 16) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R Z746 u16 16),(R Z4855 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R Z6769 u16 16) u28 28),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u49 Z2495 49),Z7573,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z1002,Z5377,Z1002,Z1002⟩,⟨Z1869,(R Z6887 u70 70),Z1869,Z1869⟩,⟨Z2650,(R Z7776 u94 94),Z2650,Z2650⟩,Z3521⟩⟩,⟨⟨⟨Z174,Z3843,Z174,Z174⟩,⟨(R (R Z1226 u8 8) u23 23),Z5756,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2090,(R Z7130 u28 28),Z2090,Z2090⟩,Z2846⟩,⟨⟨Z455,Z4574,Z455,Z455⟩,⟨(R u90 Z1440 90),Z6298,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2274 107),(R Z7392 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z818 78),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1676,Z6801,Z1676,Z1676⟩,⟨(R u113 Z2517 113),(R Z7647 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3326⟩,⟨⟨Z1030,(R (R Z5410 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u45 Z1892 45),(R Z6941 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R (R Z7796 u64 64) u94 94),Z2671,Z2671⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1035,(R Z5459 u22 22),Z1035,Z1035⟩,⟨(R u109 Z1925 109),(R Z6951 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2676,Z7809,Z2676,Z2676⟩⟩,⟨⟨(R Z189 u76 76),Z3859,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1232 87),Z5765,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2095,Z7147,Z2095,Z2095⟩,Z2856⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4632,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1448,(R Z6410 u28 28),Z1448,Z1448⟩,⟨(R u45 Z2308 45),Z7405,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4898 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R (R Z7659 u64 64) u94 94),Z2522,Z2522⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R (R (R Z5504 u22 22) u62 62) u126 126),Z1093,Z1093⟩,⟨(R Z1992 u70 70),(R (R Z7001 u70 70) u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2720 113),(R Z7845 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4036 u8 8),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1276 u26 26),Z5793,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,Z7232,Z2175,Z2175⟩,Z2878⟩,⟨⟨(R Z559 u76 76),(R Z4768 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1513 u94 94),(R Z6562 u28 28),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7457 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3099⟩,⟨⟨(R u90 Z924 90),Z5260,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1779,(R Z6843 u28 28),Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7678,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1180 87),(R (R Z5678 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2049,(R (R Z7033 u64 64) u70 70),Z2049,Z2049⟩,(R Z2782 u126 126)⟩,⟨⟨(R u87 Z336 87),Z4304,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1349 90),(R (R Z5835 u62 62) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2225 43),(R Z7339 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z663 109),(R (R Z4806 u8 8) u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1604,(R (R Z6730 u64 64) u70 70),Z1604,Z1604⟩,⟨Z2479,(R Z7511 u64 64),Z2479,Z2479⟩,(R u127 Z3244 127)⟩,⟨⟨(R u87 Z980 87),(R (R Z5296 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1843,Z6869,Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z7748 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1196 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2078,Z7083,Z2078,Z2078⟩,(R u127 (R u87 Z2822 87) 127)⟩,⟨⟨(R Z400 u70 70),(R (R Z4507 u62 62) u126 126),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1390,(R Z6050 u70 70),Z1390,Z1390⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7377 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R Z773 u111 111),(R (R (R Z4866 u8 8) u62 62) u126 126),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6781,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3310⟩,⟨⟨Z1018,Z5387,Z1018,Z1018⟩,⟨Z1878,(R Z6905 u70 70),Z1878,Z1878⟩,⟨Z2659,(R Z7783 u94 94),Z2659,Z2659⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1040,(R Z5474 u22 22),Z1040,Z1040⟩,⟨Z1950,(R Z6974 u70 70),Z1950,Z1950⟩,⟨Z2680,Z7825,Z2680,Z2680⟩⟩,⟨⟨(R Z193 u76 76),Z3863,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1236 87),Z5770,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2099,Z7158,Z2099,Z2099⟩,(R Z2866 u64 64)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4668 u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1464 u76 76),Z6434,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2316 109),(R Z7424 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5200,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z6821,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z7664,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,Z5658,Z1134,Z1134⟩,⟨Z1996,(R (R Z7005 u70 70) u94 94),Z1996,Z1996⟩,(R (R Z2756 u22 22) u62 62)⟩,⟨⟨Z300,(R (R (R Z4042 u8 8) u62 62) u126 126),Z300,Z300⟩,⟨(R u90 Z1283 90),(R (R Z5805 u62 62) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,(R Z7293 u16 16),Z2201,Z2201⟩,Z2882⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4780 u8 8),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R Z1517 u94 94),(R (R Z6598 u64 64) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2360 109),Z7468,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3103⟩,⟨⟨Z936,Z5269,Z936,Z936⟩,⟨Z1784,(R (R Z6847 u28 28) u64 64),Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z7684 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1184 87),(R (R Z5691 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,Z7047,Z2054,Z2054⟩,(R Z2786 u126 126)⟩,⟨⟨(R u87 Z345 87),(R Z4355 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5854,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2942⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z4846 u8 8),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u127 Z1608 127),(R Z6738 u28 28),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R Z2483 u111 111),(R (R Z7538 u64 64) u94 94),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z990,(R (R Z5308 u62 62) u126 126),Z990,Z990⟩,⟨Z1853,(R Z6873 u64 64),Z1853,Z1853⟩,⟨Z2626,(R Z7755 u28 28),Z2626,Z2626⟩,Z3500⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,⟨(R u87 Z1200 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2083,Z7111,Z2083,Z2083⟩,(R u127 Z2830 127)⟩,⟨⟨(R Z405 u70 70),Z4522,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨(R u43 Z2250 43),(R Z7384 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2999⟩,⟨⟨(R u78 Z805 78),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1668,Z6787,Z1668,Z1668⟩,⟨(R u113 Z2510 113),Z7618,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3319⟩,⟨⟨Z1023,Z5394,Z1023,Z1023⟩,⟨Z1883,(R (R Z6926 u16 16) u70 70),Z1883,Z1883⟩,⟨Z2663,(R Z7787 u94 94),Z2663,Z2663⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5481 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1962,(R Z6978 u70 70),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7832 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1241,(R (R Z5777 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7166 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2870⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4701 u62 62) u126 126),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1470,Z6470,Z1470,Z1470⟩,⟨(R u109 Z2324 109),Z7428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3089⟩,⟨⟨Z899,Z5247,Z899,Z899⟩,⟨Z1756,Z6825,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z7669,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5664,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2018,(R Z7011 u70 70),Z2018,Z2018⟩,(R (R Z2760 u22 22) u62 62)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4191,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1306,(R (R Z5814 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2205,(R Z7304 u16 16),Z2205,Z2205⟩,Z2886⟩,⟨⟨(R u45 Z631 45),(R Z4789 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1573,(R Z6713 u70 70),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7476,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z960,(R (R Z5275 u62 62) u126 126),Z960,Z960⟩,⟨(R u107 Z1815 107),(R Z6852 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),(R Z7711 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1188 87),Z5699,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,(R Z7062 u16 16),Z2061,Z2061⟩,(R (R Z2811 u23 23) u63 63)⟩,⟨⟨Z386,(R (R (R Z4364 u22 22) u62 62) u126 126),Z386,Z386⟩,⟨Z1371,(R (R Z5860 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2238 107),(R (R Z7356 u16 16) u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4852 u8 8),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u87 Z1615 87),(R Z6754 u28 28),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2490 49),(R Z7563 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z996,Z5363,Z996,Z996⟩,⟨Z1862,(R Z6880 u64 64),Z1862,Z1862⟩,⟨Z2646,(R (R Z7767 u28 28) u64 64),Z2646,Z2646⟩,Z3506⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3830,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5753,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2087,Z7116,Z2087,Z2087⟩,Z2841⟩,⟨⟨(R u65 Z437 65),(R (R Z4548 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R Z6269 u16 16),Z1410,Z1410⟩,⟨(R u107 Z2270 107),(R Z7388 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3019 43)⟩,⟨⟨Z812,(R (R (R Z4881 u8 8) u62 62) u126 126),Z812,Z812⟩,⟨(R Z1673 u94 94),Z6794,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z7643 u28 28) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3323⟩,⟨⟨Z1027,(R (R Z5401 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1887,(R Z6934 u70 70),Z1887,Z1887⟩,⟨Z2668,(R Z7792 u94 94),Z2668,Z2668⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),(R Z5489 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1981,(R (R Z6994 u28 28) u70 70),Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z7837,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3992 u8 8) u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1245,(R (R Z5784 u62 62) u126 126),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7190,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2874⟩,⟨⟨(R u107 Z554 107),(R (R Z4713 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,(R Z6546 u28 28),Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7433 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3095⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5252,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1772,(R (R Z6839 u28 28) u94 94),Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z7674,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1176 87),(R (R Z5670 u62 62) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2044 u111 111),(R Z7024 u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2773⟩,⟨⟨Z331,(R (R Z4248 u62 62) u126 126),Z331,Z331⟩,⟨(R u90 Z1341 90),(R (R Z5826 u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2217 43),(R (R Z7333 u16 16) u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2890⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4795 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1599,(R (R Z6722 u70 70) u94 94),Z1599,Z1599⟩,⟨(R Z2457 u16 16),Z7504,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u127 Z3238 127)⟩,⟨⟨(R u87 Z969 87),Z5289,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1828 107),Z6858,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),(R (R Z7737 u28 28) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1192 87),Z5708,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2074 u8 8),Z7070,(R Z2074 u8 8),(R Z2074 u8 8)⟩,(R u127 Z2818 127)⟩,⟨⟨Z396,Z4494,Z396,Z396⟩,⟨(R Z1384 u28 28),Z5903,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2242,Z2242⟩,Z2975⟩,⟨⟨(R Z747 u16 16),(R Z4856 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R Z6773 u16 16),Z1625,Z1625⟩,⟨(R u49 Z2496 49),(R Z7577 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z1005,Z5378,Z1005,Z1005⟩,⟨Z1873,(R Z6889 u70 70),Z1873,Z1873⟩,⟨Z2651,(R Z7777 u94 94),Z2651,Z2651⟩,Z3522⟩⟩,⟨⟨⟨Z179,Z3847,Z179,Z179⟩,⟨(R u87 Z1228 87),Z5757,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2091,(R Z7138 u94 94),Z2091,Z2091⟩,Z2847⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R u90 Z1441 90),Z6302,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2276 107),Z7399,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1677 u94 94),(R Z6805 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z7651 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨Z1031,(R (R Z5413 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u45 Z1904 45),(R Z6942 u70 70),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2672,Z7797,Z2672,Z2672⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1036,(R (R (R Z5462 u22 22) u62 62) u126 126),Z1036,Z1036⟩,⟨(R u109 Z1931 109),(R Z6955 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,Z7812,Z2677,Z2677⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨(R u87 Z1233 87),(R (R Z5766 u62 62) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2096,Z7152,Z2096,Z2096⟩,Z2859⟩,⟨⟨(R u78 Z492 78),Z4636,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1450 90),Z6422,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2312 45),Z7406,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6813,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z7660,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R (R (R Z5506 u22 22) u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1993 u70 70),(R (R Z7002 u70 70) u94 94),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2726 113),(R Z7847 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R Z4038 u8 8),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1278 u26 26),(R (R Z5794 u62 62) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,(R Z7261 u94 94),Z2176,Z2176⟩,Z2879⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4773 u8 8),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1514 u94 94),(R (R Z6566 u28 28) u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z7460 u64 64) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3100⟩,⟨⟨(R u90 Z926 90),Z5262,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1780,(R Z6844 u28 28),Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7679,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1181 87),Z5684,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2050,(R (R Z7035 u64 64) u70 70),Z2050,Z2050⟩,Z2783⟩,⟨⟨(R u87 Z340 87),(R (R Z4306 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1353 90),Z5840,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2226 107),(R Z7340 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4811 u8 8) u22 22) u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u127 Z1605 127),Z6733,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2480,(R Z7526 u28 28),Z2480,Z2480⟩,(R u127 Z3246 127)⟩,⟨⟨(R u87 Z981 87),(R (R Z5301 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1847,Z6870,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7749 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1197 87),(R (R Z5730 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2079,Z7095,Z2079,Z2079⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z401 u70 70),(R (R Z4508 u62 62) u126 126),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1391,(R Z6054 u70 70),Z1391,Z1391⟩,⟨(R u43 Z2247 43),(R Z7378 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R Z774 u111 111),(R Z4868 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1656,(R Z6783 u28 28),Z1656,Z1656⟩,⟨(R u113 Z2507 113),(R Z7611 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3316 u126 126)⟩,⟨⟨Z1019,(R (R Z5388 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1879,(R Z6910 u70 70),Z1879,Z1879⟩,⟨Z2660,(R Z7784 u94 94),Z2660,Z2660⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,(R Z5476 u22 22),Z1041,Z1041⟩,⟨Z1955,(R Z6975 u70 70),Z1955,Z1955⟩,⟨Z2681,(R Z7826 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R u87 Z1237 87),(R (R Z5772 u62 62) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2100,Z7161,Z2100,Z2100⟩,Z2867⟩,⟨⟨(R u90 Z505 90),Z4676,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1466,Z6438,Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z7425 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5203,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z6822,Z1753,Z1753⟩,⟨(R u49 Z2527 49),(R Z7666 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R (R Z1142 u70 70) u94 94),Z5660,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2006,(R (R Z7006 u70 70) u94 94),Z2006,Z2006⟩,(R Z2757 u22 22)⟩,⟨⟨Z315,(R (R (R Z4043 u8 8) u62 62) u126 126),Z315,Z315⟩,⟨(R u90 Z1284 90),(R (R Z5809 u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2202,(R Z7295 u16 16),Z2202,Z2202⟩,Z2883⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4781 u8 8),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R Z6599 u64 64) u94 94),(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7471,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3104⟩,⟨⟨(R Z957 u23 23),Z5270,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),(R Z6849 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z7686 u64 64),Z2575,Z2575⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1185 87),Z5694,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2055,(R Z7053 u16 16),Z2055,Z2055⟩,Z2787⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4361 u22 22) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5855 u62 62) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2232 107),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2946⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u87 Z1609 87),Z6742,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2484 u111 111),Z7541,(R Z2484 u111 111),(R Z2484 u111 111)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z992,(R (R Z5310 u62 62) u126 126),Z992,Z992⟩,⟨Z1856,Z6875,Z1856,Z1856⟩,⟨Z2628,(R (R Z7758 u28 28) u64 64),Z2628,Z2628⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z1201,(R (R Z5745 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2084,Z7112,Z2084,Z2084⟩,(R u127 (R u87 Z2831 87) 127)⟩,⟨⟨Z406,(R (R Z4545 u62 62) u126 126),Z406,Z406⟩,⟨Z1407,(R Z6130 u28 28),Z1407,Z1407⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7385 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u78 Z806 78),(R Z4876 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1669,Z6788,Z1669,Z1669⟩,⟨(R u113 Z2511 113),(R Z7622 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3320⟩,⟨⟨Z1024,(R (R Z5395 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1884,(R (R Z6929 u16 16) u70 70),Z1884,Z1884⟩,⟨Z2664,(R Z7788 u94 94),Z2664,Z2664⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5483 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1964,(R Z6979 u70 70),Z1964,Z1964⟩,⟨(R u49 Z2699 49),Z7833,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1242,Z5779,Z1242,Z1242⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7167,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2871⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4702 u62 62) u126 126),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1471,(R Z6494 u28 28),Z1471,Z1471⟩,⟨(R u109 Z2325 109),Z7429,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3090⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5248,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1768,Z6826,Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z7670,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5666,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2022,(R Z7019 u70 70),Z2022,Z2022⟩,Z2764⟩,⟨⟨Z328,Z4236,Z328,Z328⟩,⟨(R u90 Z1335 90),Z5819,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2206,(R (R Z7306 u16 16) u64 64),Z2206,Z2206⟩,Z2887⟩,⟨⟨(R u45 Z633 45),(R Z4790 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R Z6716 u70 70),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7482 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z962 u23 23),Z5277,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z6855 u64 64) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z7718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1189 87),(R (R Z5700 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2063,(R Z7066 u16 16),Z2063,Z2063⟩,(R (R Z2812 u23 23) u63 63)⟩,⟨⟨Z387,Z4474,Z387,Z387⟩,⟨(R Z1381 u28 28),(R (R Z5864 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2239 107),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4853 u8 8),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z6758,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u49 Z2491 49),Z7571,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z999,Z5364,Z999,Z999⟩,⟨Z1863,(R (R Z6885 u16 16) u70 70),Z1863,Z1863⟩,⟨Z2647,(R Z7772 u94 94),Z2647,Z2647⟩,Z3517⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3831,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z5754,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2088,(R Z7117 u64 64),Z2088,Z2088⟩,Z2843⟩,⟨⟨(R u65 Z440 65),Z4566,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z6270 u16 16),Z1411,Z1411⟩,⟨(R u107 Z2271 107),(R Z7389 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z813,(R Z4884 u8 8),Z813,Z813⟩,⟨(R Z1674 u94 94),(R Z6796 u28 28),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2515 113),(R Z7645 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩,⟨⟨Z1028,Z5405,Z1028,Z1028⟩,⟨Z1888,(R Z6939 u70 70),Z1888,Z1888⟩,⟨Z2669,(R (R Z7793 u64 64) u94 94),Z2669,Z2669⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z5492 u22 22) u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1986,(R (R Z6995 u28 28) u70 70),Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7839 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4004 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1246,(R (R Z5786 u62 62) u126 126),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7195,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2875⟩,⟨⟨(R u107 Z556 107),(R (R Z4715 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1480,(R Z6550 u28 28),Z1480,Z1480⟩,⟨Z2329,(R Z7448 u28 28),Z2329,Z2329⟩,Z3096⟩,⟨⟨(R u90 Z920 90),Z5253,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1774,(R Z6840 u28 28),Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z7675,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1177 87),Z5672,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2046 u111 111),(R (R Z7026 u64 64) u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2776⟩,⟨⟨(R u87 Z332 87),Z4280,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1342 90),(R (R Z5830 u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),(R Z7336 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2891⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1600 87),(R Z6724 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7505,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u127 Z3239 127)⟩,⟨⟨Z970,(R (R Z5290 u62 62) u126 126),Z970,Z970⟩,⟨(R u107 Z1830 107),Z6860,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1193 87),Z5711,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2075 u8 8),Z7075,(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2819⟩,⟨⟨Z397,Z4496,Z397,Z397⟩,⟨(R Z1385 u28 28),Z5978,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),(R Z7371 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1627,(R Z6774 u16 16),Z1627,Z1627⟩,⟨(R u49 Z2497 49),(R Z7587 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z1008,(R (R Z5380 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1875,(R Z6895 u70 70),Z1875,Z1875⟩,⟨Z2652,(R Z7778 u94 94),Z2652,Z2652⟩,Z3524⟩⟩,⟨⟨⟨Z180,Z3848,Z180,Z180⟩,⟨(R u87 Z1229 87),Z5758,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2092,(R Z7140 u94 94),Z2092,Z2092⟩,Z2850⟩,⟨⟨(R u12 Z463 12),(R (R Z4582 u62 62) u126 126),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u90 Z1443 90),Z6350,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R Z2294 u76 76),(R Z7401 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z823,(R Z4894 u8 8),Z823,Z823⟩,⟨Z1678,Z6806,Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R Z7654 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩,⟨⟨Z1032,(R (R Z5415 u62 62) u126 126),Z1032,Z1032⟩,⟨(R u45 Z1905 45),(R Z6943 u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2673,Z7798,Z2673,Z2673⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1037,Z1037⟩,⟨Z1939,(R Z6959 u70 70),Z1939,Z1939⟩,⟨Z2678,Z7820,Z2678,Z2678⟩⟩,⟨⟨(R Z191 u76 76),Z3861,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1234 87),Z5768,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2097,Z7155,Z2097,Z2097⟩,(R Z2861 u64 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4642 u62 62) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1452 90),Z6426,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2314 109),(R Z7410 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4901 u8 8) u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6819 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z7662,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z5655,Z1125,Z1125⟩,⟨(R Z1994 u70 70),(R (R Z7003 u70 70) u94 94),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2734,(R Z7848 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4040 u8 8),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1279 u26 26),Z5798,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,(R (R Z7264 u64 64) u94 94),Z2177,Z2177⟩,Z2880⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4775 u8 8),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1515 u94 94),(R Z6586 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2357 109),Z7462,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3101⟩,⟨⟨(R u90 Z927 90),(R (R Z5266 u62 62) u126 126),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1781,(R Z6845 u28 28),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z7681 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1182 87),(R (R Z5685 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2051,Z7040,Z2051,Z2051⟩,(R Z2784 u126 126)⟩,⟨⟨(R u87 Z342 87),(R (R Z4307 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5845 u62 62) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z698 78),(R Z4838 u8 8),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1606 87),Z6734,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2481,(R (R Z7530 u28 28) u64 64),Z2481,Z2481⟩,(R u127 Z3252 127)⟩,⟨⟨Z986,(R (R Z5305 u62 62) u126 126),Z986,Z986⟩,⟨Z1849,Z6871,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z7750 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1198 87),Z5734,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2081,Z7100,Z2081,Z2081⟩,(R u127 Z2827 127)⟩,⟨⟨(R Z402 u70 70),Z4514,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1392,(R (R Z6062 u28 28) u70 70),Z1392,Z1392⟩,⟨(R u43 Z2248 43),(R (R Z7382 u16 16) u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R Z775 u111 111),(R Z4869 u8 8),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1657,(R Z6784 u94 94),Z1657,Z1657⟩,⟨(R u113 Z2508 113),Z7612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩,⟨⟨Z1020,Z5392,Z1020,Z1020⟩,⟨Z1880,(R (R Z6917 u16 16) u70 70),Z1880,Z1880⟩,⟨Z2661,(R Z7785 u94 94),Z2661,Z2661⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R Z5477 u22 22),Z1042,Z1042⟩,⟨Z1956,(R Z6976 u70 70),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z7829 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1239,Z5775,Z1239,Z1239⟩,⟨Z2101,(R Z7162 u64 64),Z2101,Z2101⟩,Z2868⟩,⟨⟨Z512,(R (R Z4688 u62 62) u126 126),Z512,Z512⟩,⟨Z1467,(R Z6446 u64 64),Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z7426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3083⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5206 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z6823,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7667,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u94 94),(R (R Z5661 u62 62) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2009,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2009,Z2009⟩,(R (R Z2758 u22 22) u62 62)⟩,⟨⟨Z318,(R (R (R Z4044 u8 8) u62 62) u126 126),Z318,Z318⟩,⟨(R u90 Z1287 90),Z5811,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2203,(R Z7300 u16 16),Z2203,Z2203⟩,Z2884⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z4782 u8 8) u62 62) u126 126),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62),(R Z6650 u64 64),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7474,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3105⟩,⟨⟨(R Z958 u23 23),Z5271,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1801 43),(R Z6850 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2576 49),(R Z7701 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3439⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3764,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1186 87),Z5695,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2057,(R Z7056 u16 16),Z2057,Z2057⟩,(R (R Z2809 u23 23) u63 63)⟩,⟨⟨Z384,(R (R (R Z4362 u22 22) u62 62) u126 126),Z384,Z384⟩,⟨(R (R u90 Z1359 90) u94 94),Z5857,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z7354 u16 16) u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2949⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4849 u8 8),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u127 Z1611 127),Z6745,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R Z2485 u111 111),Z7552,(R Z2485 u111 111),(R Z2485 u111 111)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z993,(R (R (R Z5325 u22 22) u62 62) u126 126),Z993,Z993⟩,⟨Z1858,(R Z6877 u64 64),Z1858,Z1858⟩,⟨Z2639,(R (R Z7762 u28 28) u64 64),Z2639,Z2639⟩,Z3503⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3828,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1219,(R (R Z5748 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2085,Z7113,Z2085,Z2085⟩,(R u127 (R u87 Z2833 87) 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4546 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z6182,Z1408,Z1408⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7386 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z807 78),(R Z4878 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1670,Z6790,Z1670,Z1670⟩,⟨(R u113 Z2512 113),Z7625,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩,⟨⟨Z1025,Z5398,Z1025,Z1025⟩,⟨Z1885,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1885,Z1885⟩,⟨Z2665,(R (R Z7790 u64 64) u94 94),Z2665,Z2665⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1067 u22 22),(R Z5484 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1972,(R Z6980 u70 70),Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z7834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3988 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1243,Z5780,Z1243,Z1243⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2872⟩,⟨⟨(R u43 Z531 43),(R (R Z4703 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1472,(R (R Z6534 u28 28) u94 94),Z1472,Z1472⟩,⟨(R u109 Z2326 109),Z7431,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3091⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5249,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1769,(R Z6828 u64 64),Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z7672 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5668,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2032,(R (R Z7021 u64 64) u70 70),Z2032,Z2032⟩,Z2770⟩,⟨⟨(R u87 Z329 87),Z4244,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1336 90),Z5820,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2214 43),(R Z7314 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2888⟩,⟨⟨(R u45 Z634 45),(R Z4792 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R Z6719 u70 70),Z1578,Z1578⟩,⟨Z2435,Z7483,Z2435,Z2435⟩,(R u109 Z3150 109)⟩,⟨⟨(R u87 Z967 87),Z5282,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1819 107),Z6856,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z7722 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),(R (R Z5703 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R (R Z7067 u16 16) u64 64),Z2066,Z2066⟩,(R (R Z2813 u23 23) u63 63)⟩,⟨⟨Z388,Z4476,Z388,Z388⟩,⟨(R Z1382 u28 28),(R (R Z5866 u62 62) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2240 107),(R (R Z7364 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z724,(R Z4854 u8 8),Z724,Z724⟩,⟨(R u127 Z1617 127),(R Z6767 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2492 49),Z7572,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z1001,(R (R Z5371 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1866,(R Z6886 u70 70),Z1866,Z1866⟩,⟨Z2648,(R (R Z7775 u64 64) u94 94),Z2648,Z2648⟩,Z3519⟩⟩,⟨⟨⟨Z173,Z3842,Z173,Z173⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z5755,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2089,Z7122,Z2089,Z2089⟩,Z2844⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z6289 u16 16) u64 64),Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u78 Z817 78),(R Z4885 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R Z1675 u94 94),Z6800,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2516 113),(R Z7646 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3325⟩,⟨⟨Z1029,Z5409,Z1029,Z1029⟩,⟨Z1889,(R Z6940 u70 70),Z1889,Z1889⟩,⟨Z2670,(R (R Z7795 u64 64) u94 94),Z2670,Z2670⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),(R (R (R Z5497 u22 22) u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1990,(R (R Z6997 u28 28) u70 70),Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z7841 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4020 u8 8),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1247,Z5789,Z1247,Z1247⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7215,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2876⟩,⟨⟨(R u107 Z557 107),(R (R Z4716 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,(R Z6554 u28 28),Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R (R Z7452 u28 28) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3097⟩,⟨⟨Z921,Z5255,Z921,Z921⟩,⟨Z1775,(R Z6841 u28 28),Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1178 87),Z5674,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2047 u111 111),(R (R Z7030 u64 64) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2779⟩,⟨⟨Z333,Z4296,Z333,Z333⟩,⟨(R u90 Z1347 90),Z5832,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2223 43),(R Z7337 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2892⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4804 u8 8) u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 Z1602 127),(R Z6725 u70 70),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7506,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u127 Z3241 127)⟩,⟨⟨Z971,Z5293,Z971,Z971⟩,⟨Z1833,Z6863,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z7742 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1194 87),Z5713,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2076,Z7076,Z2076,Z2076⟩,(R u87 Z2820 87)⟩,⟨⟨Z398,(R (R Z4505 u62 62) u126 126),Z398,Z398⟩,⟨Z1388,(R Z5990 u28 28),Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R Z7372 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u90 Z2982 90)⟩,⟨⟨Z756,(R Z4859 u8 8),Z756,Z756⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6778 u16 16) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z7596 u28 28) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3307⟩,⟨⟨Z1016,Z5382,Z1016,Z1016⟩,⟨Z1876,(R Z6898 u70 70),Z1876,Z1876⟩,⟨Z2653,(R (R Z7781 u64 64) u94 94),Z2653,Z2653⟩,Z3525⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨(R u87 Z1230 87),(R (R Z5759 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,(R Z7141 u94 94),Z2093,Z2093⟩,Z2852⟩,⟨⟨(R u12 Z474 12),(R (R Z4584 u62 62) u126 126),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1444,(R Z6362 u28 28),Z1444,Z1444⟩,⟨(R u45 Z2298 45),Z7403,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z828 u76 76),(R Z4895 u8 8),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6808 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z7655 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3351⟩,⟨⟨Z1033,(R Z5449 u22 22),Z1033,Z1033⟩,⟨(R u109 Z1918 109),(R Z6947 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2674,Z7803,Z2674,Z2674⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26187 ok26187)
