import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s25836 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107214597963792) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 954849988058710046) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117540287063797563540) (lf 6936768480020026228744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 107763951239216) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 16644595832) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 11543150636) (lf 62125695672337) (lf 62125695672337)) (node (lf 2056395) (lf 6936777489418304241676) (lf 2056395) (lf 2056395)) (lf 68727732084845)) (node (node (lf 3557007381) (lf 1144014369366392848) (lf 3557007381) (lf 3557007381)) (node (lf 1564861) (lf 1008916274136809524) (lf 1564861) (lf 1564861)) (node (lf 15906709733) (lf 104463537258516) (lf 15906709733) (lf 15906709733)) (lf 3473689)) (node (node (lf 1400995) (lf 123151745187868) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 138554572243056) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 8707655926492527198244) (lf 68727060930605) (lf 68727060930605)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 123158389325852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 123155906297886) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777863) (lf 6936615359831718608908) (lf 1777863) (lf 1777863)) (node (lf 139104933028069) (lf 127555966140476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217707533) (lf 1135039060579942512) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834789) (lf 9371765739143089799212) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980386013) (lf 130851279847436) (lf 16980386013) (lf 16980386013)) (lf 1139548161054572732)) (node (node (lf 450583) (lf 1117009263874179088) (lf 450583) (lf 450583)) (node (lf 46734412161093) (lf 1135030259721961524) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 846768000148668454) (lf 16040911047) (lf 16040911047)) (lf 3178789)) (node (node (lf 88859811120682653817520134) (lf 15033171996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906480325) (lf 122606285062156) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 107763145932836) (lf 139104127590605) (lf 139104127590605)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 9298239963929923944478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288969) (lf 855771899526365196) (lf 6510288969) (lf 6510288969)) (lf 8523800631)) (node (node (lf 2080514063) (lf 774706000279355408) (lf 2080514063) (lf 2080514063)) (node (lf 12819292339) (lf 9298077842039919706156) (lf 12819292339) (lf 12819292339)) (node (lf 193520556818524) (lf 792721505279934484) (lf 193520556818524) (lf 193520556818524)) (lf 3162371)) (node (node (lf 10404098780955983101962) (lf 1080950779503951900) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15503794375) (lf 8855392018564662329398) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 1098975076840013872) (lf 136905372803303) (lf 136905372803303)) (lf 3424567)) (node (node (lf 57727649128457) (lf 1135020364117164060) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 14161510460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834702) (lf 8707655929791062081578) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342701))) (node (node (node (lf 1140924423) (lf 136352529055796) (lf 1140924423) (lf 1140924423)) (node (lf 4228210703) (lf 113260972589096) (lf 4228210703) (lf 4228210703)) (node (lf 778267) (lf 6494019602851450667020) (lf 778267) (lf 778267)) (lf 16712130793)) (node (node (lf 1225005488064806924) (lf 1116987273641295888) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 68723570810925) (lf 1008906378532012084) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 6494019607249497178132) (lf 1990891) (lf 1990891)) (lf 3522827)) (node (node (lf 10551960982613777367054) (lf 819749693805658140) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147913) (lf 116562057658446) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 6494001601647080685604) (lf 8255283307) (lf 8255283307)) (lf 3424585)) (node (node (lf 128104447385737) (lf 9297915704756752678942) (lf 128104447385737) (lf 128104447385737)) (node (lf 131956429390024) (lf 765699906710355976) (lf 131956429390024) (lf 131956429390024)) (node (lf 62129856913457) (lf 9003074050948594499626) (lf 62129856913457) (lf 62129856913457)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 138551552344080) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 1144001175226843166) (lf 33538124898317) (lf 33538124898317)) (node (lf 778329) (lf 96766150443016) (lf 778329) (lf 778329)) (node (lf 9224480056519836713138) (lf 129754184122416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80396297311661228071944203) (lf 17047249022) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 132503030833321) (lf 954857684640104492) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510321749) (lf 7231970430594467725324) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675347548)) (node (node (lf 46732801187861) (lf 15033171984) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243169) (lf 1144024264971190324) (lf 12819243169) (lf 12819243169)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 88253503491431971867082756) (lf 139646432870428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928551710789) (lf 139654889193596) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 7010564478907416199204) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 139648580960286) (lf 103915460059301) (lf 103915460059301)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (node (lf 9298276040563618513108) (lf 134153036005436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 81000834017446539126980612) (lf 92361661317136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 123156845821996) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 792721504877281294) (lf 794719) (lf 794719)) (lf 2089087)) (node (node (lf 12282224791) (lf 1144037459110920208) (lf 12282224791) (lf 12282224791)) (node (lf 117111747322053) (lf 1144050653250650164) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 846770199171924010) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245)) (node (node (lf 8486322021408760414342) (lf 17046683676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 122606956314666) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 6936768496512700645414) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260771))) (node (node (node (lf 13221798021) (lf 1144021519279570988) (lf 13221798021) (lf 13221798021)) (node (lf 4228259883) (lf 94569274638376) (lf 4228259883) (lf 4228259883)) (node (lf 729161) (lf 1071944681640542220) (lf 729161) (lf 729161)) (lf 16712130743)) (node (node (lf 81605370651179753903570950) (lf 1116979577059786768) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12282290327) (lf 9371873825534146887724) (lf 12282290327) (lf 12282290327)) (node (lf 843877) (lf 1062937482922655764) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 33537051025429) (lf 92362466721820) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259987013) (lf 9298276005921082507318) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 11946688562) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 92919941079177) (lf 1144030862041055260) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101190345) (lf 720652915320127496) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735759) (lf 8707664936990316838954) (lf 140203907735759) (lf 140203907735759)) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 1135014320695902262) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600039) (lf 136350717116456) (lf 7449600039) (lf 7449600039)) (node (lf 1007691) (lf 7231889365801174908940) (lf 1007691) (lf 1007691)) (lf 1121531563521933528)) (node (node (lf 1812111379) (lf 426000) (lf 1812111379) (lf 1812111379)) (node (lf 16980091053) (lf 1144014369366392884) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 6936768486617095995412) (lf 1990819) (lf 1990819)) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 927836086473162780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091)) (lf 3391821)) (node (node (lf 1400875) (lf 7379472335485979164702) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 8707664940288851722288) (lf 132507192107241) (lf 132507192107241)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 13086654492) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 7822239229252087496734) (lf 26941055082509) (lf 26941055082509)) (node (lf 680007) (lf 103363220307976) (lf 680007) (lf 680007)) (node (lf 68727597867109) (lf 129754318340146) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624254603) (lf 1008918479804039244) (lf 13624254603) (lf 13624254603)) (node (lf 63225610002451) (lf 1135001672419278892) (lf 63225610002451) (lf 63225610002451)) (node (lf 6241820749) (lf 103363488743436) (lf 6241820749) (lf 6241820749)) (lf 14020088509751603462204)) (node (node (lf 14228299922) (lf 17046683664) (lf 14228299922) (lf 14228299922)) (node (lf 1450145) (lf 954876376337989684) (lf 1450145) (lf 1450145)) (node (lf 16443547813) (lf 801730904363253796) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 88255274414894044026257412) (lf 954863182198259740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12249052438445024641036) (lf 9150593983432754987092) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057873101) (lf 7010609514903689986084) (lf 132507057873101) (lf 132507057873101)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 1134996726899245086) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 9150503881753393463326) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630359) (lf 8707529812508821061644) (lf 1630359) (lf 1630359)) (node (lf 1135041812513980628) (lf 129757942218856) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 112159649513604) (lf 109955994845200) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325524299797) (lf 139649520484396) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843423) (lf 8707601871202370748430) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550)) (node (node (lf 153937533648916) (lf 774706000279355420) (lf 153937533648916) (lf 153937533648916)) (node (lf 8412670172896167502018) (lf 113261912113206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 1098971778305130538) (lf 66528037642313) (lf 66528037642313)) (lf 3162411)) (node (node (lf 22542605918217) (lf 1135017065582231580) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 950362886474530852) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 8560090982201348735014) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211625))) (node (node (node (lf 2617368583) (lf 426019) (lf 2617368583) (lf 2617368583)) (node (lf 3288653839) (lf 954855485616848936) (lf 3288653839) (lf 3288653839)) (node (lf 16711885013) (lf 6493992581253686394892) (lf 16711885013) (lf 16711885013)) (lf 17114783927)) (node (node (lf 113259295359110) (lf 1008898681950502928) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653868811560468630) (lf 9298239971626505338924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 6272631656766815633428) (lf 1925349) (lf 1925349)) (lf 3482023)) (node (node (lf 10478164998020038606868) (lf 927833887449874460) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12101532535098123534404) (lf 136352864600136) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835670185) (lf 1098981673909780540) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)) (node (node (lf 128104984289447) (lf 1135043453861691420) (lf 128104984289447) (lf 128104984289447)) (node (lf 16174915785) (lf 6124958618387998687240) (lf 16174915785) (lf 16174915785)) (node (lf 1144046262788374758) (lf 8707709972986590625834) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3375481))) (node (node (node (lf 109960357789828) (lf 13826023502) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288703017) (lf 9150485872852442087464) (lf 3288703017) (lf 3288703017)) (node (lf 1827037) (lf 6567833600744187363340) (lf 1827037) (lf 1827037)) (lf 8523833459)) (node (node (lf 10134659219) (lf 116553870114832) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 14227767348) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 6936777493816350752788) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 15100813471) (lf 1135001672419213340) (lf 15100813471) (lf 15100813471)) (node (lf 128107668906121) (lf 136353669906516) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 6936741473815424745508) (lf 16040943787) (lf 16040943787)) (lf 3359055)) (node (node (lf 128654404575394) (lf 9150359766565317345310) (lf 128654404575394) (lf 128654404575394)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 8560136023695180660784) (lf 132507192074417) (lf 132507192074417)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 112155286593564) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 581655) (lf 130851011411976) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 104466221613116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 1117009268907638868) (lf 1155085) (lf 1155085)) (node (lf 133053122240674) (lf 7527091331768779194412) (lf 133053122240674) (lf 133053122240674)) (node (lf 6241755165) (lf 127552744914956) (lf 6241755165) (lf 6241755165)) (lf 139104664527037)) (node (node (lf 1237015) (lf 1008918473160097808) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1080980466318344244) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1098968479770247204) (lf 16040927463) (lf 16040927463)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 13422362652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906480331) (lf 9372081019704308629600) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823949) (lf 103365099356196) (lf 132507057823949) (lf 132507057823949)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 9150539910550412492830) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510288981) (lf 747685508469276684) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 134156391448686) (lf 8523817079) (lf 8523817079))) (node (node (lf 112161729912964) (lf 131948911755280) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638307680295) (lf 7600977387255553949740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843297) (lf 103363622961166) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 1269787) (lf 900806791724777500) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 136351656640566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820872) (lf 855780696961564720) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162419)) (node (node (lf 57727112241161) (lf 1117004865827602460) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 950362887279837232) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826572574799) (lf 6567833617236861780010) (lf 69826572574799) (lf 69826572574799)) (lf 3178861))) (node (node (node (lf 11208351879) (lf 116553870114851) (lf 11208351879) (lf 11208351879)) (node (lf 7449485327) (lf 100066832859176) (lf 7449485327) (lf 7449485327)) (node (lf 778333) (lf 8560027917512914272268) (lf 778333) (lf 778333)) (lf 13872496543863466164312)) (node (node (lf 26939175854093) (lf 819749693805658128) (lf 26939175854093) (lf 26939175854093)) (node (lf 2039977) (lf 900819985864507444) (lf 2039977) (lf 2039977)) (node (lf 1925351) (lf 8707601874500905631764) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 1302559) (lf 1116985074618007580) (lf 1302559) (lf 1302559)) (node (lf 12101532535098123517960) (lf 123158993305676) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150634525732254580904) (lf 15570567272) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591)) (node (node (lf 97318121808009) (lf 7379454321087469649950) (lf 97318121808009) (lf 97318121808009)) (node (lf 123159128408264) (lf 8559955857719852957704) (lf 123159128408264) (lf 123159128408264)) (node (lf 1144045712696983758) (lf 8707718980185845383210) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3473785))) (node (node (node (lf 109962438189188) (lf 15033983072) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583703081) (lf 9150666016837537234984) (lf 7583703081) (lf 7583703081)) (node (lf 1827019) (lf 8560081960708442816524) (lf 1827019) (lf 1827019)) (lf 16980599019)) (node (node (lf 1220629) (lf 138546787024912) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 16912449588) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 8560136008302017871892) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 352291) (lf 109955995041820) (lf 352291) (lf 352291)) (node (lf 7181295691) (lf 136354475212896) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930667) (lf 6567833613938326896676) (lf 68727060930667) (lf 68727060930667)) (lf 3490127)) (node (node (lf 1417261) (lf 10603626526) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 8560036922513145774088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177905) (lf 8707718983484380266544) (lf 16175177905) (lf 16175177905)) (lf 3473791))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 1080950779504132126) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406036) (lf 7010555456314998652936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 8707908134668730171440) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812062219) (lf 16912769148) (lf 1812062219) (lf 1812062219)) (node (lf 62125695639569) (lf 900814488306352172) (lf 62125695639569) (lf 62125695639569)) (node (lf 2056347) (lf 8707664920497642422284) (lf 2056347) (lf 2056347)) (lf 68727732084797)) (node (node (lf 5704491029) (lf 13422362640) (lf 5704491029) (lf 5704491029)) (node (lf 12819341489) (lf 1080973869248479284) (lf 12819341489) (lf 12819341489)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (lf 3490073)) (node (node (lf 1466531) (lf 131948911951900) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 139654083887216) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 9002803831672416895012) (lf 62129722466349) (lf 62129722466349)) (lf 3473749))) (node (node (node (lf 1089541) (lf 131954482479132) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 131951999451166) (lf 97318390292645) (lf 97318390292645)) (node (lf 2023641) (lf 7231763265011608305676) (lf 2023641) (lf 2023641)) (node (lf 139104933028053) (lf 9003074060844199149628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 42334217805837) (lf 1144046259834699888) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834773) (lf 109962706092076) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832804045) (lf 134149814779916) (lf 14832804045) (lf 14832804045)) (lf 1139548160517701820)) (node (node (lf 3691241495) (lf 1135023662652096528) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 1117024657037197364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 11141382182) (lf 16040911015) (lf 16040911015)) (lf 3195173)) (node (node (lf 819747502366670982) (lf 16107044892) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758931085) (lf 9395920908) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 8707908128071660404772) (lf 139104127590573) (lf 139104127590573)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 1080971124496269356) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 9298275992726942973982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120967257) (lf 882793497290637324) (lf 8120967257) (lf 8120967257)) (lf 16712130803)) (node (node (lf 43432789811215) (lf 86864908501008) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388647) (lf 9371864818334892130348) (lf 12282388647) (lf 12282388647)) (node (lf 193520556818520) (lf 801728704534691860) (lf 193520556818520) (lf 193520556818520)) (lf 3227907)) (node (node (lf 10671579283) (lf 1116979577059786780) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 11812470832) (lf 132506789404841) (lf 132506789404841)) (lf 3506487)) (node (node (lf 10920688686960707141640) (lf 1144027563506122780) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13893214409) (lf 12617244732) (lf 13893214409) (lf 13893214409)) (node (lf 140203907735787) (lf 9002803834970951778346) (lf 140203907735787) (lf 140203907735787)) (lf 3162479))) (node (node (node (lf 1140924421) (lf 138551552344116) (lf 1140924421) (lf 1140924421)) (node (lf 7449600043) (lf 116559507521576) (lf 7449600043) (lf 7449600043)) (node (lf 680011) (lf 6567806579146423091212) (lf 680011) (lf 680011)) (lf 16712114409)) (node (node (lf 1225005488064806920) (lf 1135001672419213328) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 68723570810909) (lf 1080963973643681844) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 6936741465019331723284) (lf 1925315) (lf 1925315)) (lf 3195149)) (node (node (lf 86441664369572064459407374) (lf 11543085084) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15638012101) (lf 123159127523406) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 6567788577942053109796) (lf 7315742763) (lf 7315742763)) (lf 3457353)) (node (node (lf 11879653513) (lf 774706000816341022) (lf 11879653513) (lf 11879653513)) (node (lf 696403) (lf 792721504474628104) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 129753781469226) (lf 62129722695729) (lf 62129722695729)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 139651063988240) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 100066161770526) (lf 59927477723179) (lf 59927477723179)) (node (lf 729159) (lf 8560090965708674318344) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 134152230699056) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 918844280247222307) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 1008900880973856812) (lf 16174686381) (lf 16174686381)) (node (lf 6510321741) (lf 8560136003903971360780) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347516)) (node (node (lf 83418980840616371454885892) (lf 16107044880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548465) (lf 954875276826345524) (lf 1548465) (lf 1548465)) (node (lf 15906676933) (lf 747687708834709540) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 88255274414894044227608610) (lf 12214255644) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 59928551710733) (lf 9150512912042392404040) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 8707664933691781955620) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8855337962174994251806) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728663) (lf 6272559594774731063308) (lf 1728663) (lf 1728663)) (node (lf 1135043461982863588) (lf 134153170223166) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017453136196747268) (lf 94560953008144) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 131952938975276) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 10738581518) (lf 778319) (lf 778319)) (lf 14093884496544902529118)) (node (node (lf 819742003734659206) (lf 1135043453861691408) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377215173) (lf 1144052852273938484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 882798996190953514) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 1035927981061849222) (lf 918844280247222300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 122607358967856) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 7010555472807673069606) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 100059182432291) (lf 1006706695) (lf 1006706695)) (node (lf 3288686607) (lf 11274715176) (lf 3288686607) (lf 3288686607)) (node (lf 991321) (lf 1098966279404814348) (lf 991321) (lf 991321)) (lf 17114783987)) (node (node (lf 113810124955783) (lf 1134993975837704208) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577388711) (lf 8265096202707324796972) (lf 16577388711) (lf 16577388711)) (node (lf 876647) (lf 1071944682177413140) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 33537050976269) (lf 11274616860) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 882808891795603516) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)) (node (node (lf 128104447402149) (lf 1117015860944044060) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174932169) (lf 6493884492663606050824) (lf 16174932169) (lf 16174932169)) (node (lf 140203773485263) (lf 97867943788586) (lf 140203773485263) (lf 140203773485263)) (lf 3482023))) (node (node (node (lf 4899282953) (lf 1144021519950659638) (lf 4899282953) (lf 4899282953)) (node (lf 7449403407) (lf 138549740404776) (lf 7449403407) (lf 7449403407)) (node (lf 614427) (lf 8707628891700623392780) (lf 614427) (lf 614427)) (lf 2056315)) (node (node (lf 3422724115) (lf 109955995041808) (lf 3422724115) (lf 3422724115)) (node (lf 16912982188) (lf 13422362676) (lf 16912982188) (lf 16912982188)) (node (lf 1597603) (lf 7010555462912068419604) (lf 1597603) (lf 1597603)) (lf 3162383)) (node (node (lf 8191210140627843104910) (lf 954857684640038940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638143177) (lf 139651802185806) (lf 15638143177) (lf 15638143177)) (node (lf 15906726059) (lf 91270471270436) (lf 15906726059) (lf 15906726059)) (lf 3440973)) (node (node (lf 3020251147) (lf 7527046288075924013086) (lf 3020251147) (lf 3020251147)) (node (lf 1728707) (lf 6936714436824497684488) (lf 1728707) (lf 1728707)) (node (lf 16175194349) (lf 97868346441776) (lf 16175194349) (lf 16175194349)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 107214597963804) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 9150404802561591132190) (lf 59926672416805) (lf 59926672416805)) (node (lf 778311) (lf 107761266884616) (lf 778311) (lf 778311)) (node (lf 68727597867093) (lf 134152364916786) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 1080976073842098252) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 1144008871808237612) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369941) (lf 8707718963693170966540) (lf 8389369941) (lf 8389369941)) (lf 139105067245805)) (node (node (lf 116558232961156) (lf 954873077803057168) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466222547104) (lf 1117005965339246644) (lf 104466222547104) (lf 104466222547104)) (node (lf 15369543845) (lf 846766900637040676) (lf 15369543845) (lf 15369543845)) (lf 3522845)) (node (node (lf 125905692598437) (lf 1116992771199516700) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124504285601153036) (lf 9371954912317672259668) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 8560136017098110894116) (lf 139104127639725) (lf 139104127639725)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 1135014319085289502) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 9298077834343338311710) (lf 97318390243469) (lf 97318390243469)) (node (lf 2023575) (lf 9002677717688710758412) (lf 2023575) (lf 2023575)) (node (lf 1135043461982748884) (lf 134155988795496) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 918828891447050372) (lf 112155286536208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 9150485875051465343020) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827023) (lf 8560036925811680657422) (lf 1827023) (lf 1827023)) (lf 115457101795695841518534718)) (node (node (lf 1261056275651919880) (lf 86864908501020) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 7822338331541218279556) (lf 116560447045686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 11409817642) (lf 66528037642281) (lf 66528037642281)) (lf 3211569)) (node (node (lf 57727112241189) (lf 1144024264971190300) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339946054) (lf 1062965521542905892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007367613317292) (lf 8781496947082539794470) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 1335348) (lf 9597689991) (lf 9597689991)) (node (lf 7449485351) (lf 1080956277062271016) (lf 7449485351) (lf 7449485351)) (node (lf 15101272265) (lf 6567779557548658819084) (lf 15101272265) (lf 15101272265)) (lf 2039929)) (node (node (lf 113260302033034) (lf 1080956277062172688) (lf 113260302033034) (lf 113260302033034)) (node (lf 1499305) (lf 9372062976718496792620) (lf 1499305) (lf 1499305)) (node (lf 1990885) (lf 6493992585651732906004) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 10478164998020038606860) (lf 954855485616750620) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12101460469257547055112) (lf 138551887888456) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052579048063176) (lf 12617777212) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)) (node (node (lf 15637749927) (lf 1144050653250650140) (lf 15637749927) (lf 15637749927)) (node (lf 16175079629) (lf 8559928836122088685576) (lf 16175079629) (lf 16175079629)) (node (lf 1080995317913796814) (lf 8781496949281563050026) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3408249))) (node (node (node (lf 900812293645844612) (lf 14228414548) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288702993) (lf 9298059825442386935848) (lf 3288702993) (lf 3288702993)) (node (lf 1810635) (lf 6936768482219049484300) (lf 1810635) (lf 1810635)) (lf 8523833451)) (node (node (lf 10403094675) (lf 123151745187856) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672799) (lf 15033172020) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258149) (lf 9002812830075578630164) (lf 7047258149) (lf 7047258149)) (lf 3522833)) (node (node (lf 15033704606) (lf 1144008871808172060) (lf 15033704606) (lf 15033704606)) (node (lf 8560262138234951729288) (lf 138552693194836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 7010528450110397169700) (lf 16846250155) (lf 16846250155)) (lf 3408207)) (node (node (lf 1053936882281627786) (lf 9297933719155262193694) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194289) (lf 8707709976285125509168) (lf 16175194289) (lf 16175194289)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 112163272884252) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 112160789856286) (lf 33538124849165) (lf 33538124849165)) (node (lf 974871) (lf 134149546344456) (lf 974871) (lf 974871)) (node (lf 139104933028083) (lf 8707746011679214305340) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559947) (lf 1135023667417153620) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089971177395601554) (lf 7600878308063751618604) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369885) (lf 8781713105571002810380) (lf 8389369885) (lf 8389369885)) (lf 139104127525053)) (node (node (lf 188435) (lf 1117004865827602448) (lf 188435) (lf 188435)) (node (lf 1630403) (lf 1117009263874179124) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 11007164452) (lf 16577798375) (lf 16577798375)) (lf 3473695)) (node (node (lf 1026913085091496068) (lf 13690830876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980237) (lf 9298276037806919712880) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091597) (lf 8707718976887310499876) (lf 139104396091597) (lf 139104396091597)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 900827139132686376) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 9298113863140357341214) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385289) (lf 765699906978791436) (lf 5973385289) (lf 5973385289)) (lf 8121147495)) (node (node (lf 1171471) (lf 136347495137296) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 7822338316140471222316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457348696) (lf 738678309751390228) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555359906676926)) (node (node (lf 2080612379) (lf 918821190502694940) (lf 2080612379) (lf 2080612379)) (node (lf 5302198343) (lf 138550679928886) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487820840) (lf 882802294725836848) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277107)) (node (node (lf 26940786647049) (lf 1135019264605519900) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 1062965522348212272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523751535) (lf 6936768498711723900970) (lf 8523751535) (lf 8523751535)) (lf 3195245))) (node (node (node (lf 11208417415) (lf 116553870237748) (lf 11208417415) (lf 11208417415)) (node (lf 4228210727) (lf 8264961092519480180776) (lf 4228210727) (lf 4228210727)) (node (lf 761931) (lf 8707601870102859120652) (lf 761931) (lf 761931)) (lf 1693419988264484952)) (node (node (lf 26939175854089) (lf 11543085072) (lf 26939175854089) (lf 26939175854089)) (node (lf 16644489384) (lf 918834384642424884) (lf 16644489384) (lf 16644489384)) (node (lf 1990887) (lf 9002749779680795328532) (lf 1990887) (lf 1990887)) (lf 3227913)) (node (node (lf 10551960965571011592206) (lf 1134999473395925020) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 136353133035596) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579047833768) (lf 15839002732) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511)) (node (node (lf 128104984289445) (lf 8264898036627138740254) (lf 128104984289445) (lf 128104984289445)) (node (lf 131955221430472) (lf 81372987424776) (lf 131955221430472) (lf 131955221430472)) (node (lf 1974385) (lf 104465013653546) (lf 1974385) (lf 1974385)) (lf 3506553))) (node (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 9298239969427482083368) (lf 7583703057) (lf 7583703057)) (node (lf 2056415) (lf 8707655913298387664908) (lf 2056415) (lf 2056415)) (lf 17114816755)) (node (node (lf 1946329107) (lf 139646432870416) (lf 1946329107) (lf 1946329107)) (node (lf 17114325151) (lf 17046683700) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 8707709960891962720276) (lf 7852564549) (lf 7852564549)) (lf 3375385)) (node (node (lf 417827) (lf 112155286732828) (lf 417827) (lf 417827)) (node (lf 5302214667) (lf 138553498501216) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478797) (lf 6936768495413189017636) (lf 68726792478797) (lf 68726792478797)) (lf 3539279)) (node (node (lf 26941055131685) (lf 900806791724957726) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974708232082422267924) (lf 6494019600652427411464) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175145137) (lf 8781505959779352690736) (lf 16175145137) (lf 16175145137)) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 112163272884240) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 1116979577059967006) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 8560081958509419560968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 127555160834096) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 16913031292) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914660876304) (lf 918828887084269612) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9224371956932425629850) (lf 97865930522636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 68727732019261)) (node (node (lf 5704425477) (lf 13690830864) (lf 5704425477) (lf 5704425477)) (node (lf 1564849) (lf 1117002666804314164) (lf 1564849) (lf 1564849)) (node (lf 15638241477) (lf 129752305074196) (lf 15638241477) (lf 15638241477)) (lf 3522841)) (node (node (lf 1351717) (lf 136347495333916) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 138555109113976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 96768029491236) (lf 68726792233005) (lf 68726792233005)) (lf 3490133))) (node (node (node (lf 872488965) (lf 138551552344092) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 136350046027806) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777815) (lf 8707502790911056789516) (lf 1777815) (lf 1777815)) (node (lf 136905641205973) (lf 129754989428796) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 80999653353768227677749252) (lf 1135043458626453624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325524299827) (lf 112161729380396) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980353237) (lf 738678309348737038) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 10671546515) (lf 1117015860944044048) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115941660810297348) (lf 1144046255204073524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 792727003643379754) (lf 16577781927) (lf 16577781927)) (lf 3227941)) (node (node (lf 1035927981128999074) (lf 16643981340) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15906480269) (lf 116009483894820) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 129753378816036) (lf 130307497500845) (lf 130307497500845)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 1135014320024813612) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 9372062969021915398174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794713) (lf 1044923083876270092) (lf 794713) (lf 794713)) (lf 17114800375)) (node (node (lf 5301739535) (lf 819741997224149008) (lf 5301739535) (lf 5301739535)) (node (lf 12282388631) (lf 9150512896649229615148) (lf 12282388631) (lf 12282388631)) (node (lf 15101304993) (lf 846764700808478740) (lf 15101304993) (lf 15101304993)) (lf 3252619)) (node (node (lf 10671579275) (lf 1134993975837704220) (lf 10671579275) (lf 10671579275)) (node (lf 8486430125394151096454) (lf 9298113876334496874550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 846774597218435122) (lf 136904835915977) (lf 136904835915977)) (lf 3522871)) (node (node (lf 97318121824421) (lf 1117009263874179100) (lf 97318121824421) (lf 97318121824421)) (node (lf 15101190349) (lf 14966816828) (lf 15101190349) (lf 15101190349)) (node (lf 140203907735783) (lf 96768432144426) (lf 140203907735783) (lf 140203907735783)) (lf 3285391))) (node (node (node (lf 2751602697) (lf 12215148598) (lf 2751602697) (lf 2751602697)) (node (lf 7449436175) (lf 123156577386536) (lf 7449436175) (lf 7449436175)) (node (lf 1007699) (lf 6936741460621285212172) (lf 1007699) (lf 1007699)) (lf 16712114393)) (node (node (lf 1225005488064790536) (lf 1144008871808172048) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 68723570745373) (lf 1116992771199516724) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 8707628896098669903892) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 105014166282383) (lf 900814488306286620) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490495625) (lf 131955220676686) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 6936723459416915230756) (lf 16040960235) (lf 16040960235)) (lf 3539273)) (node (node (lf 15637815465) (lf 6715389548831227346974) (lf 15637815465) (lf 15637815465)) (node (lf 942163) (lf 10738532360) (lf 942163) (lf 942163)) (node (lf 1657386792662171696) (lf 134151828045866) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 107212987154460) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 7379517371482252951582) (lf 59926403964941) (lf 59926403964941)) (node (lf 974937) (lf 8560136001704948105224) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 9002857882564526833714) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403029131) (lf 1144024269602144328) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 1080958476085526572) (lf 16174686377) (lf 16174686377)) (node (lf 8389402717) (lf 8707709956493916209164) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675216444)) (node (node (lf 10000416900) (lf 16643981328) (lf 10000416900) (lf 10000416900)) (node (lf 1548449) (lf 1117004865827602484) (lf 1548449) (lf 1548449)) (node (lf 15906676901) (lf 765702107344224292) (lf 15906676901) (lf 15906676901)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 900819985864507420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 9298239987019668127816) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 9002812838871671652388) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473751))) (node (node (node (lf 2483134469) (lf 918841536971112478) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 9150485867354883948574) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827015) (lf 6493920523659648335884) (lf 1827015) (lf 1827015)) (node (lf 1135043461982863572) (lf 129755526299716) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 81000834017453136398098436) (lf 3489890320) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538661720085) (lf 136350985551916) (lf 33538661720085) (lf 33538661720085)) (node (lf 1040479) (lf 6936714440123032567822) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)) (node (node (lf 153933104447496) (lf 1144052852273938448) (lf 153933104447496) (lf 153933104447496)) (node (lf 117111478853765) (lf 109963377180726) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 1044928582776586282) (lf 66528037642343) (lf 66528037642343)) (lf 3227943)) (node (node (lf 1384489) (lf 927851479636181020) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1826976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 8560081975002093977638) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 100060054863924) (lf 2617319431) (lf 2617319431)) (node (lf 7449485355) (lf 900812289283096616) (lf 7449485355) (lf 7449485355)) (node (lf 15101272277) (lf 10738565132) (lf 15101272277) (lf 15101272277)) (lf 16577880247)) (node (node (lf 86871016292486) (lf 11274616848) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 106994141370981130044981282) (lf 1098966279941685268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 10478020865789331144716) (lf 900812289282998300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 1062952876890751036) (lf 136904835899561) (lf 136904835899561)) (lf 3178821)) (node (node (lf 11879653543) (lf 1135039055815114780) (lf 11879653543) (lf 11879653543)) (node (lf 16175079631) (lf 76974940848136) (lf 16175079631) (lf 16175079631)) (node (lf 140203773452495) (lf 7010609518202224869418) (lf 140203773452495) (lf 140203773452495)) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 13423370312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600015) (lf 139649252048936) (lf 7449600015) (lf 7449600015)) (node (lf 1007643) (lf 9002776796880513089548) (lf 1007643) (lf 1007643)) (lf 8523849851)) (node (node (lf 1812127763) (lf 112155286732816) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 13690830900) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 8707655917696434176020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377)) (node (node (lf 8191210140627843072142) (lf 1080958476085461020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270217) (lf 123159530176596) (lf 14564270217) (lf 14564270217)) (node (lf 16846282987) (lf 6494019616045590200356) (lf 16846282987) (lf 16846282987)) (lf 3457357)) (node (node (lf 10994736873683535806474) (lf 7600833264370896437278) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 7010609521500759752752) (lf 132507192107185) (lf 132507192107185)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1335324) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 9297978755151535980574) (lf 33538393350157) (lf 33538393350157)) (node (lf 778263) (lf 8707908112678497615880) (lf 778263) (lf 778263)) (node (lf 68727597867061) (lf 8707718990081450033212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 1135019269370642508) (lf 11476885643) (lf 11476885643)) (node (lf 11289920812058490978322) (lf 100067101294636) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6241820701) (lf 8707745985290935238668) (lf 6241820701) (lf 6241820701)) (lf 139105067245757)) (node (node (lf 116558232961156) (lf 1117002666804314128) (lf 116558232961156) (lf 116558232961156)) (node (lf 565315) (lf 1135020364117164084) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 882795697656070180) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 774711505958748292) (lf 1135007169977434140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249124504285601103884) (lf 9298276022413756923988) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307900154029) (lf 8707709969688055742500) (lf 130307900154029) (lf 130307900154029)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1144021518340046878) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 9150512888952648220702) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002143725928598) (lf 81373255860236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 130857722298476) (lf 2023543) (lf 2023543))) (node (node (lf 112161729912970) (lf 113254932381712) (lf 112161729912970) (lf 112161729912970)) (node (lf 11363716799950764670996) (lf 9298059827641410191404) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2089183) (lf 7010555459613533536270) (lf 2089183) (lf 2089183)) (lf 140204578824383)) (node (node (lf 153937533648904) (lf 819741997224149020) (lf 153937533648904) (lf 153937533648904)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 801737501433020464) (lf 62129453998121) (lf 62129453998121)) (lf 3244337)) (node (node (lf 26940786663433) (lf 927853678659469340) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322848423038629232654) (lf 14161313828) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 103365233573926) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 548916) (lf 10134560903) (lf 10134560903)) (node (lf 4228259855) (lf 1116985074618105896) (lf 4228259855) (lf 4228259855)) (node (lf 16711950553) (lf 6936714439023520940044) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 113260302033030) (lf 1116985074618007568) (lf 113260302033030) (lf 113260302033030)) (node (lf 2039991) (lf 9372080991117006307372) (lf 2039991) (lf 2039991)) (node (lf 1876163) (lf 6567779561946705330196) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 85837127663780156267462668) (lf 1008898681950502940) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99135754527523827993837576) (lf 139651399532616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579048063144) (lf 12751994942) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509)) (node (node (lf 128104447402121) (lf 1144052852273938460) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079625) (lf 78074452492296) (lf 16175079625) (lf 16175079625)) (node (lf 1144046262788374734) (lf 9002857878166480322602) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3424633))) (node (node (node (lf 900812293645844612) (lf 14228676692) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703085) (lf 8855446054063609479208) (lf 7583703085) (lf 7583703085)) (node (lf 2056413) (lf 7010555458514021908492) (lf 2056413) (lf 2056413)) (lf 17114833147)) (node (node (lf 12013707411) (lf 131948911951888) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 16107044916) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 97866467393556) (lf 7852630117) (lf 7852630117)) (lf 3358995)) (node (node (lf 303139) (lf 100059182432284) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 139652204838996) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 8707628904894762926116) (lf 15772246187) (lf 15772246187)) (lf 3440975)) (node (node (lf 1053936882281627786) (lf 9371720695450234617886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632900) (lf 6567788562548890320904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 9002857881465015205936) (lf 16175177961) (lf 16175177961)) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 116559171977244) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 113260301500446) (lf 59927477723173) (lf 59927477723173)) (node (lf 103367511432038938879508502) (lf 720654015100207116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320661) (lf 107764756545596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 24740957921293) (lf 1117015865977405536) (lf 24740957921293) (lf 24740957921293)) (node (lf 133052920774802) (lf 9150404810258172526636) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101305045) (lf 9003074034455920082956) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703836)) (node (node (lf 253975) (lf 1135019264605519888) (lf 253975) (lf 253975)) (node (lf 1663171) (lf 1135023662652096564) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 765703206855852070) (lf 15638257863) (lf 15638257863)) (lf 3490079)) (node (node (lf 1026915284114751620) (lf 13825064988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 9372081032898448162936) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 8781505953182282924068) (lf 139104396091565) (lf 139104396091565)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 11543085091) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 9371900839435329765406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8120901717) (lf 792721504743063564) (lf 8120901717) (lf 8120901717)) (lf 8121147447)) (node (node (lf 1140973579) (lf 138546786828304) (lf 1140973579) (lf 1140973579)) (node (lf 11437512780695877238806) (lf 8855355984270085161004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457348696) (lf 747685509006147604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148553160883421374)) (node (node (lf 1946378251) (lf 927828389891653660) (lf 1946378251) (lf 1946378251)) (node (lf 98531217785703672605851654) (lf 139650191573046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1044931881311469616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522869)) (node (node (lf 57727649128485) (lf 1144026463994478620) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 1062965523153518652) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 7010555475006696325162) (lf 7584211023) (lf 7584211023)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 116561319460916) (lf 13356032135) (lf 13356032135)) (node (lf 2886000655) (lf 109962437656616) (lf 2886000655) (lf 2886000655)) (node (lf 1007709) (lf 9002749775282748817420) (lf 1007709) (lf 1007709)) (lf 1693419988130267224)) (node (node (lf 26939175837705) (lf 918828887084204048) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548349) (lf 927841584031383604) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 90169885884436) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 1144006672784883740) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15638012103) (lf 138552156323916) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 15973220462) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375433)) (node (node (lf 11342749833) (lf 8855193846986918133790) (lf 11342749833) (lf 11342749833)) (node (lf 131956429406412) (lf 738678308946083848) (lf 131956429406412) (lf 131956429406412)) (node (lf 62129856946281) (lf 8707746001783609655338) (lf 62129856946281) (lf 62129856946281)) (lf 3539321))) (node (node (node (lf 1006739467) (lf 16107724912) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 9298275998224501112872) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728715) (lf 9002803818478277361676) (lf 1728715) (lf 1728715)) (lf 17114816747)) (node (node (lf 5704425491) (lf 12214255632) (lf 5704425491) (lf 5704425491)) (node (lf 140200551833759) (lf 918844280247222324) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564517) (lf 9002857866071852417044) (lf 7852564517) (lf 7852564517)) (lf 3408153)) (node (node (lf 1351843) (lf 113254932578332) (lf 1351843) (lf 1351843)) (node (lf 13893214411) (lf 139653010145376) (lf 13893214411) (lf 13893214411)) (node (lf 68726792478765) (lf 7010555471708161441828) (lf 68726792478765) (lf 68726792478765)) (lf 3375445)) (node (node (lf 33538393350187) (lf 918821190502875166) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704470204565) (lf 7010528434717234380808) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 104465416306736) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3539327))))) (node (node (node (node (node (lf 1138821) (lf 131954482479120) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 1134993975837884446) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 8707655911099364409352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 9003074054247129382960) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033287691) (lf 17046986878) (lf 5033287691) (lf 5033287691)) (node (lf 11879686313) (lf 927836086473228332) (lf 11879686313) (lf 11879686313)) (node (lf 1810525) (lf 7010609501709550452748) (lf 1810525) (lf 1810525)) (lf 68727329366077)) (node (node (lf 5704687637) (lf 14227767312) (lf 5704687637) (lf 5704687637)) (node (lf 1564833) (lf 1135017065582231604) (lf 1564833) (lf 1564833)) (node (lf 15638241445) (lf 130851816718356) (lf 15638241445) (lf 15638241445)) (lf 3293467)) (node (node (lf 29140078370853) (lf 138546787024924) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 139654620758136) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 6936777502612443775012) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 878301993499017246) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 138549069316126) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728711) (lf 720657313635139596) (lf 1728711) (lf 1728711)) (node (lf 139104664461525) (lf 130854501072956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81000833945388945089052676) (lf 86863432089616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 765699907113009166) (lf 16980353229) (lf 16980353229)) (lf 1139544861982818492)) (node (node (lf 10671546503) (lf 1135030259721961488) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115943859833552900) (lf 1135043453861691444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 801734202898137130) (lf 15503777959) (lf 15503777959)) (lf 3309861)) (node (node (lf 1035920284480454790) (lf 16912449564) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 122606553661476) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 134151425392676) (lf 139104127393965) (lf 139104127393965)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 1144008874291871788) (lf 13221666949) (lf 13221666949)) (node (lf 3288686631) (lf 9372080983420424912926) (lf 3288686631) (lf 3288686631)) (node (lf 8120901705) (lf 1062937482385784844) (lf 8120901705) (lf 8120901705)) (lf 16712130791)) (node (node (lf 5301854223) (lf 10603446288) (lf 5301854223) (lf 5301854223)) (node (lf 12819292327) (lf 9298086849239174463532) (lf 12819292327) (lf 12819292327)) (node (lf 1013431976714764448) (lf 1044923084413141012) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260675)) (node (node (lf 86871821664394) (lf 1144001175226662940) (lf 86871821664394) (lf 86871821664394)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1098976176351641650) (lf 136904835915945) (lf 136904835915945)) (lf 3277117)) (node (node (lf 11342766245) (lf 1135023662652096540) (lf 11342766245) (lf 11342766245)) (node (lf 16174932173) (lf 15838576723) (lf 16174932173) (lf 16174932173)) (node (lf 132507192058063) (lf 6936777505910978658346) (lf 132507192058063) (lf 132507192058063)) (lf 3375473))) (node (node (node (lf 4899086345) (lf 13087719478) (lf 4899086345) (lf 4899086345)) (node (lf 4228177935) (lf 131952670539816) (lf 4228177935) (lf 4228177935)) (node (lf 679963) (lf 7010528436916257636364) (lf 679963) (lf 679963)) (lf 16712016089)) (node (node (lf 1204243) (lf 100059182432272) (lf 1204243) (lf 1204243)) (node (lf 1423205656064065580) (lf 1135007169977434164) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1990851) (lf 93468420816916) (lf 1990851) (lf 1990851)) (lf 3293453)) (node (node (lf 105014032031887) (lf 918828887084204060) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906181) (lf 136353267253326) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 7010510435711887654948) (lf 16846266603) (lf 16846266603)) (lf 3375437)) (node (node (lf 128104984289417) (lf 94568603549726) (lf 128104984289417) (lf 128104984289417)) (node (lf 679955) (lf 6125057697579801018376) (lf 679955) (lf 679955)) (node (lf 1657386792662138928) (lf 6936777509209513541680) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 107213926793244) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 7527091324072197799966) (lf 33538393350181) (lf 33538393350181)) (node (lf 729111) (lf 8707709954294892953608) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 103366038880306) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476770955) (lf 954875284275494988) (lf 11476770955) (lf 11476770955)) (node (lf 131953275011240) (lf 1116987273641361452) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510321693) (lf 9002857861673805905932) (lf 6510321693) (lf 6510321693)) (lf 14020088513050138345532)) (node (node (lf 116558232961156) (lf 16912449552) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685025441) (lf 1135019264605519924) (lf 12685025441) (lf 12685025441)) (node (lf 16443547845) (lf 792723705108496420) (lf 16443547845) (lf 16443547845)) (lf 3473693)) (node (node (lf 88255274414891845003001860) (lf 918834384642424860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124504285601153092) (lf 9298276015816687157320) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091627) (lf 97867541135396) (lf 139104396091627) (lf 139104396091627)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 954870333990141982) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 9298059819944828796958) (lf 130304812884139) (lf 130304812884139)) (node (lf 2023623) (lf 6936642381429482881036) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498644) (lf 130855037943876) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 94567463469188) (lf 229392) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325524299813) (lf 138550008840236) (lf 64325524299813) (lf 64325524299813)) (node (lf 778271) (lf 7010501416418004992014) (lf 778271) (lf 778271)) (lf 14093884496544365527102)) (node (node (lf 1261056275651919880) (lf 756691601501437980) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125908377247941) (lf 112162400469046) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 1062942981286101034) (lf 66528037642341) (lf 66528037642341)) (lf 3424553)) (node (node (lf 26940786663461) (lf 1080973869248479260) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 950356289404665892) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 96768163708966) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 107214597963828) (lf 4764803079) (lf 4764803079)) (node (lf 4228259879) (lf 918826688061014056) (lf 4228259879) (lf 4228259879)) (node (lf 14564368585) (lf 6272631652368769122316) (lf 14564368585) (lf 14564368585)) (lf 17114783975)) (node (node (lf 927828394254614662) (lf 954855485616750608) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642742935) (lf 9371954890327439704108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892581) (lf 10738630676) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 918826688060915740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1071960076145508412) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)) (node (node (lf 97318121824393) (lf 1144046255204073500) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101173961) (lf 720654014831771656) (lf 15101173961) (lf 15101173961)) (node (lf 9372026984762366017742) (lf 7231970447087142141994) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3252619))) (node (node (node (lf 92368171745412) (lf 13691805772) (lf 92368171745412) (lf 92368171745412)) (node (lf 1450033) (lf 7822320299542938452008) (lf 1450033) (lf 1450033)) (node (lf 104576584825608356753915930) (lf 93467883945996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615723)) (node (node (lf 82814444134824463330082835) (lf 113254932578320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228309023) (lf 13825065012) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 96766955749396) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 8191210140077751713934) (lf 1116987273641295900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15638012041) (lf 131955623329876) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 6567806592340562624548) (lf 16040943819) (lf 16040943819)) (lf 3490125)) (node (node (lf 94569476931722) (lf 8855211861385427648542) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728659) (lf 8707601867903835865096) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 7231970450385677025328) (lf 16175194345) (lf 16175194345)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 1597468) (lf 1204363) (lf 1204363)) (node (lf 59927477755949) (lf 9371765731446508404766) (lf 59927477755949) (lf 59927477755949)) (node (lf 974919) (lf 129751499767816) (lf 974919) (lf 974919)) (node (lf 66528305913909) (lf 8781505966376422457404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624500363) (lf 1008922877850550356) (lf 13624500363) (lf 13624500363)) (node (lf 100067571941522) (lf 7379517379178834346028) (lf 100067571941522) (lf 100067571941522)) (node (lf 8389369933) (lf 107761535320076) (lf 8389369933) (lf 8389369933)) (lf 139105067180221)) (node (node (lf 14228299908) (lf 1135017065582231568) (lf 14228299908) (lf 14228299908)) (node (lf 581699) (lf 1008922871206674484) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1062939682751217700) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 1026915284316102818) (lf 1144014369366392860) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13758980293) (lf 9372063005305799114848) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091621) (lf 9002857874867945439268) (lf 139104396091621) (lf 139104396091621)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 9298086841542593069086) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 738678309214519308) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 134156257230956) (lf 8121147507) (lf 8121147507))) (node (node (lf 918828891447050372) (lf 123151744991248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 1826975) (lf 8707709957593427836942) (lf 1826975) (lf 1826975)) (lf 1148555360443678942)) (node (node (lf 153937533632520) (lf 10603446300) (lf 153937533632520) (lf 153937533632520)) (node (lf 8412670170696942895236) (lf 131953610063926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 846773497706807344) (lf 66527500509225) (lf 66527500509225)) (lf 3326257)) (node (node (lf 57727649128487) (lf 1080976068271767580) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339945998) (lf 14966620196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826572574827) (lf 129753513033766) (lf 69826572574827) (lf 69826572574827)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 1597492) (lf 11208302727) (lf 11208302727)) (node (lf 7449600049) (lf 1144006672784982056) (lf 7449600049) (lf 7449600049)) (node (lf 16711885001) (lf 7010501415318493364236) (lf 16711885001) (lf 16711885001)) (lf 1693419988264583256)) (node (node (lf 9346855575561) (lf 94561490010128) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711606441) (lf 12214255668) (lf 16711606441) (lf 16711606441)) (node (lf 1876131) (lf 6936714443421567451156) (lf 1876131) (lf 1876131)) (lf 3178761)) (node (node (lf 10478164998020038557708) (lf 1080956277062172700) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12101532535098123534344) (lf 116561923440716) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8855486620552901755048) (lf 13154648132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661)) (node (node (lf 11879653541) (lf 92369580261406) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069697327304) (lf 6493920521460625080328) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 1144046262788341966) (lf 103365502009386) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3449251))) (node (node (node (lf 109962438189190) (lf 15033720928) (lf 109962438189190) (lf 109962438189190)) (node (lf 3288670225) (lf 9150593959243499175976) (lf 3288670225) (lf 3288670225)) (node (lf 1810587) (lf 7231916387398939181068) (lf 1810587) (lf 1810587)) (lf 16980599027)) (node (node (lf 12013723795) (lf 136347495333904) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 16643981364) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 7010609506107596963860) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 319523) (lf 426012) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 131956428636256) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 93469494558756) (lf 1941613) (lf 1941613)) (lf 3457359)) (node (node (lf 128654337392778) (lf 819741997224329246) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762089264516544363790356) (lf 7010510420318724866056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 103365904662576) (lf 132507057856689) (lf 132507057856689)) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 116561319460892) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 116558836432926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777875) (lf 6051171644292049518604) (lf 1777875) (lf 1777875)) (node (lf 139104664576213) (lf 8707908141265799938108) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 42333143965709) (lf 1135030264486920288) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089971177395601554) (lf 9297978762848117375020) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101305037) (lf 129751768203276) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703804)) (node (node (lf 188423) (lf 1135020364117164048) (lf 188423) (lf 188423)) (node (lf 1613893) (lf 1117015860944044084) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 792724804620124198) (lf 15638257831) (lf 15638257831)) (lf 3522847)) (node (node (lf 3691323431) (lf 14227767324) (lf 3691323431) (lf 3691323431)) (node (lf 14832738501) (lf 116009215295500) (lf 14832738501) (lf 14832738501)) (node (lf 132507057627309) (lf 104464611000356) (lf 132507057627309) (lf 132507057627309)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 9150666011339979096094) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729173) (lf 846764700271607820) (lf 729173) (lf 729173)) (lf 7986896951)) (node (node (lf 43431850270731) (lf 139646432673808) (lf 43431850270731) (lf 43431850270731)) (node (lf 11437512784544503480342) (lf 9150503889449974857772) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1585320401457348696) (lf 765699907515662356) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 2080595987) (lf 954849988058529820) (lf 2080595987) (lf 2080595987)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 1062946279820984368) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359031)) (node (node (lf 57727112224777) (lf 1080977167783411740) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714383) (lf 12617146428) (lf 16040714383) (lf 16040714383)) (node (lf 8523735119) (lf 7231916403891613597738) (lf 8523735119) (lf 8523735119)) (lf 3309933))) (node (node (node (lf 1122313) (lf 123158389325876) (lf 1122313) (lf 1122313)) (node (lf 7449436199) (lf 112161460944936) (lf 7449436199) (lf 7449436199)) (node (lf 761883) (lf 90169349013516) (lf 761883) (lf 761883)) (lf 16712130805)) (node (node (lf 1224988445433233416) (lf 1080958476085461008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661785629) (lf 954863182198259764) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 6936723450620822208532) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 10551960982613777399822) (lf 94561490010140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512009) (lf 139651667968076) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 16375873652) (lf 7449976939) (lf 7449976939)) (lf 3408201)) (node (node (lf 15637749925) (lf 9150341752166807830558) (lf 15637749925) (lf 15637749925)) (node (lf 131956429406408) (lf 747685508200841224) (lf 131956429406408) (lf 131956429406408)) (node (lf 62129856946225) (lf 107763548586026) (lf 62129856946225) (lf 62129856946225)) (lf 3187075))) (node (node (node (lf 1812045835) (lf 16644333688) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672361) (lf 819749693805723692) (lf 62125695672361) (lf 62125695672361)) (node (lf 2056403) (lf 96766418878476) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 46732801122323) (lf 954863182198259728) (lf 46732801122323) (lf 46732801122323)) (node (lf 139650796011678) (lf 954873077803057204) (lf 139650796011678) (lf 139650796011678)) (node (lf 6778560549) (lf 103364025614356) (lf 6778560549) (lf 6778560549)) (lf 3424537)) (node (node (lf 1368227) (lf 116553870114844) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 136355548954736) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 8560081973902582349860) (lf 68727060930637) (lf 68727060930637)) (lf 3391829)) (node (node (lf 26941055131661) (lf 927828389891833886) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 8560054936911655288840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 8707746005082144538672) (lf 7852679219) (lf 7852679219)) (lf 107213658325008))))))
set_option maxRecDepth 524288 in
private def p25836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4638887a10fd91dfe336863907c610f4309877e9e9f3d3c32a4e579cae05727bac6511ec712d47b14f7387c63dc630983f89ddf0efc069447188ee11c4777477f87f21dfc3c287e70f421f4c3fa87ed0caa1aac2ee86889edf39c43e94ee78952110c2468ee68e7f1fcc39f4f6d8fa6195a7b5cf0b0fa11e263f9878908393da6325864f09d93c0e2368f029ecf182c32b4f658ff21dde3e587769ec719d435c4f6180ce04d225fc13b095e12fa7afc10302613d7604f8c4c9e6b12bc1798f34897f123c25f87970fe61c547adc2ef1c913d6630a86569eaf110c24784be9e1b1ab478684be9eab111c7a9c5310cb53d4628f85569e9f105c1ab4f4d82020b8c0a84f4b80ce04ba7a4c507032d3cd63368f351c9112f622084bc880712942014f47891e12ea7a2c5bb0bcd3aae1f48eaa9e8712ec08e87a302ba1c7e3a5871e9e830abc6c747418fae1d0279fc48f088a12ec79ec1311e771e6c79cc7d70dfd3cde30c8ef28c87191c32184ec9e6b39547814f33854a1fcc39f82ba9e630aa468d4f2f896a0bec0b484830d713cb61df85d29e5719f433d84ec9e530fb433d86089e4f12a425e4f2587d2100a194c32907fd1306254879709813c8e1f483fe9e431e843cf4f1f81ea0a5a78ec1311e37054476ac70b0df9396609d811d1daa057203cce59026101de03b800500f13b9625086a08a9315247724e918a3214047484f19895e03040b04f17816a3c5604f8c909e27040c775c3e31dd53c462e185c509d91fc625687f09e1f12dc17b8eef825205a23f8c4bf0f2e1fcc38a87f11ddd3c062588f009de710fc1f18ef28e8b1d2c3a24f0589123c12786c7971e171fcc3f84f0981ae053a783c4a70b361a8a782c1071ded3c0e256864105e61ab2780c451093a131a77ac6411de93bb62588eec9cc7398c3464eff8fce1f9277ec7e90f020fe277dc7850f421fb43464ef9813e15fc623475f8fce1d7a3c0c7d70f013bde1f1843907f239cc7254ef5895a19b476b86ad0fca1f9c3fa4ef387f204c4778c77f0fce1bf2777c15d08361ab2776c4551dbd3bae1fc87810fae1c340a84ee98a321ada773c68d097e398e73187e49dcb191425a854109da19f42e186b69dc7030c0714ee187d218942b684ec8c43186c31084ec8e3b1e8438e470b8fce1c2a76fc4a1098d3b7632b8edb8f3e1e843ed4ed9896a191435c4ed78cda1a3276ac1511da71c543f987089da305140b4418d806a0632767c4a306521002766c08f17f5149e293852508693b2e32886b89d1f05fc2938e8e9d93139426c8057034d3b1e01f80b69d8b1f6c761c7a10e053b0604780ae87fb143c1fe86329d7f14042aa4ebd8a0216b20fac56b011e08c40fa47338e661c8a75dc095090902e628486a0816b02d400380b89d73115c21a4eb78ad607c275ac5f70a02147c0e885549d67143c3154eb18a3e074474247478f8a1d1a757c6750d413ab628c85d09d5712742014ea9812607ca3aac7950ea90eae1ce83ab09093a9e0e681a89d4b00fc0864ea3844a023c0f74ea18a3613b274fc22503e93a5e2ee8e969d3b02040554e9b862a0fcc192429f8306136427081ab00220a7a74cc183001e005c0d584db053d3a5e2af85889d2b01f406c80a49d27113c21a4e918bd2155a747c05d03511ece3e787b29d1b15942d546e38fc21b8a745c2f90ba11b0636080029c7f1f3c3de47b9862a13ec1f983268e7305f471f47058fbe1ce236ac6d50e091a9e26687b90fbe1e9234fc69f08ea1a9a19cc31906713a2628c85569d0f05f4020823903293a1602c81a68e671f8439947c18346069400784d903ed16ce0be85b28d9f1b3c3e0472b8fbe1caa396c17d0092144c0cd46c58d8a1cb23d6c4cd0d9e1eb22b4c5670ad2121273fc1c502fa3a140cc84cf09a239fa742c005000e069c26c81f28e7715ac0f946c98d921cea741c3190092144c19a4e818632012428983368e631f7c3984e7f834e003c0f946e78f2a1b9a73ec6e51cf71f3c3a84e3382fa0124289819898071ef4392c7cf0e492ff62ba809703e92fee2b881f28b670a5c14c800909a606722d7c5af09a216ca5fbc6ed17e31fcc38a40d58a161a72069c0d3001e0352515c8f712421864495424f849e38ca4efc8f700ce2c12127ce370bba38e2124c24917e22fec1278bfc8493277c5fb824917e5277e12d824718051b4e049856b03ed15762ae89d9145a14cc51546d18fb21f6c36886d30ec61c0c1ab8419026527763e587628abb15744ef853113b9157629a8537147d156e2ae84cf0ab52fb60db81af17d939e62588455098d0d9e0478225015d0d6e1b3835b086939de2b885d29ceb15cc0f9456f8b9e15b62b7856d090939ce3cc8e718fce1dfa737c49507ee39b60a78e6b8f0239a63eb870c9ccf123c0a784bd1ccb1c2c731c7e70f3134ee1ba83909a2b34540eb8d3a9cc330dc0eb8c3c8ef31b4c3bc4415883610543564e5f893a128451d4e5d8c0e0a722ebc57103ed17562eb84d90ba9396e09a8e598e2a1fcc37d4e578d5a395638e87a10ff5394e04a81f49ca3140c2a94e4f813e0382726c5930b4613b222cc44b0cad10261f1840908b20fe2725c4a90872122425f4e4982460572723c48b0721391625484450985390e2458e41895212ee22284ba8123023404884849c7f01140ce4e3d81ea0a6a71dc1750319) (q (ReplayFast.packedGroup 6 0xdd41d94e978e161eda737c0470669399e2dd86aa9cb316ec17886b097db3bc41fb47f3893a131a3f3c039007a10023f0c32f1e451f7e30580f90809187630e8ee08faf12ac7f5432b87d20caa3eac4a91e7d1f3e2578e588f97125478946d188921b423e2c3e31cdd1f0e2548e668f8319047c447bb89123bda3dbc49b1e99063627f818c8f5712a47ab47a982fe3ada3d3c1810f811e962778e968f43060475b479583023a7a3c9c17f1d4d1d2e0da8bec82bf12bc0af44c38952130a149c17b05250a560bd829483db05e40f64323862a0c8a192c31506490c9e18a832687f70f8c1fd418b82ea062a0c8c17503210ed625583b487f30f8c1fc43f587c60fd2356c4ad0d59058e257816282b712bc0ad4161895e0582357c4ad0d5d1aae25686aa8d6712b435943bb89560eea1dcc4ab07710ece25583b2876f12ac1db418f82ea063a0c4c175031102263a580888e7b1d2c39e46e18f421b82361c7cf0d851b6e3e786da8eb31f843ac474f8fc21d3a391c7e10e451e463f087ba8edb1f2c3b646f18f961bc237ac7d70de91cbe3eb872e8f1f1f5c3ea47078fce1c1a3b4c7e70ed111be3f9846e81df1fcc07747498e921eda3abc7490ead0cf63ca833c82831e540a046dd8f2a1b7237cc7c50df11e2e3ef878a8d831f7c360478d8fbe1f0a375c7df0dd513363d484cc8f171e94266475b8f5613323acc7a7099911be3c8846e8e0f1e4c237441d8f1a107237ac78b08391b863c7841c867b1d6c19e46cd8eb20cf20a0c707028103be37a80ee81131b8404440038d9a000a363c6c700051b0e36180028343145c0bbc177034112f625484bc9fe7048c0aec4af02b90ca622784a306511ac625686b088b318f422c4f47894a3d1a774c4b51dd13b4625b8ed09e3f060c78f47b980661ee2754c1811d513a160bf8e849d9b060476646d383021b4a7f8c5231ced39d60c08e749cbb060c72e45d78302175a0cec17d0339066e0be819a86630c64198433786320cda304c3ed0c11394e0c08e52832f05f40cb419982fa06620cac17d032906a60bf81a8835705fc0d541ef830207ba263c4b1098d069e0bf81a6834b05fc0d241a382fe068a203c3e9080d10061f48400880b0fa42024385863a0e12199c31906650cd618c8334868b0c6c1a241f7830207da0f8c18103e107ce0c081f2878312cc1e046bf896a1afa35bc4b50d6d1aee25a86ba853b060c14e429b83060a6a14bc183052d0a660c182989c7b060c71e416d896e05b20b4c4b702d105ae25b816a8d7312d435c46bd896a1af27f7c6751db13dd617c8f749e53192c79441f5830207d2758c17f1d612ff60c08bfc9cff088c73f416f896e05ba7f6c34108693fae0ad846b07693fa62bf8d5a822700440894fdf824212ee22284a9026a3cec25d4fc39ed6195a7c6c03700dd3e2e24686fe9eef123433686391eed3d1e1f486271f153ba63278ee89dfb189c30f8f1086ab14dc1aa47038c321c0a71fc4a91f191d462c58e3f0ea13bae30c8eea8f3f04ec79a476f8fda1e843b7470387c6126c17187028f0b1e143f6475f867634ec1a9875f0ed11d8e28385568e071a340848efc8dff12a425d879f0f361e843eb87db0dfe3f0a1ffc4a91e8d0d561f4806b08963f7c20d8417026a1c0438187cb0f421d8c3ed83550cba0c7c30583fe9ee3112c24d8f709f87112c03585371f851c563e887f30e2a3d6a775c49b05c63baa7f3c13b1eb53dde2218f769fcb18f432b4fe38fca1a327f0cf1b02593f7e1f4844b0a6e3f6c32d84190fb21f6c3e587a10ec61c0c1aa812d063e03e42004fdd85ea395a7edc44b00d614dc7ecc1351d8a196a7ebc6390cda126c17186151eef3ddc3464fd58fa619527e9c4af023a05727a4c17d1e913f4607c812c9f9f03e47924fcd8cf219dc27647618fae1d827e5cf3b0259163e2cb858e8e271d2c3894fc99c961e6c3eb86ff025a019446d4fc78f421c0c0964fc585ba1a827e1cfaf0269163e2c784ec9dbf12c476f4fc19db6196a7dfc09f17993ef62cd869e8fe31fc42078fbb881a395a7dcc63d0cb53ede13b819f1a3d3b2e25b82fd1d953ed63b8875c87ef0f8c1fb4fb3813e054a195c3ff06520cac2d64fb182063bca7d7c41b0cb53eb62b28f689f570b740a84f7b89323dea201c45108053bae0848eea9f5304240a846cb80061e543654fa7891e04ec7a1c4af1e852fee0c08bfa9f4b04740984fa380ca04d27d0c8e5013e2b0a7cfc8d9013e2a62724c4af05e639227adc4af1eb53e764ee87008f0b1e843c246f38e961bca7cdcf390ddd1dc63f987708e7700dc057413783021cea096c137081e04b27c4c2f11f113e6678587c69f2f19a479485489f2b11b422e815088070fa420142bf881e103415f4f9387c610f40848617092a0fe2194c3e906513b3e1f48ece9f230cec1ab47c98f961f227c7c4a70b361a722a0c6470a8219a27c6c1211e7d3e2e19583fe8807188c2014f5f887e3d7a7c4c19f057d3e1e08181509eef195c3f2cf770fc93e1624d81011e9a3b540984e57895a395a7c1c1010c2a3de62258f789cd3126404f86ff1cd2053a7b7cf6f0cad3e0630586a09eff19b47734f7187c6040c7b84ee785c618547734f7d8a620d5a7bdc09f029d0df61be84849dbb110c72586171db93c36254848d0cda3c327bcc1311d8a195a7bbc7e70fa5) (ReplayFast.packedGroup 6 0x13ec3074eaf8c163ff23c1c43b0f052a8608e813b020612548398ef30dfa182c385815115620b747574a978206125487f88e51de61bf433a8fae89f705c427d89e70f8b128454a811d027610fc08184950c8242c417987171cae1f3c738866b05ba3e041fc44fb82e2279c08e8f9f1f4213ec33a8aa121fa3c0c37d44fb823a04ec21f8103094212547e284fb152e019c7fa861714fd13ee08e813b09f60f240a787c515353f1621f8103092a41cc31e8f6f0dfa3ebe305870b1f893e8646c863d2072235a7cfce6d0b6e2ab23e2c0c3201d16de08e813b087e040c24a90d90b6e3e84561814f0f8a0c843848ab717e20f2485d815a9cdb238486c88e4953f10fc86d460f820605c4307883d907a2a7c80189f2953f04745658a9f21d241ca565c11d027639b47b88ff701ae406241ed00311c51b1e82989ea89f73e7c1e78a97078a019c27d8a9a8c1f2ab40b8843f13ce436c46d45b7879e2adc1e28067159213ee19d906a823f047c55342e782021f5208fcaa912c62b2c88090eb1eea19fc87a84950206392c3cc8e7107f20fdc27d860f1c961e647388f930f363ce4385879702061f540968faf0836046c08f802b0a5a0c5478584951562236c41e85b702a2053c173809b0d8d16de236813d0d561b2c2db50f5a1ea2ab2881c041015d440687889629e8b09ec7a250ffa0e6236287ed073154143ee280869ea1eb258c16a90f1955243c454a50eb92c643d48758aa6a1f31eb40308002a1d72aa47258799155e39c487550f78206400a87acaa705aa2b2c4b18aa9020643d471f8a9ea1eb0ffc3cc8e710e8e2a022dbc5b70eb543ce3c5874ca1e3040c71f50ef823a43b608187d4a1d73dc455650e98df62fc486850e7a0a20ee2872c08f03e540f681e8796a1c71cfc37d4f8d80ae3e32870c31d0909437e063815aa1bb3b6c7254f1985ea3c6286dc11d05b229240328aaf20ca2a0286cc3071fdd40ce08e866d0c7240ca86bc27b0182038a86ac5191e55434e03385311d893c0e7858bf11e062ac2868c2ef1e31392608e810702623bcc37d845f17e23922867c7f71e054336020819ca19718e432b50c989a207ca863c5090c5d43162b284eca1873b6c22c50c18eb61d5419150bf8a661972841c0c321060eda733c66d1ccd42f606180dea177030c56450b98186056a85bc57f12cd2b2e21f8445159542d60328fde9c031d5c39445cd9c020fcc67745cb8b9a172c27650b38a160cd2858c13b1c9142be09d815ca15b042467f50238186408a855c09f0642310a854c62d214f186408490a585c633f2851c70917e21dc4842d08502b5393e72785df0725428626d862aa13f143c198509da122426e7328f26a1331f6c7908f268c0318043155097811602ba84ac79920131c2c77f9008a12711a41c9509182760542199c0430665423e02c81aa8faf0cec3eb46a78d4e1632846c6752117191435b500b8c82402a844c54d09d9421e2898338a10b10641da508388d6056a840c33f07b941fe2b285aca0fb027c83dc3210ebd1fce22687f2a0f3175462450778e16053a83ac49f1cf110be21783c0a08f027c823507382423d7a838c2fd02d13dbe7b783f89f13019c7c44f3d9e7a3c9a837c04306691b8625681210c821b843fd86aaa0db0ecc7b286aaa0d70474061812f205b3ce48165069886605a2833c33b0186419c8164ff59fea0fe2833c76106ad41960838ff50e8d418e3b083528e8f124c083861907f11b1e3a386c6a05711243058407063e40ac1a9506189020eb282fc0c102b53d9e08e844b06ea030c0ad87190e361e3c79c877702620ed407c84171ece3c9282ec3930eda1c3a82dc05300e1416633690498c7241223ebc0c30fad414e2bf9052a0af01c482ac0110219414e04f8c9ea0a31ddc38d504f9f9a1212826c66d0d55412e098841b0cad41262dc86aa9f8b3f140a8504789321c2c3b4814f08d60e42822c03f015d3bc6778812ca0873e4c30b8f6ea08311a4355503f812202ca81ecbf11e163c0e7818e48a07710744ee8356a073185c0838f789faf112c7eb47918abe13bc29e858b0f221ec281bc66d206b18e4355434986921952819c0c105ea058472a86ac9d8b409c7628fb8a063005c086502f81262fea816c7190eea1f5a815c41902693e26298835906ae0c7c20c8417025e195407c8f88a05318e43564fcf8c163f3a813c1210269409631c8f0ca0470cec1da50218a761d643d84f4f8a623d3a80fc27b01c5407628485aaa037022c05b5019a0221df2736c49b020639b47b8501785ea3e9a80ac11d0276056a809c697090940465f8815aa01f3b4c0ad478386420fdc1c7876d0f051de63bc87cc9efb0cec7be500d8c72402e33686aca0133e5434650078fd21a32802c50f066918ce19d83b88c5b18cc269862ca00710fc30984931edb0fe47798e7108363db2399ce3b0e660a12800c46b076939ce7938e7307f13ffe29181aa9ffb15dc34f4bed8932040c7af832117d93fee32886b89ff3141419a4faf9e721e3c2258faf1ebd3fde22581031ee23fd6778812e9fd7023c05b4fdd8c7219b47ee4ef78c1611621a8c78f06a23bdc18f8f898c16101a7abc61308b13d3677081349e7f0124789c51303393b8679c8ee09def14c432e4ee18f36130a75bcbf10f2e130a1a8c7610f1e14c41a884170cb53a9e33a86b69d3f))) (q (q (ReplayFast.packedGroup 6 0x2e5622581210a82040437e8e711f26441451d494589f62514225811d020204c437e8e711f262cca4cbc60b1ef1264621e9042931b1674351494589f604ec225810100f30bbc03c4349908e0b4c16c81110eca0c44186830709f605c44a2898d127e24d44a3844b220e185c083863d095a3bcc1a4849112720f3c49d498d895e2e544c88997087a185c08391070c723bcc1a48491131a0f3c4c74b95972a185c4cf4b958896048c31e84af133e041c7248ef3069212444d983cf1379251642382d305b204443b28311061a0c1c27d8171142618b45ca8945138e2654257844b220e185c083863d1de60d2424889b1079e26ea5cac6151e662e54715893e9e672644715d10719ef041c8644b958c2a0bbc7154847908e25da5a1c4810d75211e3b282d302e2250c4238af0942712844904943824204744fb48478206125416982d902221d94188830d060e13ec225817102623bcc37d86fd0c262fc438589f905a60b64088876506220c34183813b02b6053c42388e711f242c4250892111f5211e06c8cee89f705c427d8b1b130a211c50288f71256125408186fb0dfa04ec5f8870b02b6053c061809f16260f1458644fb82e2442c27d84a11242284c4e2899313a6250c883843f0c820bcc0988e4919ee3ccc37d4a1396e22ce48298b869257048450949219ec619d432586a1218e1a8a27dd10b221a2d0c09084fb172a28e4490849b05c604ec6748fe101ba442227dc4fb1255443688589c509f62742885c101020e27123b2c2d90eca269416c81110eca43f44c18b1aa21304ec0a787090e1a2fc479c815b01b604b2829d053144a4406081843f027601e23b2d101133e04443b28107199d441e090811d1269441630a90a4a0d341a42638423084a3cba880d03b0ec941a623b847505f641a487dc2fb0d7140ee08889838202333a3b2c2d315e20f8c21e876507aa0f4c87f897b12ea25e4190863d02420f544bc83cd115a25f403384ab0ebb0cec3c4875d06a51d96578811105b21d9431690fb130e184c6af476595e210f41f182d30942230487f8975130625e431e81210a6222b4033903b12fa0f144bd832106b21d9436a9026a07712ac19d903aa1ff2bc487ec11121f7040c66750f5892a04847d850f182763f4a875c3011ec5439e2258067204d2b4e0838ad2a1b713842d647438e3a1d0a0b1d0e702c5434666282a1197543262498ef2a17718b46af4079824601e47f94fc986763f2277dcefb07f142660f7900ea0fb1c94372506b884a131a829c2f31449403e807906b20a636ec10d8c60a0d707ec108820f18c9414e101820518e5403e8078d7b18a208246b6500fa01e313c10a8d70a07307ec109820f1ba1406610182071be5403e0ff81fd18a93ff6078812a9fef37d463e82091b85044e00281129feb01143bec5110339102659c82ef05e228a21a4c3e306921df43c38e710f121b543e98133069a19621fdc11d00f23f4a1a5c06709750d261f1840907f60d2c09986fb0daa1e243ee834886970d2c1a787890fa219627e4c06720d53f1624883f886bb0dac1ae84348a3b147428d8434972310fc225844517213d0628190fa9597080c1078dc493e327c45658f411c1d2b2e15282a91b3127c66d389f11c512a7e54f8aca9543166c2ce80b2953f2a7c1528aa09a8f143411d819c969304840984acb9aa22b2c6a34b43968613ec5a44fc39e763c9a7d7c61709223dba1fbc32107ed1e163c28ed69f43185c47c4f9f8c2a3e063368fc30d593cde31c863d168d3c2631c8f6e9cdb426432b4e1388961e3c79c865b083604c23bfc44b0efd2fb600381f289f7124c30c84fb1de6284e08e8a1295a7124c27d4acb85423462550c2af1a212a7e6a282a91a2524ae5ca8b49148624ac21f812100f2434254bc08f219127ce22f845d1cad27c61508e128ffb0a1c12247458e8a1ff24f2c1211ef1230622984c6909310940b44847a0e62b9241ecc1d179e0374654477f891a1854307d0c31e4d045e08b8aa68a830404098411f8246434208bc11702e2258c24a811f020610fc555883d07aa150416a860f13e223044f480670efe3bc41fc47c58b6a17f23bfc61713c5183e0818495023a183c7798617150115061ea843f02e212541e983cd0a8223044f489eb13da019c83e45418f8a0f54250843f020605c424a85410efe27d44f289e90cea04847798bed0c163e3c4f5477f8276047454b8f03155a185c5508a7e8a8312840b8865308aa1dfc7368f030c161504183830d1fde1a7c35088471092165c7e6483d907a183c4f388db15962aba41ec83d155a040c24a8a9f13e6279427d89e2953f2a7c46d483d820620f208bc963022e43c255ac0650259045e55a8aa88223045c0048110956b040c1698fc914911dfe86c89f48b6f184c32b44fb82423cda08fcaa7023e258c3bf85b702e213ec30789e70c72047481c8a808b6f13ec7ba817111ca27d478185b715a6185c549477f92c6047c27d8171156a12b408184951e121dfc5574f098c1e13ea781c11d027610fc08184951fea0fe43be878717e21c4c784815a956b279c08e813b095e10fc08184950c1e236c5658ad50ca20be435c86bd0cd616d47818ab500ce14c409786fb0dfa1c045f8870b0f92056c0a780d90bcd3c0e24a83e3079e2b041e4809f158e053c1ba846f0e11183e16a8aac89f7) (ReplayFast.packedGroup 6 0x2c4c18f80c30802056c07c857a86f323dc5028b0513be1124874813486b304ec1e783c9161a2c4c04f849906ea0e4406190110ecd01e602784cd02e2127422682d300f203e42008f25063e182c30089f7118624cc090844b0c0a280c1ac89fb079e0f244fe89ff013e12641ba83788c0b0f541e983cd13f627f430389fe8c031804027849d089a01e407c8f2508020c7c266817105a61814305871508b118164ba88e70896250c3028ae307aa0f4c1e68ad915b62b74303c067013e12643af4605889a12741ac8ad9079e0f2456d8f6715b90d66225853100ce04d47ce835880f313340b882d300f225d44fb88e7128615e409d86fb0dfa2fc4385815b1ef6030c56d83c515b901e60b889f90c02112c03c4601827625da2bdc717013e126483b4579889604c2266c7f3009d12ee22590d286f7112c1bd8458895311a41d944658f1e3d521bdcfcf02610de61c884590f1e1daa1bbc63d13c90d26226849d02933c8c0a48f24857b0c3426342958532181c30286b88293011c08641438cae3dac355410b9f9a1802082c09f01bd03a62278ece817f0c1c6a1409b807e010c20040898082351a027c1430692013c16c8b1f162e0b4c57084fb1642124c30981211f622602030c08b01a1013e0a1800305b20b4c58d4003809e13ec0a18ae70005013e001814305a6184c6619003020625d2001c44509f6050c58e848d1e4e0b4c0a18adf024218f427d8b1d10b62164030844509521e5c3cc879b0f1e3ce47a984591f722bfc30686110a5a04d40988105161602242318789052a013c013885b10b20de41bd87ad0216000a044c143088a018442c885b09f62c741698adf0c7a04843cb87990f361e3c7a984590c1a18447dc852d1e723bfc57f81350262041458580270e161dc439f87a3091a12a40d683770f161d6c3ac84cd0dae1bdc36480890f12013c366806d017e03a423686830136042e07d897e8137042c365809b02a503a677f81490d1d02fe34085dd0e0e0edc07480bf0d95022601382d302862b7c09084fb163a216c42c846708ca10441f3810b01121a3c2ee83b3052b0f0c5884089804e052c14a82bb057a0134133825b01121b2a1bbc143161613ec58e8eff091a12a433785790d1e05244bf814b178e0e945d141498e0e05244bf4105804e3bfc3b4848d095215fc0828377071e0c943a687530f161be4337868f0296042c1f380e90e0d0dde231837506ee1e243ad804f067904161c9839506ee43cc192406182860b4c0828adf09761e6c3c7806108b112ee0a184fb163a04f62468e4080c3050c0828b1909f62c7430884bb15fe01841e88b0a80c3050c57f8b19051a13ec58e848d05a62b7c09084451e4e1e643cd87691e7204d4030813d061a23c41e58b1106ea15ec648863b8d0e0e4a2bdc09f12fd04f66a18c4d01ba23c2030c2d302862b7c0908445163213ec58e848d1e4e1e6c79c8131026a009c3cc87690e1625fc07d814312fe026457f84fb163a123442d885911e201841e58b1106ea34ec1c983250d0e1d347d9813d0d8112ee0a184fb020a2c7424682d315be04842228f270f363ce409a806711e10416222814305a606b42448e4b0f321e6c7388eff0f1e3db43098f570cae0fd41fc865d1096213420d86370c7604142bd834f097515ee278853d0f5e1ec43c5874f0cde0c8c2bd86889edb13ec0a18ae785a62b9c09090ed130d3cf629e8f378e921ca2799c0930bad3bce5f88fe689f713ec1a4814315e513ee0a182d905a613ec58dcae502422c6c87689848f87116476d83fe89f7050c578814302220b4c27d860b1de625d408183ff0f363ce40968ccf06220c34677869f11ce03743e18c35074a2b6a779c143024243b44bb4d45842635ca27dc4fb1987437422c44fb8f76040c0a182d312e9050e0a18ef3089613ec30b8489020e3db25c9c4e10c5d27164e290d1054e0a8c68949c5998635141568d1089f713ec4cf414389f60b640a189c49327190478641439de613ec16c910b132504960a1812502d1264e16c82d31326122421c8b929ce712247394f099c020c8a779c4fb06922682757c01703e5392608e82e689f70b6427d910b0692392409087d516f1392616982d909f62ce23e1c439092a027c79387c30f3211ac3b48e7107263abc1fc4d01861a333227dc4fb060e40ea5a3c53d00da2d1636e87b489f713ec5a0c111061a260a509c79907fd1d9609082e689f70d243b28b6d05a60b64088834909f61d9481d8b4105c604045098173168a24847b18675168e11dc25384330d7605bc5cac3bf07b92e4e0908f3c968b38fc5a24b4786220b647b1864b0cea1aec2ce85c30d3e18bc2888a109683040467f4b3f86ea0eda50bc70b02ad284e080811705be33fa508c23f128b091447fc08f03ed1d9627d811105b2112c30b849502123dbc68486351ec618b227dc2d3069213ec08887651f2639c43e987870daa042430b88478896412a3b2c44b167e2d1c79b81011fae333c5a28cff07fe0c4416f879b19de23fc08b878f0cae182c13d869f0b3a2d0227dc3490222112c09085410dfa39c47c9812102021f5468082f117250d2608882d905a61d94188830d060e05c427d8847069225145ca8a131422112c09085410dfa39c47c98a1e9423284450b8e2b8896040430b84951e112e563168101172a284450a86172149)) (q (ReplayFast.packedGroup 6 0x4e06a80030cea060c0be818109f6004c586883e867312942538338961b002c00c80b310fe0ea43514013961a000c7b1864f1fde0a1c1458add00252c360c0800302fa002c00c8ba290ff002c00c84a7016d13ee0c0817d030603540018f630c9e19d435d8fef09f62c345718add0d4617c425287ad047e21fa586c1810006060c0be80d5178e2c3c41fcb0d107d13ee27d8012978f06040be800b0032000c1438ba3847e08f42d380b089f700740058f63084613ec2528b21821a1002587c00b003202ba009c0d50302060c0be817f106e004c6b78d8904b6358a009c00b02fe060c009806f161d143e285850f0d3d29364d785331299255e4ab8531129923de52985311499216e42d81bd036e07045f3485b90b606fc0d98bf291cf239c47b4b1b96362c7c6fb485b90b62fa258fcd85043631fa58ecd83043631f258dcb191b3208446484b19841e085462f48f7809e23da58bc5110c5d2c4e5898d93191608446f84b13962631e41078c589627086c10a8d7e91cf12944734b11868e0c8a587cb0f037e06cc5fa4b0f9b6206c46054b0d961a2c3c6e3821b18c52c3e101820519012c366b78d870412314a4f9c9f31aee31bc10d8dd693e727cc104820318bd27ce4f98d98942f2c3450b8c65040e315250bc20d142d2c366468d95040a3742585cb0b0412086c6ba4b0b98d6080c62d484b800e212a573c4431cd92b9643288671ed12b8e2f48ebe95c3006c00680b690ff045c18947938f2621fc6ec8209192521fe105822118cd1e4e70a8dcd041a321a3b5c14709091d6e6de8d7d040637b23a9c7530eb6366c10b8d908eb7083c1098e148ea735f46fc821d1bd91cf628681988c6b1bcc3d140d593ca0352214c09f01c903560018f630cea1aec35185651fde248438a80030cea1a8c214883f0b4e000c7f789211ec6108c33a86bb0d46159406a875b0ea604342008f75085220fc2ce864f066a174c1e48865000619d4350860b1fde21fc57287c3102910a60fc89e50cea1aec7b180030d461cf47ba8ae70852239c0bf88650ed60a8431a476b83f227947ba842911ce219433a86bb1ec6000c351873d0ed6060480780130c9e1e4c4f9cc91040a375a214c1f913ca19d400186bb1ec610a435184231fde248406a873d0aca1d4c5708f0715c61a844f9864f1616174c1e18e5110da14c471047939b221e4c15c8d649617279457382df102d2b9e429885711cd2b9643b887911cd2b8e43d887d11cd2b862b281f9096a16b42f6892b207e403a56fc511032d2b6656c8905814602744824add9e8215524f2cf751fde279256dcc3b040630da56cc8af0142266a548c8e904fa292a50bc21f1ae127ce7f78f7510fe220447389e5894a23c24c0c041032923c602782da91cf000c7b184230cea1aec7f789210d4603547d6476b80063d8c21484230cea3fbc25a80b5094e0244490475f80f20b6a39ec5650a1a1d4c0ce4715884619d425280d50e29000e186800281ab129431380d51e451c563b5801b0e290ad63c3873d05691b366c28c5f04323692001c8f700063dd456b830b0006239c366875f1ec6108c76f82e91eea013c59a844b11e125fe7298484928735dc15482131bca1a646f148f185ba2194433898b02021dac66784d10e7223c2001c00300f223da495c57103e118d66cf82b91ad5000e7f78f7505b6000c3668f630cea1aec2118edf10f2268443b8675009e12943b5844b024215042b286d50d3a1f7477b400391ce1b347b186750d763fbc7ba8635102e205416d830b00061dac2e189a304ea350a3b5c4a50cea3da4313876b0d3918d631a88f79fde3dd416d48f1891e350c7938d1b0f320a9c1088a168c6b123c36684430ebe3d8c31a8d551e4e0ae43cd8d230f1e071c798865691cf3d8c2118edf05d22aa41748f75152a2a043b2896290b706e46b04859888614cc7e08f268d9b0ba47f78aad06163fbc7ba86750d763d8c219875f10b22ce4440887f02da1cfc42d827504e22dfc53486cd0dee013a42dcd390572347a42ccf751fde3d8c2118edf16f2289416e82db167201e409189a5091e04ec08084451e3921360ec81948f5b1eb44268de903f6362a426c201040e35e2425c01702291eb66e48db9042635ba38ac4230ea61d6c7b480150e290246048809b015d1dae21181491e46142c3ad475f9eea0a546a4475b803a007c7b447598a1a065a3a9c00b001a3da239fc523211d055e83e8e3a829b053422f81568e2b0434010831908011be62218f268def12942cb86270d39116e1db845b1e4d1b3636686d78d761af43278f2a8d9b170c2e28f691e5643ea364c48b1e4d1a0e0218681811602c203cc2d300f22b5a337c60b06511976222806709863cec81343958f6a14f21c8c3bf0bf901e6090807915e6013c16c8af712ee23a4722848f0f861f543cc879b0c1603e438587691e72439c575844f1d9e0dec2028aed094a0c7c04f8af91c8e0e5423583911f65184602284068c1f011402484008c0f137427185d289d3135c00584e9021a18ac7924605824618f422182f30c0327cc266d03d1e4d0dee3c78f3906f50dde22783291d9e182c07c83768723110c24686870c1d0de61bc85810afe2a121bccb0f0b062a421acc48d1e4d01e602782d905a6127422684cd02e201e45728985140a24ac47b813b06f20f3c1e48359161a) (ReplayFast.packedGroup 6 0x82197c32f080d45162798190a0e303e470947798b7a1de23f7c05901991a2604d80b0871f0e3c8a286888e1f15fc24d809f02a61c3c389876d0fde41c272bc79722c2395a8b2c44306b13dce2498f72a2c70cbc7f75063a0c61e6a8b0c45f1e4d1de62f387790771457e08e8cf69d6710047598f24a2bb125c3478469071d456e6a18be50376346a851c0c306ea428c0a95159827604742258f84a0bb027c82e8fb2a2af18e442c515594ba14cc5a751538a160cc2811c37520453ee62988fb8a2a315fc2c188e29d5711347554417882e3a7a8a7c6ed01c54536226809b2241452e0508c9ea2931b8c36c505197ee0382257c4af06ea030c828815b08221c1c38b514780ce2f328a2c31f0c163fba449c1071125450e0fd8d988aa714042a951418c261a3289fc64f0d7d403617a900ca0d72fc4785906aa27b19d44c6513b80824362850c4cf214144e626a84e70c5544de29381a8a26b14742a94d6989ba0c6c271831d1ad13dbe21e8f6ea267014c06650878092421a898c6391f5d44be26884d90aa944b6022819a9def019477b512b86de156a894c04521cd449e07a829ca24b3fd47418feea247068c0d2805b0a4d44862268eab200a3d1a88fcf0b1cb144761828d54812f025c0fb50db89a6436a88dcbfd090944660be81810479445e5be82f316693b1603285331d8943462ed853311ed3fe61b18ff88fb714cc32d90d10fb53dce21e8f72a22b1e3c81d51138b5e356a7edc639023a3f6a888c91105e623f2887c05300dd3fee17c8ffaa21b13442708628a21708d42d75109844a3faa882c11d217143ce32886bca1db14242858406967f031459f50e98c2a412a7e3cfc70fb5439e286819ca1bb0bd47cf50d98a22066a869c2f516f93e7e31c8f9ea1a33b0c7d250cf8a1218a2864c719219d431e6eb8dc5041e35da85fc3071aa5429633a86a2913712cc19f889a872b0cec828433d867a0e5284ecb2d00ce23f2849c1871b3142461768002a097110c793879b0f1e3ce4825508f8c7a3de2840d08106e52e4e2688b928657113c19550899e76390283bc46d02bd41461ba80c302b641441da50718d1e1174849506ba05211b47e94ef788963bda834c9f51592030c47250658fca1a22829cd8120323702827c1f309a206727e2c31b07d610d2526c5830bc9255e526853712ad0ad615a8fc498fb31f41f98c2c9bbb413c10c81ff1bb9413e6ff820d1b7d30a66188c29042630b26f7cdef1bea0fcc674481f80a600dc039481d903a207c01048339eca2cfa418c83110660082821c16b02da11dc8354faf8896041c7d743f789220fda0c5c1bd0315316610f8c5895cb194457244cd891e133267bc61919ed3ece24c8fb2a07f10fc83245418242150281ec44b1f4540ee22590be9d8b112c7624edd8ad63b72813c03900dd39663208e58a03307ec80c4fb988963ee21f3c48f212103be1f380ee867b0c5c19e4f8d839e3e32571c51915c52f1e02d8bc6a03f01547fe44fb811e13ea426c03b1099404604981eea00704a48384747887e1d1a0c6c17503191ea611387a89d4706047514fad844e1e827a3c44d1f593bee0b890689d27113c7a348a1a1b23bb2422c1091089226e1f48e92912b0cec1d947039dd611b4381486380ce407a422c48908724272421c843108a22542c188a090bb226c42e861310c5226e30b86151135224e30c8efa9087224c2bf85851085224e449858110813fbe226849d1e4535a62e883c0980b003426a8bf983b2066242dc4830d451d2e42d8c050e9635a40dd8bf89fcf061450b821d161536b616c819a980b216c6028d7f036236b27ecc1db1e813ec622884009dbb089c2d64795811e1e525d1c6391db9159e5d185a90ace1ada7d6c49d08013db604e809f13d51f2e2a390888d2310fc3e5468b8d16117434847f182761fc27b5c45d08da3d0a7a9c1ef03e2001c7a94f6789b207ca7abc18103e6138c01040b7801602da39ec0410e793d4e268819897532ea45d34bab811e07ba5d4cbab03f62ea27a0c5071e7b01040cc4f318a3e0692783c1d51e0d3cb636e87269e3b0dbc0394d899b120642149c51f035103ae2ff80eb05253c1e28f805703513bde08e8fd89d9f148c0d24e6d80b2068a729c55f0b15391e02b81a69b8f015c0d14db180ae367e28f81a69b170bd45364d89a0fa02926bcc6e701491fc633687f083db158c04081ec9adf073c6b5c0570a46069a6b2c04d02ed062e27985e10a2a3cf40c54d638bc2351e28a853c9a7312cc25a85e90ba916562ca84ec8bb312cc25a85710bb1330e09d848f029d176629185d89927148c7424189805a062203ac45700e9322e01783231cfa029a640c0291c7531e62b582271d51316627c8bf318a7300c2c54c0b8a2a13cc79e8bf297eb159429185eb1e592fce0168e3a89970d9474143398a460c640c08bfb1f9a001c04a809706721212264c4c90996162a5f3c7570dbd2f1e21986b70d72148c16781aa8d0300dc3404ba38aca16a2587c451094a188c7914b0d894e413a4f2c5010a1219a24a2c44106b1248622084c28ff31fe43fd87771e420ecc2058f2691cf31cc6bd821f1be520fe4a281f0866b00f4282836906691c562b5850d045a16b227dc22b008202da0a1c22d0eb1004e31c8142800727940018fef1242004c4738f6309c61c5206ac3c50ba5)))) (q (q (ReplayFast.packedGroup 6 0x410444a476f8ede1a3a874c49b020243a2803c49523112d0e3c0846d200d10be5a1842ea37b027c84286ed217946ee01b8071001e02c28dcc31f208d46de5f8905e829f1254081814ea05705c476f4fd19fa240aa8c7c4a509093f960608fe4a14704ec04f90a2a25b421438440e580ce03926c5c5050cd114761d1868288630efc2ea442d9b16275a213c51122591086278918e86c310b42108431084e14740f383610aad46d609d80c31cb544fe0d28ecf227d459e7138dd7223f097c6da4fcb9f963c9a80cc6171edd25fe5fe856b12fd3e8657b8c5598aa2e1242ecfa110b91de606287789b2b3e84502485d9b2a281a1dec85d07793e867d08a430c3228e27d0c6150c2e28ea77bcc3d01ae2f8a75cce7d0155322e1a78c8a9b2b184c50048a5914a343a6c4c21f09f236226bdc20d1ad928ae2679166914b34941028c3c9133443480e4861945635ec48343bd9132218430c88a4870b15b41de83849af7184c7d0451b8a663bda19bc51b0a3a0d6c19b84510ab515562ab85550c923ae26b8cd71207240646dd4d719af636541008d70a1db10fc09d810907f543060ed8f4882c70cec06181629f5312547d441e38072078c887509389f2087c5f944178ee23c2c20b506380720452812c2df21253bc688f87969d1f110c8124e0d80ba069a6c6ce251b32081c6eb45998b3213b26c3c4410676418a3f3c49d0fce448268cc1071de133ce18a90c099e3191435e4cd7a1da101c79283a9089e41ba489c51f1d09233e467806b00ca244a66ac1f903dd0b262fd835d0ab50ace21282c9055d0ac615382ab1a310abe74781a900b610d2152c00f000e01ca150c2a5056633c415782a119e50a9615282b11b2e0aac6c342b185460ac46c642a599aa335c1528cda99e30acc67882a919f90ace15982ad054e3832585c00f000e01ba50bca17161608841058c4e86d7177c729418f8cce0dac2ad403189fa0acc018818e9e5b00ac796806ca36713cc0c743bb82520eec241816e9ec311247b051b185f6000a778cef1059942163b88bf1027642128d7c1b1037636ba8d6cccf054e35228d5d1a721020f8267ad1ab19ea33741518d8e99eb0ab41508cf4a357366467f82a71c1d46a6608834f1c39469e22b845507c10e0e1c183c0a34b004400b80d08c0f1cfc29180d30c0e17542e98ecb09a23caa8d1c5e10bc638d2079c0f3028d46861c68c58a33f0ba434f4f2d9e5a063276dce430c6a0382574c6390c7a2ba232ac4430a6212f476d8654804305f4010819aa1a300ec809c50703350fbe1f783e902292c0e34d901291ef434447b853716054676025802501ae01b28cdc1e300dd29be04981f691cf3e4c08487870e260532207c8e714dd0d5e207841906ad45c607c9170a33317248464417882e1aaa318c00f034d18ae3188fb10c55465e1149195053a005c8274f65837a2fca473cf6511ce083c1088c8c91cf3d9463d821b11cd3d9610e821f042631ca537cf6514de314411088e694df085c5374f659b02316c10a8d949dcb19d47724e4f8ae607c2383c1010f9d1afe25286750d391ace079810c88230fa41f68630876310441d887068777194435f41618c8a39e423a85f30d6d057e0b0815f0832106c235846d07763d94359471f86ea030c24c809f0276056c38f87170e361da43788e4ea1370b1c84d51958012001c11481f309c20a728c9c02509de0e348c7c34f0645426e0e381a2a107042416f8c2ea0ef15ac7545001891e3c9a74cc1030f9d1f862a585451e5517663b88bf1231d102e38d909b0eee102c1dc457581862fc43b8900105da1af42da908287ef189422887e0859b10ec1fb40978aea025a14fc2cd1d320a7c0fb409187d20242274c01d09d10ce62ec83389ed704847c2442f885e1af220ac2f5082929760328a5c98ab18645b8441597e2315420a47ef81261fba62ac0c120ed1c7e061871f076d10567858bf105ea105478c4a6f84323152467c8cf00ce29ba197c77d065e0672538c31d06320eb23fdc66d0d1d1c7646a806714e1117e17a85bb1ed61abc3fd8f210e3a390422f8fd28c03111408e82f30c8218027efc06b1fbd40063b88bf1018605840af84192001395e7b5811d088618e48358e56a1c30fac8705071841237121bec4b306f9247e063891e9e9b019c7a64351888614c4261879b20e20d428c8c74f0f610dfe1bf81f2a31f030c8414f4f80ce3d3a841d08308320ee2431c0c110c5463603380e2a317194417c86bca10b0dd406190848983056c841845f0ee2130284dc71b17e21ddc3cb845aa0c7418c25e4cc3891e426c6614efd8cea1bdc77e8f291e21462608183f8a30f002c00e810ca1930dec86451859e4a101c2278e82a30712240838617209546061038d28a2ff346c0d78d229ca33ba42a98e510d3945f610f8d3ea2f7144c19b51798ab6255c6ac5177808a06528bac10307f545ce3858f94a2e3182c755516f827604041fd49c99312041c4e4516d95da0f0c5774f8f8cea3e3a8b5c14b18993f9617a815e9f3b0cec1a9477b8c2a3f92099c1331f3a3e4238fc77b0e3e056a8b4ced51f493f7608e8fdc8e231c44347516789b216aa7a1c4e50b55396e08e8e5b02b5224e2498892938f12347a145b7887a16da491c9c713620c844dd49179246245c190891ca2c312640518152a0a341440af402189aa) (q (ReplayFast.packedGroup 6 0x3b7c56a83cf016a238c04f83c9158e16e483c4abb92e215fc2298edf079e0f548894aa58b7640da4b8c3cf15490de61bc88dd879e259c2298edf12e20f3c1ea85af1fd225b21bcc4531dbe0f3c1bc8e3511b90de62298edf11ba0f3c05a811d158204ec2298edf0fe60f5462685af013e356c55e8abb087e3bac1bc4ac188a63b7c1e78ac107aa23741e48ad10e3e2b1a46ec3cf07aa16bc46f88dd22a2356a71ac0b51eda313269ec111199d0a6e2dc857f1c6905e614d81789a5b3bb420181169a5304ec693d12d1ef534962248f4a9a3b0bf48794d1981860cec08e902d1ec134561e78abe9a1b183c3be4ca98c163c0a653c449194b019c8334c45892a3e1a57fc13b01822bfa620c13b0d2130ee005918722412f8e176863697c304ec1f38ed302b92f7e0ea8db08f8304843e04bdd8072415a5e7ced51ebd1086015842095ff09ec04f905095fb005400f812b1f8929463228cf121aa1ae2527c2ef0c6d187630e866892d712d4767912308fe422a2b4c2c71d9d0cb61d090b286570fa4587862308060cb434f86b30ad20caa3a1c2f30c6d1c1e09d843f22e905e60bc895e8e0b11142a046c1888a193e0908fa28c7f04843e087431e3118de24d82e30e0d14960d28ecf0a4a1af2308c1a51d9e193c753456f82da05ac219848321f5116e00d801f028e438220ec30700050fee3ac8adf0d3d0f960328fe08537040414d43b782e2279a1d3cadf0c2206521c4c44500ca09dc06280e30dda1bc43b8879d08b50cf624a8e9885771264851429b82062a22148c0671a3107ae09d811d1f0906a609d83fa82f3041c080896a82ef013c18387f281fb14042f485aa81d715942f685ac80670e8c7fc4027890a19d42b740238046009c10682010416474c2bb81f9006646046a58d3703ae38ca019cd1b0066310c7308e328067433474385131a29008e013820d0402474c0fc80330046346c0758c3d23be34f2075c1d721823a1c62240238066009c106820123a607e4011834f01d603f4743819500762f2207ec1d703ba2f8a075c30b1a1d008e0198027041a08048e9802301d6343c7438c3c81d7008c01980270352083474380eb06063102077c2c71cd903ae12d826304c230e46248c931839008e013820d23a607e40758023005603f40bb80ef186e425c12e8ca481df03f40bb820d03b2097407740fd841a08046878be3039203f412e8d1e81d7009c10091d301d6145c0bc81d723a603ac28b81cd1a1503ae013820123a603ac0bc81d70353474c68d41799a1e071c68f417782ee2f7c0e28bdc82ef073c0ec8d0a81fb07e46878c3d195200ec84b40eb835a009c1068563040205e48e981eb04ba097c12d80eb01de350c0ec8d1a81df07e45ee8bc9179e010484b40eb89ee0c5402680eb0f5e1ec43da872b0f161b043a786dd1aca0f94210832500da0484148863f0b060e2421f80fd01c21bb4378877101de0edc230833d083903ae02684f7062a14fc29e8583084233cc3a687570c6e1cac36086df1aca01b4090829101c20aec3a086ee8067009c1058d52804f474c2bb81f91a1a009c8e68d290082085c69281d70329009e57e8d2b09ee0a6c8e98d0d0aee07e48e8803303ba075c0ef8be123863494696802723820e9c8ed40339a6213dc1a381951d0e065c0028009008a00ec61d84cf09a6141c65f8be1071a34b41f980330e9a1cac38281771a62293c0dc8d1d03520adc16180eb1a4d293e527832914a10e9e3d88cbf00820e9a019c0331d352bf68e98d0d065f01240fc8f128537474c686832f03ae0a6a1d3c74f074d0a6e19791d31a1a07e414d90c11a590a6e8e98d0d03f245dc6538be123a634340fc8e331a560d3c65f898118760e348c9874d0e5606540048adf032e34c426983f315fa05de1558d2705360adc1618d1d009a145c0dc817695fb2bfc57e84a30c210cbe8e98d0d0aee07e48e191c1008206540fc91d31a1a15dc8e191c1008234943be8d3109ea329c5f0832f0e72141c2898d2d1a5647841d3c02b069e0c9421083f1070e045400b8ec6865f07e48e98d0d0aee470c8e08041194e2f8465f80271a563a0c8bd83a7065d009e0fc91d31a1a15dc8e191c1008234943be8d3109ea009c8f0c7550f6a476a8efc5072199476e0d681c703be34746968517069e178c29e4027804e07e48e98d0d0aee470c8e080410efa34c427a8e9b069e077c6964ca7a3a634342bb81f90076476c8e18d25238247740e48d1d04a2425c65351dd83f200ec0ca51dba3a634348ecc1f91099015602a806ea3af01c48eac00f015d3d460e88f50a3a7081c69951d183f22b7c28890cd23a2075c8e151d183ae47028e6d1cd187e30ec1058c46a303343468b820b1a253af675e821d23013af669782031a9917de2fb8ebc97f300ec5fc51cf807a42ca4dcc9b91a1a086c69449b984120814689491b9236027405089b8a39b473469782091a994736110820d1a51472e45686151179246e48d80a3117547268e48c3b03f630da8e4c21103fe34328e3c4e10b6147160fc80b4a387470c10c820d1a49470e69781ff1a7d470661e8c47040230ea8dfc4511e494626090837a9c0313fc1928e01031943e602c80d080c7018c87c461180921842861c2e913193e5e3228f969f0310f430986391f011ab67ca86aca083430c37c4895897a16fc3cb87711e16) (ReplayFast.packedGroup 6 0x21d4258887d10e20c741f584dd09422acc0138d151111043e40b813d10f22ae443a8103001a007c08783191a06116c1e983d50535116e06f8871105604f443c8775111218e440b8ab910ea040c24a8f6f0c16003400f810f0632138c26e887d0b9e16e422d47898c26040c6844775902e194c3ba888521ee21d422684c08eeb205c25b831d07d6128455c86751d9621d42428867092a040c09c907321ea1bf4305870b1f563b922ecc0c51971116e71c845b1c5d0bf63ba87f7095104f6415813d10da0bf4433865d10050bf609e886d01be205c1ff87970ee2176431c82fc8bb321c409e886d102e0ffc3cb8771091e225417ec2fd111116f631e81210f11130618c800d003e043489c8404827b037c2218871027a16f42ec84c110e918ee0818e728bb3221427184d5089e205c1ff87c30f2e219c7858a8d15ca04bc44445bd8b7a329c43a45bd8886130675e8e72827b21c409e887501be185c42b413d8c160c642278ca7065210147918817110a21bc07c848707fe0dd43cc87691006238c09e863a85fb21c400d8015100603440628e5105f9116e1f98d0688b311643ef8b48825f16fc81b40df825e037c415440d90761ffa06fc0df096204bc438881702762ae443a843f092a040c206845b100619ac2578fc910de0f3c436440d902e2ae443a843f027612844428eeb10ad0dce3228aa3003e005416a812a853721b4190886e82bf01c455f413d902e027c437412f910221c427184dd09aa037c22a812f02e23bec8158e790b9e127c2d4813d100a202c404829b100d04f6006801b02e239e424f80b110de3d7440b412f902e05c4780800d00360f4c05883d5063221bc401886d215621d206fc879025e220443888030982037c442815f1056222432285750f2e04f20afc15f0cda20b42df848b06ea1fe420b86ab0f2e103479340df8b7a200c25c887106320c6c1ec84570a9e0dcc02f80c50cfe1764416882f091610e44068f27013e1e8c37980de8bb30c64587867f103a392c40787970f46206c2ec86f30b6a037c071809d04de2b54420481d903a46f4447480fa37a392c3cb87a30bb21bcc2da90bd01c602841378ad5101d16f625c83dc89832204097886f091639043cd8f390982221418c8b0f10ea10e425c85bd10ce2a6422b83d88b7b3af45a444c1891a21c4401886f102e111472087990e161da473884c110ea114454c8867216a0b6441c44c186ea027c081900707261a1c0a6415f818e16fc17a840b02bd04be440887110062b0443e8e9b10da04f43cd8f39025e20ac2de84c0825f111422b831906362a6443381210d8220e42a8837300be04bc07c8e6910ea3af608188169d3712e41a383de9d33038c2f083b895830f444368ac1102d04f618c813d1d312b06401848f097a1e6c79c80671d0e2b0443a4e999c96221458788749d0f0c64006801f021a39a62518fb09a2b040c68a4e659d2e1e62730c11d0276437a728c5b50c6538d61728c2089830474061840b098134b62478f86955712d45554d158b72341a559c4a109622aca44bc613112d2aae8d88aaa994f113c590c4a50632003400f8b20980716d48c54ad58b3a17f2563c613158d2b466eb8df7040238921ddcf471fea3fba17ec2fd07752b1e3468eff1fa920ee033806510752b16006801f021a191425a831908a2100423a86b921f60be457e4a179fce285a417c319001a007c00d8015105e2c3c41844af823a12ba55fc06717a9207618c800d003e006c00a881d161e209255cc319001a007c0868f4695673bec555c67508b52a8e25884551f892a760f090d095373af48c04a998c922a3625b81291f891fc617a87f08af704ec2bd90ae950f11fc23d84348b13157c27c85891806320242dc47710b52a168b4814c9507183c8094969894a3c8a4b2c11d194d258622a86688fab123c42c841b0fa9236670e8d030296325a46bc2e307fe040484a47d182ca44ca25dc22317f10ede06c8bc8876b4364334439586760c841ba8f9d1f6a0ed21bec4a706f90dee1958aa8865b16e420b432b8fa22abc0bc83b7065a23644b08a7f023a04ec080832b153a112c7d286fb0dfa2fc438590b91ef62a6c1e28a98865b0cb446d432b91ae0caa196c32d15560cb425d813b02460f541e983cd06f62a0c5428395150d0dee2508123065a12ec1ea8117089a0f4c1e6813b11ae0dec55148d7822e0f4c1ea8d2d0c463c7c892830d13e112ee4b683d5079a259468c8968865b045c2ed832b0976258a195c4a1022e12c46968b0f0c46011c186832b065a1a7a25dc13b0246235c54683c9078a12ec551cab3157e04047348f60951b048c5468ac51a321c7c5634a8d889a12841bd83cf097712ec551437b8276048c080837b0e321c3485c8f7b1571235e2ed8123151e12ec54183cf0792235a1dbc3b702f11f4655787d11eea2ac24b7c6751ca112a619d85b9095240d246bca8d11ae2a1438f8a86882b1054033914e91c3040c69247d182f2045c1db82d505ea238431c906b0fa21bec2258fa522e2195a470c11d12de2a3c470813b0202105437d87091a4a3dec563cd15156505e63f981791a792b06081812c957b001c0ce4abb82521944797497182e21fca471c09f1c8639940a648dd823a4322353c5e50ce219cc35344538ece0e4a1bccaa307aa2aac46e83d506f225c455d8efb08a6))) (q (q (ReplayFast.packedGroup 6 0x14861ab82fb02321874171867b12120b5416c830d06220a6459a8a6500ca0a0c6f68de718020ae46e38da8866f046430e82e306ae11d477d8e7908aa0b544638a0b02022b4c50f830d06ae176c19b864505b20c44183866313ae33c403282830a423004674901f150d18962e586250cd136c61ab861d023211d4070860b0c321b548c391bf10e51b5608c861d06ae038430582e30bb60cdc08881010da9235e23a84c68fc33d6c56b435786ae2bdc08c87e115e6110c30e847507fe1e643cd8e710f1e1d8479c8f7115e2235c4fc8c55089e2bac7c488e898ab2bdc33d8675090611d47599189224e0b4456b48d786ae187408c8af70fc22bcc1ff87991ce23dc4578879b1e7219ec33a847515e62bdc2218fa501f23acc227835115d5219e474903d0fdb01e452547e18c3a046433d867508ea3bec4fc813b023a1e243f088e9236e1c223c4caf7022218b43c48af08fc304ec69380f911d23dec57683cf078a2bac4338aee86af046430e835705c6126c335815b0c2a1a343f687e91d861e3c080884682b72de40808efb144a04ec08e87b70e121c345f88f3902b624340618d2516ce0f245a8435785c6126c33a84830cd61f8408083ff11ae1e643cd87a30c1631543858eff0ec23ce437983e70d1e1c14512857f16720bec0948b5b02de0ca448680bb16a234948c680670bc60d5a3f0c66b1dcd187630e87e1134236c416a898a9b633bec49b88af023e1c6c3bb86f11b62268c16c90d700ca252a3f0c817102a0464246861d12ee191433d867d08fe12d43f0829913162b4c4cf845105b2252c891819f1be6268c2a48f970c4a13b4788852906823f7c4cc4df384f2348c1888dae8fc30b5430e43378c8a11fc23a84b5158a11447928f230cd2052416c80470fc2172c07883370aad1b5667f830d199d18764bb861d0daa3bec4d046d58c3a268408c86d5133e457c49b4893887e224a36ac9a50daa24da3eec30d1c311b5623a86750cf6349c07c844b1f4a1b543ee86fb0ee2046430a88af1b62268c81d877b129636ee169898a9b630f4c1ea83cd13362664811899c9b170304457461d8c3a25da168c2f90ca20b448c54d8981f23de230ec119134a185430e848d0cf619d423a904b0efe03e44c58eb3089e26647c582d3129535a68c585c918770be4328848302520b440b791a51cb918764bb89a52306267a08cc6750232269a2e5c5050a063c8a1dcc7970f5504662e581191ad219d41dc45cb8cea172a08ccefb1ad2046430e867507fe1e6c79c870523162cea168c12905a205bc1698c92823319d408c85cb96f63bec5138d690b9630ec16a8b849877047409d81010af21bec5f8905f121d172e08e81011676243c177857b03522d7422483cf16a504c61e485cb078a30ea08ccd6902621ad433a848305ce046408e816f144d0ee67248a26826302ec1df85b5088a040433a83ff0f2e1e6c5b487711e720ee420c81309ad319d457c44bd891e12f26a7c26b1b69349e2268eb29a2b1cfc6da4d03893619ac23a870b1dfe05447e7868c994b09741328db28c3b19d45bd452188a219142418475096a148430e4c8d822242b263ec0dd015908be11787a098ef177c2af838d0b1531ce0e3856898b70ae44c54c4f83f224aa114c22912552d2629181a715cb003c2eb4ad589de162a566c1c91c8d13263aa87bf0f6a132429e4ac189e606cc28b853c957f17bc5ca4aa38a322a8a559c6190c2a2b32544ca8f0c262a22551c3ed07d614048624a998bda15942e94a8d8096036c036498d839e36c21f7c03f07dd25860fe8c8c923f247c4b08c61041631ca4b0c221041a36ea48fcc7b1b8208246f948a5914a084410c81ff1ae922964528c5b03f631aa452c2010426313a213ce83084e3c8a44bc4cf09a2174244ac01500360332326c64d1d41223e63e8c769113472445248858182247a198c331213e362a43ac3cd004d037e14080de864b0d3c192487181160efc87c486f8be62e52159c4330565104e0168d888763104c1d8460782fe181a3ffc4491e9918ee01a87fe887310e431d486d88962d223e8c0930fa1219e2248fc88adf0bec2b74841806a38023f3c44d0fcd20ee1088f64864f13fc19348398c8a258207ec56501f920be21f9006905b35a4013481d84663f6239ec23b0e790fde25183f6901f0f14013480d878e009a223c4471e9d04ce22481329017112c7ac478389221e0a404c4a113191fae24e914c8edb01140864327806a0c9a388c4990eda11ac23487111f651db624c809f072641743b6846d0fd61a3a403c11d1949201601b90969007040c4c447ff89fe3c240c647f983ae08cc52447df89f238ea3bac213043230da2e6c5cd1c15116e25382ea828b40440a2416b89f232020a2c16b028a07ba14dc3010249057e4a4819f12e904f66908d3704a6353a087c897113d038624788d681bf02740704027804e21e408780df10e204f440b4027804e0f54087815910e2006c00a80cf10da200c061800d002a057a013c10f01be21c401380f9053621b42238fc910050a6e40b802701f2043c438813b05360f3c4378d2710050a6e08780df10e221e409ec44320021e5c5f88e60804f037c01388790886043c40b90010f2e2fc47308870804f205c18c8f4710ea037c32984e709aa009c44286290f11009e00d801f021e05640a383191e8e) (ReplayFast.packedGroup 6 0x30aa4e2cdc318da08646f048e791ce07fc1068cec91cf30b41008c30913707c40f784d1157921f66868f2290eb07ec1008da490e707ec1088c6e906f20dc6c2486d8aca17a475645758aea21b410f8d7a90db31441038c6090cf0bc456b4829905235f2432c59b0169215e3b7820119b1211600b8009015d20de6e2820518fd20ae704821f18fd20a66fc82071b79201e62f8d8503fe35da3fcc69b0d2e25fa3eec4a701691eee3dd8d9b03f637623ddc2011a891e4628890cc8f130a6414b84e11d5d1dde1038cec8edf3394670821319a11c6e04e88e68e2f04042258a848e0309bc36682130422327a378c06713b11ace6648ccb0bba331a33dc05316160342312ca7b0a6229ca30ec123021215ea216c0bb1ff5032e88e8305050e032c216861d0daa0b6a30ec287223a032c182842d0ca219ea065d11d050e1bc406582d5029729641788a6c81974474182828b050e07e416d81291e1e3b440b680cb02961acc165862482970c2c6a9828703f2333c30e87f9189a052c4a540cb819601642ea8d2304d2357230ec30b060a0a2c143861d0c491ace08886b303c60fc40028045008e2f940688d1b1aae226c420855b069e3562378c2870de22aec16d46f1860a1b56322867b81761ae2312c3051aaa348c12d826904ce34cc6ae8f33195518760d181a705860b2c29189c50d7a294c52b85bb1ab9186e25184511e450d2e2bf834a8c1311740094575914a36046e0820518f515be249866d0c72184c7f185b68a93470c8e0452989364022290cfef1cde3aaa255ce6b0599120e1868d4288ff014c1df841088cf1774729446189ee00bc191442f8bba1e42208c09301a1102e27981bf1c750f9e30d860887cb104433443d18046311c69782051a2d0ec628381db0aad0e4e0e58c92869711ac236876f07250cde3ee8d5485a338646eb825b1b6907ae6fb8163997204f61288db48263001482a411982020f92082c0072061030e30c81090f7502ee05d80c3023218740b1810516ee43a45bf82d50eca2cda082c0c3017621f40b1861d02323bec51191590c6e2dfc17682d5026102ee05d813d10ea0f4c1e683d505aa3bec0b1861d02320404082856f0c6d04164638a0b1432287450d81211a4a019c0628f9b020904f605d8645027a058c30e81190cf611d443b887905aa2cd45278a2105f633c47888ad316da056e2288624817704f408c861d02c60b8c24d810102b6112c8ac81eb144202ec7b58d69166902ee0ad915909360b8c08081eb14420bec48482d10b920f2c2178d1d169a02ec59a806710da0f1c3808b590de20412168c49b05c604040ad915903d624245108b6305a22d3419b8b3510da1bf4385814d013e0f445ac43379876462a168c46b08ce11842258067067604b437d87710b7a0ecc6018b3483d7112c77d83d5079a231c50c8a1d00ce12ac19d8fe1025a119c23586fb0b7a1dc45058c03076504f609e81630c3a046419b844521d219ec168829903d635a4512433782c6046430e90e9027a0cdc1d8844f16a243a424d82d3167204841a5890c876304f40b181190c3a43a42228337093619ec33a84751d66449c16882d316723f0c38242d1888a43a424181eb144a0b4416d413d866e046430e816305c619ec23a864508a218940808ac5027a05fc8c382d505b2219441b819f197a0c3466f43578636009c44a85c9078104f616a8f1119e20b641828307060225ac09e433782c6187408c866b1dce0d5c19b8b7086af18740b1811902020b8c19b8357143e04741f38be10e120bb45f88cf11cc217245b0435782c6046430e849b1ad22ccc8448704866f1864782416382c6030c57a861d09060cdc578835715e60ffc3cb879b0ee20ec417d8c550846109422786bd02de2bac2da85c9017618cc57743b18c3a030c57a8163066e2bc41ab8af315ee0ffc3cd8f3913f2047443343578cf619d423a8efb079a349c4fc83d311d22bbc07c8d2915d90cde0b1861d023219d41f8878882c7030c57a885710a6046430e849b0cf615240b18af106ae0cdc57943579df620e44fc8ca911d10cde0618af50c3a046424d816315e20cdc4fc82fb19e223a42da85c915de0e243f64337866e16d42e48aef018e102c730433799e2462c176910115ad058e32288530cf6215c2a4867d08fe11d425a845105aa189456b84ed1e2201e46788a4b22460c1c2948e7906822bcc7ef8aea818719ec33e847506ae191419b885310ae030c4fc82fb19e2058c22882d50c4a2b5c27680790a46292c0cf8df282c70cdc30e8af10222040c66788e904f60c4467740c386ae0cdc08c861d0936148416a88e915ae0bbc09d866b01862bfc57640c39fa61c6c37887770e2e04741e783c515d62bbc224806702c6030c1d88e99100d148630e833706ae2bcc7d382d506e70bbc56b43378c3a0cdc08c863706ae0cdc29082d502b20dcc2b7c2ed026333c416c861d02760464171849b020204743db8fe119ee1c2409882ef11f904c622a84750c8a19ec032857514c6298431281308a430d5c30e833702760464171852110ee211443984511a06284a290c6d50c3a0d5c08c833702761edc3848bf105aa3d6c59a43379b62148419b88771df620a2290c8791df620aa19bc3571b62046430e82e309060cdc51082fb19e21484801856f166a1cfc16c8a65033e09e4690830b1a3d)) (q (ReplayFast.packedGroup 6 0x10ae1858482864b13c419242b388560aca2e4c2e912bd102e014840a88c30e3423045c580b2426a2e1c4f3107500ce021803289db17142e185c9004e13b25b8d08d0b8617148cc80270c4111662258458870b11cc1c245bd889616f242ec65310b920f60839018885f145421743b7907a3bdc06d83b696df12742268245047e023c34445cb8b9644d25b0cf3f077516662df85988ecf092c6eb46bf88d61eda334c31b063a1d9a1f3c3a11c49056e58783190806188c25284510c8a423433a86bf02b619a42b28ee91e3e0f9c8c384ec96ab2dac1e48b548e1f0c7c69d434b813e0d2c3874b4b84ba375a5a1c25d1b690e5621d839496672d4420d8d24818727e40618a268957027c255491981462462578c21f187d12ae255814c94c7040c67f4a1f873602d24cfc46d1ef524fe21a85271c191a4624a8691168620ba401c10910050fe63c283f88b4b14047a845958b4a1652419c13b14491c7e096806514d11c466628d4b07e63542370c037054a02c2354c23f227609021abc31d06ad1a1673183588c673cac84546258b7e20cc81b4599818a18ca2b3c6fb0dfa3c2c3858f9520910bf617e87610933112c0338f7c88a73c84721415182a2267a15dcbf105ea43c20a8ca63057612840a8845302e2230424c445394c605445ab8a1f0ace0f5422983cd16c1159e50f811d14c605445ab8b6f0ace2d841e48625120d159e5b7871f120d114e48391bd009e233a15dc2bb08a6298c0b883d502a212665a58b57120e027c0338c4d23762f92229c15116e62d5c4838b6f0afe1c441718af085772dcc24c82bb127e287c5998f3508a512be32289e50acd126616a82ba88a71b845ba42bb85761aa45b942bb96e6166453183cd02a22d5c483809f127e126450f8b6106ea12bc15d90850d0a114a2cccc65120e2dc45b78b331d8a166249fc13b143d1aa6354893f16e245645784c65885a2dd2630c09f1db52db67478257206d298e4cf8b6d14c60ffc3cd8f3915e21c1416a8b3298bb0f0423984810d41315e3278b91a1c61f02531cb9102a22d5c5b6848b133e0ffc3cd8f3915e204043828fcb16660b4c483806514c525be7a28f99206d05460a883d302a2127c5b78c5720ea0f3c5b88b4b089614c462e8907078a019c5b08d591f2225bc3b082fd16e931760a88b6f18ae41d45b8899f16e60444578862d02020b8c30a8d0119f918963128b4a98af05444cf8171143e241c31283cf169505461c3815116d931563f18f0b201928f67f28e55201928065d58c90927f24fc5004a3b9bee0c2470c4a399256393c84547798a620cec13d8778927f24fc51e8a3b1fae28e261dc4a705d2169c8524bf785160ba4189411f9d6e047a2ccc04f14c516462c88598954f2c6c0fa8aca8ecf0f0401346a598761eaa0a8c99f17ee054416a876682a32fdc5ab83ff0f321c2c3cb8f0b1eea31545ba848f15e2040416a8b712096182c352813985ba0c340a881391e1d1a962538fbd16de16ec81a866b1f2a1a9416f85a7154d31567ba8b75202e287a628c2f50f9d1fc624787f098773bcc3cb4c039de2130a5fbcb33133e1d9457846e18dc229f617d86d490c702740a6476796e6267c5b890e915e11b8636a82ed16e6267c50f863715e1119623282fc8c4b03044318bf72029183e3128a7c88c72eac2074417a0da118c370438f8b7219b424b857f06ea105c3b387e3071d109e307842721b246125f6c3a31e8d2ace020901295132acc5444be1830605f415041bf982236640df8e2097a73244712820d1bad2f462228fca963b2f4458e820f0422323a58ecb1d1be92f466cb8d83042a31725b1c1f921ca2b125a3cc9d0556320a58fd0e70efa1a7a58cc04d0a2e2d1a569c8a51bee41c463f48a5914a375c10a8c6e9597431c56591431bed2b2e56581fd1b092b166b88ac515a607f410b8d7495a736041058d6c958b35c481c821d20a52af604781f5157739d43514a8597da06624afc15312bd29ee6438c75041e315a539c00721b1294e3d08e4f0d45187e25286770c3e1a824b0cb19163d053e09d811d179e053a05bc019016d247e7fb891f191e07fc6ea491f842a07f463648e191c232cc0e08bd091c306dc0da8bd2914b07fc0fe8c9090af247c42b88a503fe2582452c8571ba208546354857842e08641008c649093215c669482987d2463a3f6d17f1a851eee8698a208eeb1eec41446f980461dd437c8d3e8eeb008c69746f983f6345a2bac5750eea345c1088c468aeb343c8be8c3c853722942ba415392ee0ba4186815313f22384579848f23622bec16e8a5315da116c14d8af70df21e5c3cc879b1e161c2c79c8a7315e221240a880f901d22bac37f87ec909304e42368f0f20522b5c1768849231129ce696907302723c3c56b429b861a054c4fc829b12ed294e186815313f2238457991b115f625dc16e8a5315ee0a6e87f830d094a188c228829b0291294e24786f90f2e1e64785870b22c204e42368f0f10ce40a2470c9772056113487f415392ee0c3416e88e9027602744708af10fe62bcc24781530e121c2c5f8879914a629cc56b48e1827612540a987090e1a2fc479c8a5315ae29ec57984a111822bac08e88e094f712540a9870b0f3229ce37c82d515ed294e09d90b11fe6424457d4a4f85e627e2509c4a51e7e34344b44407894a101a4eccce10432) (ReplayFast.packedGroup 6 0x2fb405a43e7813a028c10f83e711d90fde04d80f5020233fc38b8105022207e48228c91013a159c494868907ee1ce43b6cd99043e081471281371bad1c5e082811103f21fcc5b09045066f0c4458d40f5813603d40a9877282b3128c0a440f582020c3469e830d013603d43f982d505a60c0408081f908561db4667812522ee346c0c3821113b61c5c53b40f581ea2d02098c66d112503d604d8159020207e41f48773094a04c422884030c46284c0a482d901e203d2098c10116f2112c18081311442445c0d44131861a04943b640f582620c0418683370eda2eb468d80f5226e061c6a48d230572296a3b9c2bb01351db6667842b0eda043468d803f0422313235fc10520891a264938fd7124905660fc868902b20baa344c8f1089a0aec1868ede8b9707e4287c15305d512ae26991c688bb28ec6a944098b06327a1d9c43d16290aee0fc82ea82b30ecc1868eec819b3fd46cc409b813603340ac82bb151611742048a8e88bb04ec1958f3508330b5453f4409857604ec5458fdd06550aee55484ab0655056608e813b02b22b3c549832b02021edc384870d17e23ce447290151a4a41a41e48ab6819b102404d80cd15e60aec57c82e905ea106215dc49b18a203e408181511d56182c41d82bb0fc5102604d845d01990af616a8b3a819b2bec04d80cd057a1afc5cc809b019a434c31b42bd813603340808159172e1f4c3dd850e819b10242e582d5019a0544620885d05d20532066c10102b20af41748cff020a04c420c80cd0ee632e215ec44d093a0af4344477384aa120a344cb9d125a1a2424145cb8202047409d87b70e121c345f88f39122242e46928b548813047409d840902a22f3c7d444098b9610245c486bf85d20eca344c13b08961c5c06c80dd1cb5143e0d4841908960ba45ce4409820204740ac8689081215e428786fa8d13113424e82bd0831172e09d86370f6e1c24287cbf10a1e4052294c3c916d5143e17780c11201117608082f5023a04ec3e781a908ba3eea255c2f50c6d106685f8e1887671f9c16a83b308050cee3cf8ad68137026c19d8af301360cec554841905d204041698cff02620ba40808cff14ca242403290271821120e1a58df688330ba45be84191aa511ae1258cb888330ba4183846b1c310cee33f832b05d20cec0a6844d205627e219dc67f06560ba408087e719fe0cec16a83b3961e188c78f80470a1e36b44f8433b8cfe0cac17487e7089a40ac0808cff02620414514833b089a40ac174810119fe12841a58df705a6409c60883b30d121dcc64843b387a60f3c20c433b85d21f9c3f9844d2056040467f8131020a187c2508e3d1ffa289431c830705b6386419d88c507661a2478a8a0e8767289422684a107a60f3c51185cb14190cee707812105723de46da860b038e27c204dc09b15e60cec04d8a210766242223ecf331c4d11ae1788b34876704041d982d919fe04c48138c1100ca29921d9c375061a0b641808983024a1db4086803922b629921bac26f08560d2e1888d528677026c5bd8b7d1fae2de2067c7d316f1026e1ba846b0136281c50488c30cda126c0678a03069627f41e783c513f627fc1d982d513ed033e1e989fd07aa033a0a6c1510222298a067c9fb00ce120c0a881030955026e1ba846b019e232c52381010676290404d83cf1466027c0a6870908fa0f2451b447d8ee216e459f409b867629045238101145e026c03383c516ca28da19dc10107a60f5404dca33013e28bc255806702a211f404d8bcc819f0dd42358a29118e033c19d83cf093614a219dc49b06760f14294ca1b0696288a19dca1d14320cec51140cf8cda224c0a883d307aa11f404d80cf13d23db48a340cf8cda224c0a883d307aa026c23e83cd02020a2c29481050262033c35f8cb912be035c64846bf8cda224c0a8849d0d5b115415e452999de2f6c06e8c3488d705c4780841686eb11ac1ba8a05140e282424d852902a2040c1fc4529940a126c46186ad07aa280c1a589fd065203a430580f90a521fd482c83c313fd1ab64618a05093627ec033848314060d2c17e89fd078a27fa241c8c307a62dcc4fe437588d604042418a43148e38ac0a88e5f0d5a1afc1ea8a41079e0f245198375146d1afe2268a2f06aa0b4c4f046ad948638ac0a8844d1cbe18e40808a1523120bc43564483820211ac35f81110c5a120c68446bf893611ac3e98a4511921afc1ea8a3f06960f3c51846bf9192126c516806716ea28fc19d86be96eb23241e98a3116e711f404d8fbe8d7f0d2c51a83c5146111ae0b88971082f43f40a843b38892190420b433b867604042dc846b0836349437d86fd0ee21c2c35f83b288d719b483686ab08d63a5c3fa44178b720cec20b4b658b7217546838bdd18311c0e21f870292bf33fc5ee8c108fa7185408085290fa61bf442346ad8e1a1fdc35645cb87d212c41a385310b963882232c63908c924660b8831290bb186430b8b9c9077126c76b47eb953a30423f3cc8d02a11f1e1788ef48ee7037446345e79c4e345465c4567813a2462048c0b509460242254c3c916c910f629884a887f310f430983f8895316e42f387c70ee23c2c25444198ab6157471043758c720dd42dc85670af2106474f906d22e61dca23ecbdd0fcd026e226849d013602c408287ea870b11f41c2448390ba3652233c4ef08cd))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0b587290e921c9c36e80290bb212e405a823f011e02c402189131c4e28fc71085e323522b045468db510e232e251fc5ef157e0f8465c83471519244e6088213037605ac394874909f2094c12c8db51972244c71091a91439244e0e98912946f091c6da42319bee00dc1188feb0166375c045c08b08d508c625c82311bae093471385eb172a11aa519c5eb20fd28c67668e2693c30b1c70c494589e606ec01487270e521b743a48a8d1289260e6cc84f3182237dc0dd802907c217ac71389e11c3a46a46b187b10f6a1c8c36e818d151a07e456590771971149e6cc8df70a0217d429381f91305149e0198e1d09fe12e42fa83e1068e06ec0148c810e4e1b745468cb90a4e389c12681f51bad28be5168e2103663e346da48ed806e44246eb820709f228b471088ed068e0d9470e8927031a389c3948749143923b601b91091bae0f84476881f00e632e402b8b4291db00dc8848dd7039e0a246da80b304ba23b2516c5fb06de0f8219fc0371e390b2e26781a6856736646088bc1178a06b40df81b10bf636d41ee83e10a3e063c159833f059610d250ec5dd1a8d28662ed85fb0be63884713834f1a8d0b2e1659122942b009447a91491519284e6cc8c911822009428583470bee0d741b184f31c4117de6cc8c1103f208140758dd71c4e15ac63c8edd0bee32e42ed8e21037e13cc28a919d168a14f2507c1b315823cdc8494001982200941a38d99043e283c6fb80dd037605ac39386e70dba0294000806c941f366410f8c11004a0d1c2ec84b906c638840df840b0e4e1b9c47a8cb910de389c2ee8c0a9413375c5048a0d9972149c2b34a0984a209346da85871c4d1ece4648dd68f1b0d1c4a684f708c208643c68755124a03643df808119721ecc6eb4a058a1a08d45fc4a0388c21d543df84f70bb212e4492846700fa389c4378cb893fb088c81749fb8b8606f439387290dce1d2474a89459ac632e471385278bd62e52167cbc1178a097c6da8263039e3a147368e19059e149a493c86f1ade2392492c02f1d720c8a3d9c36f08fe38842338e268db707043d986db1ac601b45468e27009a32e45fa8db49193091c6da824b0a3e072c445ce8519711e360178219071a118473e80ac8ec732446fb80dd005e366458d81bb031a3cb439380011af10d762ec84b906ba388420587270dce23d465c886f18f21bd66a98e271bae0c24493435d8bf223242ec84b917822f142808edd1bae1bd405286e50e4a32040d681b11b6a3ad428f82b30cc20d7237ac0d707ba32e41df8eb11249171e6cc8c11005e0e34230821f0c761d5c0df81b10dd236d447a8eb1197117066cc84ff005e06342e18191035a06bc7108db50a023c1c28f85590586198c4f8458993ee17620f0ce2509ee37dc10c802f0bb212e41ec81e119723a5437486cf18ee389c2e38acd0279078601d8053072207840394587839235aa1c5c51903c21d8a0abcc91004a37dc06e8d99163606ec27f8157015905060e0824d1bae15ac1a784f11ac61ec43da87230dba170c8ce8d99197208b4754407f8bb6176425c85fb0be6389c03f83af07b103b6277838d191501fe2af8e210a2a13bc60885d9177e2f0c2c38e1d1d0636640df821f02d631642c48c0b0e421c9c394848b07162514220834d0f1a1d243cb879b0b8214ec78586390cda403437a846f01da01fc0a045878abe14542778025071a0d3c8c9888b0e9a1d54679878d0f7e1ed42e085870a7218e4246860d15cd2326040807d1192375a4fbc4b907c12786285906e93b7096471349838b5a15ac565495f84ca389a3e8c7d112a3095c70c48eb81323894122838d11d525361c6892d86ca3872494cdd7124f098c70c4925a23e389a48ecc111b3206fc0d885011ea236d2481ce2708fe32e2480c25d197123ee1348e1891eb01f406b80a491e7099c65c48ef858627c2476c08b197123ae7418e1c91cb2d0c65c48c998f232e2462c3bf1ced230e1848d52912702c4047876690bb2b947ff483b84a636d22ecc5d910762682424cdb504d6389a41dc1711aa51fee25090a48feb15cc53747bb849a375a3b7c90300d62332378c0650de117663b789a1079a1eec2ec47eb836e06bc0da8e210fd636623e9c8a912a234644a640c78182031c45a45d9927a229c06985d88f9f099465c47bb81a6362c65c47b79ade36d22f3c247049609342f3478780f2252a3bbc4970ff51dce0e88db48edf354c1888df7134609ec457476d8b7622fa38bc71712da26dc2c289cc8e2f1c4c195858313751c4e2c090b68acf0934713446d813a028c48e4155984e310c1f98c4a829b18e43368ac681d321243b781fb0eed033624a8f730f0e1e0438987e902aa11b48a0409b8eda0f9c07a809b03f203a407c8111020a4114648809d0146033447988fb11da44a42cd83cf1b3223d41d083c512be23ac1088b0f11de10f44ef40e983f205342b388f3013a324405a80e90e2d1db607a876d013503360fc8e250d3e087c066476d820233fc088810503f24114648809d121232440fc8b610ed91ce61088d1287ef35345788d1287cf0fdc07a814d013607e41f388f3013a324405a87170d7e03a238bc8f31602019c6088689806e475a1f3c1f916c236642b38105208a324404e80a3043e08141f388ed1c4a375c7f783d30ad640722b3c1f916c236647a383e71922) (q (ReplayFast.packedGroup 6 0x388427e8e2900fe012c713856501fa17a428c86930106375c1238db50bce05fc436864d0c422f1c1ad855281072f04817833902c5012e126804b1bad01fe18c8df7074a446411e85a70096389c28c85950c0633d433183fc809709643698cb8806330446fb8d99037600a400083871c4a084c3ef87270dce00c463e8c90806300041c38df71c4a366427c8213182200a40dd87df0e521b3c1b58e270062012c65c824b1d9a375a025cdf7205e21c401cca371bad00c600083871bee38946cc84f9042600a40dd87df0e521b3c1b58e270e4e1d541d18e1d0842388428c803106460d1c193831502ea08fc2b888c51972036c025803901aa22da01cc001070e1ca43678031177e2f0c25c84891c960f7c3cb8799075e2fc47388039010e020c23785610b1a1d1c45640398e421bac39386cb0192046c12a813f02b900c62ed85ef0b16157c7134001800200c40458a051b320004018808b00fe324413785d9097217e41f083dd06be02942d78039117222cc45582051bae31e476e85091d26241c725879d0f9229342da8c5c8073022c00085f91b3202942d780310bb212e41f083651c3a01fc64880b9040a02846eb8edd0a123a4c7148b5707e633fc01c8113233502e605280310bb212e404580010bf20f841b6835f07ba09bc2bb896d12ce02e42da85e508a61f3205cc5af1c4e03ac1e0838308e6120405c85ac81d731e41678dd6814b00c42ec84b9011600042fc83e106da089c6eb89271c4e0b3c3e7408b8062022c01d80010a1a37dc0758a330332029471340eb8062022c0008df70bb212e41168a0881b30664052c1c91075022e6cc8df7006200042ec84b90462324458d802d01160d1c1b78e2109e627ea045cd990bb200c40008231192200b458d8df7239e38742e085890e4e17ac3738e271d2a32e4126803d9bae1f446a94031800200f401882351e7e00f400085f90062143411a80eb0bb212e4045910b2182389c84084231d4e0364052876d11710296000803d00620294648850d046a03ac71380a1136e16ec4de40d9807a00c4000850d046a03ac713896d0b7625ca052c50d046a03ac27d80410e7a375c84b81c5194a32e2018cc111b3200a401e80010bf201fc648808b068e284c70e84ff06ba07e410285f721b6375c284850118f238a471081bf1972467436c86df0e461d3c3a491b300620c9430b89f119fe14fc71e82c30a2e36d2045c03d000217e42c4407f846e02d201ecc111bee00f403f8c9101ba022c0528e2103820d1c00080d911561e8445240d98002176425c81f9045a28545068dd6814b00046fb85f50e2a1eca045cc111bee01fc64880dd004a000401e850d1d0638740458e21235213c436d86e5014a28cc0a08e26814b07e411680a50102375a045cdf70002176425c85f50e2a0f5c6eb824d1c4e3a441df81cb11c901fe6fb803d09f6375c000823b0082406c235403d982237dc6cc80010bb212e401e8c9116360374455808b068e1d8c70e834706c601fa045c5d91166122c0008577097222c42208f2707c21e642fa859d0ed23bfc71088bd069e457201ecc110002176405a81f9007a0d1c6cc8df70972149c03fce21128a102a01ec0010bb2304425c852713063882000c0d90116324471285d9097200045168e2109de00f46cc81d909963874017838d103201dc1a3846114061d540fc820d0f6a2fe46eb85111cfe38a434f8db51376145c389857d0a721834679403d8bb212e406c8001145a38840458c911c4a087c01e8347129a0d945018e1c807b12e45168e2107c2176c2f98e27007a06b403b403d8a2a157c10f817509de017c8498c0b18b2468439087290882387436787490d9200f480287a50a761e6c71487610c1a0d4c18b878a800300040458c9118220364712807f068e07b465c80d711660e3470e83631c420e2c0d6872c871713bc06b8025233a22a436c81c50dc636d447a8583163107b60008c1101b2176425c886f1c4e0e2c71081ed037236d42e28e7f125107b606c85d9097221bc713838b1c423894277807f068e00040458c91143a1ec43a784611c3a144c02481ed03f20e460eb819883db01fc1c580d90bb212e44378e270002388471284ef068e28743d7873101b207b452481c51aa636d418488fa83db03640458c911c4a088c0f68dd680ff03640458c911c4a01fc2ec438b8002304406c808b192238942ec81db0bf627dc1b18e1d071a22cc032894e8003022c64880d91c4a1764000807f80fe27da000c0d90116324471283470002171c70e43359e66058a159c251197107862f7838a81b30acc6088df70116324471285d90972036412284cb1c3a1e340f083e081b30acc608808b192238946fb82190bb212e4455896701b20e344a68cb91c3a0f841ec833507210ace0458c911c4a37dc10c802501ba22cc455838d11d6090470e834706c638842f184ef03822c6445c8a151b6a0f2c65c80590821022e0458e250bb212e405a82331b320acc51788ec856702d411982251bae09bc25c8c1105661a0465c826108b91a0605a81f9046636640b587290e9213e41128dd70d0621bc70e8e271432097c1f08db5068e3ac450e8e208117022c3408cb9006e224c6fb408b9bee244c27d80410116375a51fc46b1926159a1c9c393146d159e2b38df68117022c0584913982238946fb8d990426) (ReplayFast.packedGroup 6 0x32e413189e11cd901ce000838708161c9c373875501b21084045403d80ae00f40188e27005e31e465c80731a9d022e70e83a9192101ce6cc8e2109e600041c381f5026e32440078007002e01ec01680ab0dca1c9471d9145035a068c161810d19e9015e0398dd722ce00bc02b8e2680e700bc0188e2718f232e4039898d1a9d021e73d872502ea0c5427f83270d8606441f880e701fe418c67f40738062366401e802f18f232e47138c1100e606c43d48db480e729241358772807b00c4713802f044e375c13180ac8063389c0178e25006207e401e80731bae081c4268d9880e707e40438bf91cfe13446da8ea900e5021e7128d99043e022c648403d806207e47138e25005e00041c38087007a375c1068c910082207471084ef017201c40d68194817338cc0e2911e807b00bc73f803c810f38940188d99040e375c10f81f9140101c660880871c3900c67138e25005e00041c380311c42119c3de8e7b00e202e4608813d22ce076425d82230a22144c7148e1d0f7245dc67f413d8076076473f8dd704ca443c65c40b980e2389c000838708ce1efc37387bd1cf600bc2108e1d017236d413591671972088c80840b9805e00041c381c51cfe38cc6eb82331922020401280aa80e3389c000838708ce1efc37387bd0e4a00bc6cc840b182201c46eb82651972036464880b9223d03660168e9c8173073c02980610786207a038c001070e119c3de87251b32102c60887bf0dce00bc0388db50366424c1358c911972089440240719b32102c608802f00020e1c0e78ec91b8e1e54648802d228a02ac03e8cb90586078c67a4031806200bc713807103b6088c7a440319c4e00bc0388001005e389c7128031182226346da807303ce014c20883c300ed022e01b83668063389c0188c910172022c6da40b9805e09a4056c8c31c31022e6cc802f17822f1475881d10a3e32e40d38f3100fa035c02e805b082617ec2aa850311dd00c6713802f006201c66eb916700af3ac43e74031805e0894018803d9b6a09ac0454031805e3ac40e88cb91e620b1c1368e18805f015c0188df700020e94017803b0a1a01c40fc88a5033207246da803d017101ce1358cb880e3015c0178031007600041d28c91074238746fb8387007a389c06a8e2109e201c46eb8081124a0d1c2c38db504a2416c65c4071806200bc01e8e2700ae143401d8df7045a11fc0cc8cb9039204f201ec057005e1434018803b1bee09346eb822d01b100be02b8001074a32441d08e1d005e00c46fb83871b322c6c27f803d0dca1c9473d8b110b8100f601e8e2700ae00041d28b1b19220e8470e802f006237dc1c38e95015632e4040847f1bad00f602b8001074a2c6c6cc8c910742387401780311bee0e1c0388e21007a170a038c05700020e9458d8c910742387401780311bee0e1c1b785c1007b1c9c3738e95015632e4040803c80af37dc038803100ae389c2c380ad1b69015e712803100e2044c648813f1bee20ec01d8057039201ca09fc0311bee1e344964113822637dc2c38db5048e375c08dc22b1d99044e6fb8e27107600ec02b81c900dd03ae029807281ab0dbc0f040719c4a37dc6cc821300020e1c0388c91048a00b406a8db501d638842f181bd0b863164393855f0ac61b9c7138dd7015601ec5fd40d5805a37dc10984f9006200041c381af0fbe1c9c39486e70d9e091c06a40eb97be00c206ace9506d6240c6eb40719c4a37dc6cc821309f200c40008387006e0e8c70e8035009638842f181bd0fbe18ec39483470d9e119c2c58e270ac6375c23f8cb904a236d402b80708097366401a8e251bee084c27c804b1b6a06bc3ef87290d9e0dac71380ad810601fe23f82b28097015c0ea833e806337dc6088031009602b403f40a7804a01f48ce9149014d02e6713902f056502b60fc8001070e0e841d28e1d1922229401580dd0172389c8178cb900fa029c3728e7b08423884056813c817300041d28c91074238740a08e211076147c0e58631026d01fe0258031182201fc6fb40ad8bd214642b281cb1d2202961e185d280ff00041c383a1074a3874648802b01ba02b43728e7b0842388403f8db504a6389c05287b280ff072c46481431bad012e0188c111bee00041c38e2500963244012821901ba02b437486cf017201fc6eb40b98432158c4648e210bc62b5203fc387043201fc71380b9066903261288f33197102e67998cb904aa31cc70c40a58bde14644628cb9027a14642838ff103960f0c2ab407f86d6094c23384f709ea36d47108e1d1c52072c02490d8809738940188df7009607e403f8ad08117404465c407f80020e8c5188e1d09ee3044000838700fe38840e08087a35210848c88a1c80ff3d040e5883a809738940188c111bee00041c383a31c3a13dc03f804b1c42178c0e091a909921082025cdf71c4a012c7138f41039636d47668083848e375a03fc0010746387427b8031182237dc1c3822b1bae158c03f8e210bc61d44210407f806208ac6eb80011bee30440258e2700fe020c0d68ab2810700c46fb88a9039628da03fcdf70062304406d83931971012e1d18e1d09ee0e1c1b587bd1cf6094c2108db51c42147c0e58f410456375c125888a806330446fb8001070e2f045e28d99005206ec01883a519222c6c0ab80dd1c3a02b418c850b0dca1c942e18c810312))) (q (q (ReplayFast.packedGroup 6 0x1fba02dc51f1b3e017402d403d80ea0ed201cc00523a900966da80251bee00f401c404383f207ca01cc025007237da012cdb51c4a0094137807f1c42021c6eb80430bba389c7998cb904ce1172021c1ad050e010c648828d04de01c46cc809f13fa389c134845c813f32e4135892b1c4d01c6000821f2126283c46f8729068e027c3678d5308ce0f7c51d8e27077e23ca021c4ef1d9a02d41b38e27070e010c01b8070810f029c6da405180a202d2041c7671bed012e84987270dba1b9c10f8029009501fe0f2802480fb12943fa86a2809b023c1159102809701f406b919d01520d1c1c383e08067021c3c94025869638946da8df7004a38840db8033009600ec0268a4900fe32441208251197211fc0758e27068e2534217407f9bee38840db8a4901b2012a026c34b1b6a009471080331bee3894025803b03f22b4410c8199152e3242025cdf7036e38946cc8213149208fc01ec25104a611f465c40339bee06dc28b8033007a29241298e27009a06dc041403d9bee38940fc8ad10432324454b8f3c806738946fb85e301b500961a58db5004a304454e8025182238946fb80d50fd62924122836f00661b8470e8387009500960128df70fd6389403f82531c4e02541a383631c3a032464880dd007a2f9c23040c981aa1fac041c0d9149101fe7128df701aa1fac524823f04a6389c28c88c5056500966fb8e250bb6009432980e71c4217f428b84ef036e094429d8cb90f5e1d24395873700fe11fc041407f9bee06dc28b8c1101b6359415b85e71bae046c8178c9103f20374142404d81920902012cdf71c4a039c71085fd036e0094026811319220864524807f048101366fb81b71c4a36641098a4900fe08fa012c5db01ce388428b8df7036e036c608804d1c4a13bc5df8bc3000203b464880dd004a086446a88d116320a142478443069a1cd479386c50f2e16f40d040ed808237dc1288cb901b2425a06dcc111c4a13bc6fb8d99042600a42058a490e661ca412280db0e9232e429e851d2351039e6fb82530bde389a06cc22b010503560fc8219042632447a08d98817300ec86c403d809a00f2056c71102a102ae23a906080b7016c2aa40a59ade462c6e340958a0e3a22045c065122d021e18491cc810b32dc610821f1959003e0d181a5001e3d9a036c44d084d015e06086f080ab1f4c497405383f207c2024c04100920eb201ec02500d900d60338b8e8063084c70f402f84ee22e2016c4f918a605aa000c02f006200f4000823500a636d47d680ac800300c4017803d0bda00041c38bc1178a366401681ad00ae30446b78db50366388428083611d222b8c1a3837106d2198470e8435010a00d427f83231bae1d5c37480551922081406c4055806e015202bc5650bda017c0df891d0a320292016cd99007a00c40178001070e015c60880851bae021c648802d040a036437287251c7606342798e1d1c42079c1b48e90810f35bc6da8901046e2012042c03d1f5a00ba02bc02f00be02146da80ad007a00c4017800117822f140c0822718f207d409b8bfd1972324400d809500ae140428c8b0d01f9021602f802f007a00c42918a990bda00041d28bf50786324465c85a500ad01ee6eb806184c2386201ec061005e00c401e8c111ade36d40ec85f300f632e45a5808184460a3a03dc3bf0cf500f603d8db5005e00c4030803d197209746eb8223125500f601780310be60004712803d1c420144648802500c20e1c5e08bc51dde10c44fe8dd701021b9473d842104b6387470c8397073e059c35a848480f7000401780311c4a00f47108051192201840e28c931cfe32e46eb808501ae03b40434061807a3884018802f1b3201840df81b30f6d0186000802f0062389401e8e2100a23244016821f070e424c39386e701b202ac6eb807b0bad01460288d99046601040298db50116375c12e90971971014e0e285f3051d01460458dd7040e01446088d6f1b6a022c6eb825d1972014c1df806080a30e1c20587270eaa10841d18e1c807b3894018802f007a36d405c8c9101ce014406a802f006206b4283810d1bae14642f883b1068e00041c3802501021b9473d8461010f1cb470e405181ce06b40178031007a36d405c85f100a2090c1474051807a36d40738d9903623044000802f006202e4648802d1c4a087c0d685190be20e1c73b88c519720f0c028807d0aae02ac28286e5010e3872073c02f006200f46da80b9192214642f88e2501ce366428381db076204346eb80ff01ab035460840ff80020e1c01280ff0dca0202086c2230ae22a12040c081041a02aa07fc3471cf611841b18e1c81cf00040178031007a36d405c8c910a3217c47128387043e00b484987270dce03640558dd700fa39dc1df8cb8810f00d404340b9811602b66eb80a79aa60c2412d8e18811715c43ca403d8062146401785f117822f140e88ecf034e017402d8555112e19440c7893e806300bc7138031007a36d41358cb918f2459a01ec02f006200f4039c235038a17e4147403d806200bc0008d99007a01cc65c8c79011501ce4248d99007a00c400080730117375c10283a5192101ce01887a9005d015e7108001070e30440df80d7014e0e848d4403d9b3200c4000838700ae3884279803d1bae01cc6da81b3074a324406c907d17e501ce01880731822389c01781cf04ca) (ReplayFast.packedGroup 6 0x26ac49d8d19136903de68c899881d702841868eed134d021e06c80a1061a0f2477680eb05ba269c336808700b61f8c196899c810f0f544d1403b81b200ec4d44069818a0e5201dc0d9014205c43f9815108aa40ac16e80690076021c45688bd01ee22c2043c0a102e21fcc01d806902a2115481582dd010e26c4148898681cf12b41f18923136226544e0843f0242019c320875c810f04c44bb403b80d2028422a902b05ba0f541e4803b115a22f445a8087117100ee0738171014239e423b8f0f060205a401e812708660b6418587f3022210ac01d8be501ba313411c915b129500ee1b7803b1ab2346c8d681bd1291039e050817107aa0d1c0348455205600a405a80e706f101a60b880a11cf211dc78784870fe6054422a902b00520b744dd898f12f618643e34059887601a402c40f7892e03da045c6490fe611541ea82d700ee0cc407e8be51aae022c4678065026222b207ec94912b604c44a940ef937a04c44bd40a189720b7404d80a101de22ea07bc321087618643c283f481df028401480ef061a17243f98151116644c445f40ef814200a416e88b3117e22b48e588bd092e18e476b87e5101503b634c8e0881532b6462640a180ba03644d2802901d602a433f82e9061a3b7c08880b50656054421b80a102a6185c16e8107056a30cc18581850d3230a2054c0d902a202a431689d50c2604444e48d088153054431c80eb05ba124407780ed0cda184c05440ef81d6124431c82dd01da184c1fc90bb02e2041c49940ed9f5e261a075c4b905ba03d4014899a81cf1c5c2d7914a81b72c1c68c8b148053127c35683c5005101ae05d8ffb11e100a6014890d00ba00a406d8efb00d6054408183cf05ba20cc622870d1e72039c5c58a35023a3492073c2dd01cd00a6014805d861a1fca014c0db1df601ac16e815100ba00a400182ed067a231a014c06b0052036a02ec15105ba00a433f82e906561c6c0a9402982a2040c77d82dd061a00a4088862d199a185c02e8a0681cf20cc622870917e2441451240db80d6036625c80d585ba03d2035c06b134901ee29a8bd880d70f3c1e9807b0b920c3476f87f30846054406c90eb020e035445a89bf1386019c298863900d5035606d88b901aa22fa06dc1070c2e112c03389a30a6204cc368841b0cb103662e4830d0fe6054476f8423135e26b406a90eb136503562dc80d480f70f4c06d807b115e267477d8d19128212644ee87d91f7210b449a407b87a6036c1e780d900f622e407388b480f70b7403d899d134614c417e8965128d01ee22581710fe6054424980eb137e01ec4e140eb81d60bf44d440eb8ade273a073c465117d036e1e7899881b327344e889d5136222f417e89c0814f15fc08380a681af1abc358866d0c822cea06ac44b0c7220f430b8608819311348c440ad887e315a054cc550d19029e24b82cd0f061e0423487e90d1d027e56c8c46810f04c41c7890680f714c40a6407585e6262a039c53100ce01ae3688f5480bb047409d849502063c6c7af405b8afe1dda02cc49120f500a63098690804b019403589148003009400085f9000209bc043802500523eb46eb805919263ac40398e27037e01d41474059804a00047d68dd71972257c0148087004a15945a4809f00f500a604381cd000301640438001197203246498e271bee00a402e895080531eec6fb4001800200a46fb405980b6389c06a805880b70164054808680b300046fb8cb90053276c2f58024800337dc0438c110002009402c8e21038200a402d8c931c4e178453a848f11a603746488e41074a1cf405a80a70a3a1e6484091a71b3207e41a38e1d1ce229e40c58f93108100a6012808700b637dc60880591c42000401480dd19220e9428e80a72102113c3f38078805337dc01280a91c4e17840e0824d1bae41dc05681f900523662054c2d30e7d016e6fb8cb913b637dc65c8087004a15942918255049617440548e1880b3021c02d8e2700b203566fb80250da61eea02cce2700b232e202dcbc5178200940e9805a8153375c17c885c80b7140402d80a8810f035406b802518f2021c6eb40d781aa36d46fb8025048e1b4c6eb40d59b6a07ac65c80251f5a2d2a064c0ef062502b6116907681530a4c00a851f1d7e14042ab845702fe15945518d390c860aba053c3a507c1027e2918e8b1d9d020e015832480ff21140a3403d81ee0a5a014c4f300521cca01dc03b007901f66178c8907e6323a030cd911b9a08146434051937230fa016c111015900960168025038e014202cc2591bed00b6016834b00b215c441f405980a20d2c6fb802d004a389c12b82591c3232e414f8059009e0b64169807900fa06ac85089f080a30d2c6fb802d004a2d24713825704b238640778cb88097087c648402d9c4a2f145e08025005a176c025834b1bee178c71081cb00fd012e01685db1bae38940128d99040e012c6fb823f0bc638840e98a490376304478382d52255012e6cc802d0bb638940128061035a07440e78e2118221774713828700a232440258cb9077e181a016c025013e071c0128e251bae158c04f8d99040e00b42b3808305a61cfc65c402d835a00040e78287051a304446f802d070e3c5a04fc34b1bae009451f8df680ff141c02d8f3080eb032c1318a3a80c3375c01286f5192632e42b4806080e3147c56e405d82ca)) (q (ReplayFast.packedGroup 6 0x30407186ed0dde2fc479c8f19207a274a097c8ad117622fc453812f117905760a88111215104f6883815d087e33dc09e415d915a24cc4ba863f131105660d28f312246133c32383e482af306c60983f317b5053660491af1b0904d622283590f363ce439787971e1619b413b8065156a120c09a82ad0836070c35582691e19050e31c866d0c2641942db413f8f820bc43a2900a827b265445e8c5713a904e617183e6825f112c86e40eb82021f52073c615222a1e6a072cd5906223812070c8951059037e47b8a55164614d458240bd817a016c0758a26817b037c05e805b144a016c4fc8f7f0efe28a42168a0a81bf04ec05e80e1017a04ec072842d01bd03960738af6817b016c05e8a27027602f407286d505da02ec7fd8b3b1fe61c643a082d914d6067c15f84be817b02f407286d505da04ec4e340e181ce04ec57b80e1077103ee19d8afa81eb14dc8aa40dfa1d2037c57d40e581ea039409d8b8901ce2bea07ac0bd0fe203ae08e82e715f102f602d83ff0f363ce44fc87050179039e73283fe81bf1fc457c40d782a2040c25c805b01bd030e06b80c302a1039602d8a2881c32fc43f040df822205cc66740c380b6030a06bd0ef02a102f616a8a0a814b10ac2414097a2d6333a031c6471fd9016e02d82fb0daa46c405d80631ff6050a031c05b05f61b5405d8ffb0ebd017e211864b1d65016e02f805b088a123c1ff87990f361e3c79c80630202150459e88fd156a296416c8b391746211c0a88bd10c164274194844f165e46e44b4406380be23a403c83ff0f363ce452586c115ad017e02d805f00c6040424783ff05aa1e643cd870b1e7204e416980970b3a1a7c305904b0e3e243204bc10107f6025c0ac8ab51491025e466902511b5017e03182d5091e025c16983ff0f363ce40808ab50f1e1e6424784b914da299c5348ba30c72211c709807302a22f44305852b22aa017c194844f210246e452f4097921a2444485863910b20b4c466408b8fea025c53788291725018e03c806280d72b2c55e8b1a80c7016c03188e902520bdc25b806b05d21674145869f10b6182c354816f08721fd404b80f480d72bec5408a91013a292c072813d00ca2bac09f916c80c723a402d82d515f60ffc3ce87c90f321c2c3cb8f0b0cfe2bd404580630b762bdc42a885100d5018e04583ff0f3a1f243cb8f0b0cfe03ec2dd827b1e8a2bdc42a88510a5a14bc81a8157029a19cc33880bd00c604fa045c3ff0f3a1f243d186f3013a0a0406f80e5018a16ec5758a4d22d901ae81a899f0299016e02d8b8907fe1e6c79c844515f2150459d806b05a6039a02dc05b0116029406b8afb21d22e1a06bc3ff0f2e1dc406b810105c643a407088e316b6182c7d08329078e2d442cc8b6681af0ffc3d186f30f2e3c2c57b812f1d1e2db481b8aef04da31848c68aed07862baa052c9110cda23a4773890c8117016c1ff879b1e72111404580a515f6150416a8b3c814b0ffc3cd8f39088a123c05281010a820b8c070870311c6182c0a882d5165e186c19483c7063e2cb484e8d87166102961ff87971e160b54433900b15ad022e47483ff0f363ce4222854105aa23f202dc3ff0f363ce4222808b0a82016c5c08b3721d20b545bf405b87fe1e6c79c84450116150402d8b3d171243a416a8b8680b7022c1ff879b1e7211142a0879d0f92016c59d806b05a603aa035c3ff0f363ce422285410579016e1ff87971e16022c080815d0f363ce43cc8eff05c643a4070870300b6182c0a8806b16b616ec1948b33209901ae04582e302ba029416a830d00d5022e57a80d715f62be41ff87971e1619b40458af681af0b5406b415d87fe1e6c79c844511d21504488890f11fa3dfc16a890c82b30b7c43141578f561e743e487a30de61e5c785827b01be31840a6cf450b7609ec297852d0d4e40d2097c12f15ed050e1ff879b1e7211142a08b3921d22cea06bc3ff0f2e3c2c0a18ad680d70ffc3cd8f39088a01ac2a08af507fe1e6c79c84450a821e5c785814280d70ffc3cb8f0b166e2cf4035812505da035a035c3ff0f323bfc738844515ae2cec3a3866d05c601ac02d81510c162cbc22881588287396457d40ef94d62cec62b890e81cf111424783ff0f361e3c79c8b850c7229ac48782770dfe2ad4032813f0cae2d4c07380ef16b9050622283ff1e76193a09fce430c6a10a2072c4bd0c6a039209ec5bf0711029613d8482811b073c052407f811a01fa099c38106fd01b624e806c82630d8c741411b88f20e12089c029101104360148ee481ff06e458c40fd818a189207bc44f231103d6414815081df19bc0a840eb921e2e1453585331e89035e2dd80d681cf040c4d340d983f2222409b8574814f1c0441586cc814320dc4398806811716ec81a408799da37fc1f98e0680d7123434240698fea05ba02ec0231ab500ee033878f0ec23ce47e88446805300a401d805d00d600a201dc3010da900a625c82dd01ea26a406c88af061a1fcc0a8808700760b74034802901d6022c08e80a100ce40fc4bb40a1826225e2045c9411272029c499402981420c343f981511dda00a416e80ef137501a618687f302a2021c1e68069023a022c07b89ad00ce40fc4be408b80520284043830d0fe605441e68eed05ba022c0734069805200ec043830d0fe605441e680fd127224f4033806881fb) (ReplayFast.packedGroup 6 0xadc03a82e905b6011c06b8a6480eb00bc4a54069805e01a4038c0bd00e20b640c480cf16f501c605e8a6480d300bc4a582d905a604d44d04063888a112c4e5402f817e0ba4017806905aa018c0238151022201c47768307062205c403a8455094201ec0458ad713f2293c383408b820606b40458ab50dfa39c4417860b17c21a7c35085a30b4e164c33b82990542066c0028009001a04ac7e6864302d22a1a045c8c7222243b203dc1ad100628a45c189110506019421f8bd7236a14a403b4075935222bc4bb89a3126e0a0c083807519d501c603880bf05d201a402380d7005e0b5403d8151166a02b4484404787d211442528623161e100c30f8b21008d01ee5be8b3d02822442031c0bf00d20ba40d6828b0b3a1a7c33186650cbe1aa42fe85710bae284400383b4808f1a8434f8149230e011c726847b0b4e42cc078806280e301a416a89a1115e262c2228ee10d8101a605f81ad00d20a2c188807109423b7c3f988c1031e05440888077011600944d28af716fe2d44084807a811735640d680f480e3022c03889a4811701a4145802f011603ac07780e501c5022e034828b005e01b64d489a1134618e40634069835a01a4036808b05b604bc4198af7121a28940808ab50df61bf45f8870b220a3dec5b383c516b5022e036806900e32bdc4868b79020201940ba406d817e0ba40d6808b00e21674089869f0d5219e433b806d162e20fa036c3d50b3a0f4c0368b6e80e302fc0458069005e0ba40d682db025e02e431c807111d22bd428d89f880e318e40d682db025e12844c88151089a03ec0388a2300ca112c1aa91b509522d3a038c1ad0a660a0c7028071150644ac0a640fb9216231c22581010fb502e65148afb122204ec0808065089604b48da86fd16d61c2c1e28f7b16bd022e0d682db00d200bc05f82e9017212dc17b8129011603be02d80eb81c62ddc4848af30c7214cc032844b02023f1c32d40b9835a0b6c034802f017e0ba40b980eb0b3a2fdc34f82c7017103ae071863901ca28845bb851b1211039631c848f10b2288c7248af481c72bec5c180eb16f901a64d281ad05b601a4097802f01c60f544d489371fb62662071c1ad05b604bc0c2408b8b3a1a7c42d86a9011605ba063c4430a663f0426140b9835a350c69187ed036a02e45f24069835a0b6c01780bf05d226a44d289a1115e25dc0328ba302a2129406382f70252038c2ce90c30d3e216c03486a881c726940d680e51345031e4d089a5135205cc49b81851cae0bb45fb402f817e06b47ba8003083a0c14308818b02b63bb4088815101de00bc06b80c6805f00bc07140ef85d216740738b71233d038e0d68cc11a3e041c0af40c792123edc59a40bf817e031c07183110fe6105a071c0c7017e03bc16a80fb01c6243c57c8b3b171204045c88ab481c70b5477d86d505da0c1c780907501c6054207dc0bf01de031c09e815901f605c47808151022209dc09f40fb85aa12e407d816313f103ee09d811901f5056622a82d5005212c40d688e90202057446381711e0205640a8811102c905768888636827b02fc077845505aa031c01481ad1df61b544b582ed060e3c040a88111027a2b5c88089f8827b04040b240ef818e02fc09e80ef121e04bc57c8b85144e01942258101027646d47d28b690dfa0f143858f7b16b903be09e818b035a2e145c4844b01dd04fe0818cc0827b031c0c5813d017d04be014812e827b00a409e813f0fe60c4c0a8815d05da2bec7c08af6827f05c409f819f0276046451e8af6833f27e47eb8a24827f2e1c57d9159145104f647489111fae2432073c019001605f40c091190162167c11f40e3921e2be45138b3b0c3a2d72063c0e305aa031c18286d5027e269a063c1a5017e038c22a82d5005212c40d68159033e0c1c0b8813d02a2039c01783d3079a0f5406980c700ee01b447085f516dd067e0d684b108aa05640cf413f935204fc4c541a5817e038c22a82d5035a1b544b58307033f22bc7db898a81c702fc071830505160c444d2818b030a1fcc0d688f108e223048bc418b835a10b416d40c7818e09dc45340e381c602fa0c2c9a5115e26a44d189370c72146a071c029030a10b4071812f85ee2462071c12f01c624da073c1ad131606440cf40bf817e0c1418580e7134206b40c4818b0002386421682951b8e383c6da82b91669039e05f828b017a039c16a81a481cf02f407340cf819e2bca072c2830a66302489580e4834b22bc4d3898b088a1b0479d8358826b26944d3898b0efe25da05fc0bf034a04d4216818a834b02fc4d08135826a02f416a82dd085a06864d289a7135225dc30a8f76826b10b405e88af134e26a409a897681cf26944d389a312ee039c8b2419f833e068205fc0bf03560c1c0d28d42835702fc0d58b35035a067c0d781a5034106be1788b7c835706b42928b35033e36bc0d2c277121106866d587a71d9e39b46de8dfb04ca32d20c6c191131502fe0c680bd034202fa0c6c18d017a068613b88ae831b02f40c6898b1bfa064617889a8831b02f40d68dfd01760a5489f8deb18b636ba0c5c189013500be13c802e83132dec1718af2830b06b416d4175891e2f420b5c95d12922e8c4aa4097812e026a0b4c34106860f6a0b2c2e3214e33a466f8663036e33e20b1c2e30135046624d82e30231038e08e806504ee)))) (q (q (ReplayFast.packedGroup 6 0x3da089c4e309aa0bac2d880f68217139c27584d5021613b41ab82fb19e1042e013864509660fac00f801b021646c433a8f75028e0df48d38afc8217006c00981ef001a02bc27184d50b56040c00984e709d6135416c8305051e13b46784103802600ec00684d5033a0a6a080c0d7013503f600982ea81f729c41e385aa81ef138c00d81f3017503d642b82410075031e07a8ad11b8a082c70440bb8486285c01d4075888a019c490879b0f1e1d8479c8fd1219500ee01d80c712c500ee554803b00ea3c0407b80bb060e3b6207bc96300ea00ec7808171065619fc25c813913c62a4c3cf841880eb045c0bc403b81ee01d401d8aaf022e18b45448d5e80eb01d455440f780ea19fc1bd407592c6016c4f38063152a258c3528aac80770fc401d8aac80bf04a417b816c8077054446d803b06f201d40b889e907aa27bc498832b0cfe0f3c2d780b50d8d00ee03a803b1df6279a01dc075007625c44fa403b80ea00ec4b889ef00ea0cac1e989eb079a03f44f6403b80ea0cac24e805f00761fdc552817113e9017e19580f700be02d42ed867f0b5e25cc77c8ac280bf14c402f832a81ef0cac24e83c50ef22b2431c803b0fee399a03ac075085a2ac407b813b147a0caa07bc32b206625ca03ac49d12c62a54177807481eb2b440fe82171bc503be6c680ef1b4a082c6bb40ef840608746f140d981b2307c1108cb081b3087410d8c248117022c10e821b188d022e61b82211a2d01b60fe8c2b07e631a2034c215041233841f98dbe80c7018c034801300da022c063c05b150239244f3408b818e01b607a812905ee0b4c16a8f750116004c03680d9085602941fd80ef062203da077c9610fba01aa06cc4b901b20544077827d02d6256206cc26f002612941d381011a363b440fd821301b234cc0fa8d5a80db0b4c16a8f750116252c16982d51eea022c16a84b900da269207ac2d305aa3dd404584b901ea05cc457827301ef004c21580a507f603ec68d87a1043a356a045c08b04de035c2528013074e040468d80a5043a03dc07d87a11ab5022e06b84a500260e9c080805b00d6172c68d818701150406009830d062201aa07bc48f05be03dc57a40fb9a66017410482030b2e313479e8d1a81ef2bec525915715ed03d64d189a908be24da079cd1b030e252a078c2211c1103be45d88bf174622b2075cc3d187e083c61b40e784e235f46b6825b1ac1031e009896280c719fc00980c705aa10b433f80bd0972018c072c2e112ed03262ba80c90df1038e2078ec11589033e2318ac481973cfc43e405193722b6c02840c9811e4112063c0bd12c502fe6d38e37043e328a05ccb29164a2c245748654815b00a406a89a080f70304062893c80eb048c85787070e3203240a840738a6a2e3a038cef11c8901a605e89a680c706844d0405f8b7625ba023c98b126e18044d4402f817a2dea009c01300d2011c01782d9009e0b4c03c844d00be40ac59c88fd14160404225813b1f4a1bec37e8bf10e1644147bd8b31078a2cba02fc013005e013c0bb807905a60b64023806900be2cf459d8fd7167100be009804700d200bc4668a5914960b54031810114d2275c225813b1f4a1bec37e8bf10e1644147bd8a61078a297a023c0690026011c16c804f00f205dc2268071000640ac090810100e601d44868a2505e615ec8b78b5b08920f3c5a840758c8204842bc86fb0dfa2fc485888c7132e00a434f8fef0b4e0c7c8238a1a80e724445c38a290af204ec37d86fd17e21c2c8828f7b16d60f145af40718026011c027817700f20b64034805f0972048408080710c8201cc0b881250692182c1f382e31ef22e12039c073170a1d0c51240738202112c7eb8075144d01c60908b89170e18f47c14047805e004c014806900e21284466807314da0adc52582db0202011c776815102e210fc4eb807585e606a2039d1b1000630ec89e89d705da297c57f8a6680e301a4009802f14d601c45368121056e0b6c5258cf702a23c040b8874313ad01c6017806900263bec4eb80710daa2f8c5254071856e0b6a034c07505a6262c0098075009e11340bb82d900d2000c815849d089a26944d488dd126d01a60098075009e05dc03c82d900d1017e226849d09d213041f4802909623bec05d86b90d76017c08280f3090a15b408d83991ed20e6c0c987fc80d3269c4d28615089618f40908069135206447cf4069934a127405d86b91b12017a031c171019604ba009c02f0026018c53282d31669018e034801300c60a2c22280bd01ae016c174859d094a05cc34f90c317ee19e4176807105a601e48b78a0a80e30ba435481f714e620fa034c0131b7601d2009c063005e0484009806900e20ba42ce869f0c1601ec16c80790202423c5bc4069802601a405e40139342018c145844500ea0b64027807305d2167425280e70d3e44f486186270cd6182c4d28817002626a2039c07500f20b644d3877f134901a61748063056e035c02d84a5227a05cc17f8bf68027042c00985430f89018e05682d300f2018c4c58b3500b639245054063815a01e402782d900d2018c3b28101094a2ddc4848b790896150437e863d024201cc7bc8b4d0c16113c1bb8f2323722d62031c9a1015a0b640318069009e12944d289a309860d443cd80f7133102b6017894b14ca016c045ca4b1c92275a03dc069005e) (q (ReplayFast.packedGroup 6 0xc443888155041234ac65f83f31a6101a648f80691bde01f40ff8ce307e6373a037c013032901b60438221111d01a6034806d111d0056186830b00de026c1858015061a004c01d80b501422e9c5d28d1100fe15d43fc888880ff0c345d28ba7002600ec0a980af00fe02b422d8cbb05621a6434a911b0df102d6009803b0f120a5c422888881430c2c18680130076054c05a8d3505520a9c6a08cc10d32028205ac0130076054c1858015061a08448d6830d002600ec05086970d3602b44448ba1173e25fa056c30d01421a5c009803b015e01fc1f781f517520eaa050c013019200ea04dc30b061a004c01d815300de10b4031801300760354079406f802600ec3ac89811ea6152200ac30b002601bc057845b061a00544c091b10076054c04d80ad0602049414b86bf016a1a6466b83a9014102d63ba87ad01d20a9c07340af802602d2056c0130071026e031809a814302840a8406f8616004c01d8153016e38cc3ac8197032a45dc56f8f53080e134c0048151053a01bc04380af015a2d1c15581ff138902de18680b7002600ec1178574816f0c3405b40e78346039c0a5410b82a61a7a084cdef00fa086467d8e1b07e6388a006c00d0dad040e0068632820300342c840fb801a163a07cc00d14a103de0068efc81db00343e540e5801a3f32070c4930b02050a039c073173614dc5c640738a6601ca05cc4d71e8500c605c8d93006237c205cc0b9041e087470140b99b46085c6bf40a1814202e205bc013016d035e009803b05ca0402067c013163600ea066cf530041030e17280e4817f004c067803a8143004c01d81e90142335c0a885cd03f6369c6d083f319b902e66f28ce707e6377a05bc889007502c60068a2b0b5613942b286328097012c6cc8c5f04423692025c0b100963892058c21d016102ce009808b007502c610d8c9e8117022c1fb406f8162271403783f313b102c6100820d111d02be6f48c8303fe3722056c8e719c9028e009850f0075026e8d880ac80df377463440278b3a00ea00ec5f9017500660c0817d2232403c01d400b847e2b1401d400380060c2c00580130076054c0c0817d014221fc05b8027003236146e282a9040e03b47054019830205f44a1802902fa007400c887503f61a5c1ce8bb5176e21dc40a848500b6051a013c18102fa060c6c78dcb03f637aa005c0fd0007004c01d88530006002c013818102fe0b42013c2e11105000e001800b860a004c01d818102fa2b2a001c003002600ec0c0817d01de004c01d817d0016006455085f92131000e42980130076000c16f88148007060443d8003110e139426f85d1004e16ec6e9402790f6221c272817f09be17442dd8e1704b636ca010c759032a010407a401f80261e8200ac0131755003640b801500b6018c01380c301660c6400f80f9080e182c00687c3104d0036006801500c6030c22184cd1c92213a006c02701660c6400f80f9080e182c6538015091e016c03184a51556003403788351c9202e200fc0b3004e329c00a80630186110c2528aab001a0084800801f0f36228c446886b0f1e3ee2010c01500b6018c71f8826803f005403180c30886004c01d8cc3099a0274400401b85be026a00ac0bf10f10036406800d003602c400a801f0026003426a803b033a0c2c0504015802a007e271801b03ed0056006801b004e2034058801f002a028c2ce80bb01ea0a2401040a3801a006c40680b10076028c2fc8ad28147003400d880d0162135405d839101e9009e01380cd002600ec27184d50b622b84057889f104222442c280a3193d02be059831900520eec07b40278026003400d80af004d03360618443001a007c00d801500c60334412886900b612fc41840cd80c6030c2218013017a204c06b802710361b243cd878f0ef62042013c0b3004e138c26a80cc81af003400d80ae819b128c07d40bf957202ce0598027079a035c00980b309c613542d5880f108602fa061c06f110102ce06180130076033405980e10b02208a070c01309c6135406b80b30b5602fe273806f09aa035c31483bd1c6d02ce009803b09ce01bc26a80d70c52009c00684e3003e006c00a83c7016616c47ab8103051a06641de80be819b030c06b88248187004c01d80d70186227c172806f113a043c0a884e709aa18a4006801f022a217c0ce8f9302121e0466d80cd0fd2087c34540d78226035c009800d09c6006c057810b01c1044e089881700b621e2089c0130076009c00684e3003e006c26a801502e20f347ab83c50b5a017206bc8171556035c2508878821707cc013831d0636044a037c319001a138c00d84d5002602bc03781f302162ae47438b0f0b520f84081828f0aa246ac60281168217004c00684d5033a0034085806f09c6004c00d81f3015e00ec08c900f05b20a3a08cc2dd0202205a08bc013001a006c057803b0232040a037c013001a006c0578027063a138c18d81f300de044e44a8117078101be2718013003607cc00680af00761354089806f02060a340cc811981ee0c3c1e8406f8bf2138c009801b03e6003426a819d05b2009c00684dd002a01bc0d38249079617d43a5840c8227138c009801b03e600340578113022f17ac2f981028227004c006801b015e00ec01384b3063a0fac26a8669078e059c16c81990226045c1818b030535045e00d90990bf2) (ReplayFast.packedGroup 6 0x51c0ae804e8033194c188801900520f4c00991c502722b4a00cc02907a6004c8e280f50032313c2fe401987a6004c8e2802901d204c40ac81510a0e03d400c84c500a603ec886806d10963352042c20b193d017e25080130052056a010c11b027e3aec66a400f8146004c010800f00f20494089811502c6001c26881f72399003e00783d3002647140108013014601440518013004223a400783d500be3eb4045405f8146039c074807900be024c15283b680430c1c010405f8ad607da02dc01302ba04440a8832f07a64714184800301ea01b4288813d000e07dc26284e101f618aa010c00f07a6017c00980a30042016c03c82db238a1154074832f028e01860a580ac80b7008400783d300be004c051828d238a016c0b8806111d2003c1e98013238a028c1e680d3010e03640424087818203144ff4061825a03ac3c9405b801e028c1e9801300be0a348e28021079a016c089812d000a001c3c980d1208603aa02dc00f01460f4c00991c50042022a013c1450025008605180210bf20c4a010c00f02e20f4c00991c50272017c051802101d6009a010c013014601e4010402780260a342f68125010e018410d820318cd003e00780130146009c019c19b1595009e0518027016a00cc007805b00be17b417f8001011a459a013c0b70066003c05180bd0bf2009c07340bd80262bcc05e8198816f028c007801300660494146819a816b00cc00980b500f2049205ac0a3016e02d470c40b780b6017c07540b5801e004c05180b70eb60a3400780a3002602dc3ad80330bda017c05a821b010d02de05b820f1ae502d6019800f00be004c47480a304e602d42f680870406376a043cd731b3a099412f8caf1cda359a019c00f00b6017c00980a3006603c40758087051a058c70c812f0416080c6cd412f9ae608746ec40f1801e004c05180c70066003c00980a3051a0c240b18a9a8067003c02d805f0026028c07a803301d70dcc4fc40c9802604e405f400f80b605cc00740439bee03c463f400f8026003c0fa808f008613440a080130146065a007c01311d209cc02f80a3019204dc0038093027603ac14685ed001e2c2c000812f187230741358c48825f017c00988e9013a086c0af8d0a8193004c045812d051a34dc61e82211a7d016e579805b12ed008601080e680bf028c064806315e604a417b801307a605c48e2812f05a6017c0a28ed1079a03442fc8005022602ea064c9f911d203040ce80c9085a06841ea819e83430f544748013013a0f4c8e280a3079a034c71a80da819306744fc8f7507aa03240cfc8e90182004c1398989082a25e2064c9f911d203040ce83d3002602748e280c9079a034c60e40c991d206741e98013238a27e404e83d51eea004c4748079062201dc18380c914ae004c474827d00ca2f2a0cec06315e5066e063808915a50666061898681f7136407d41979aa6356c10e8d1a81f7138407d40db91f2036c503419587a6471205bc1fd016d01ce039860e81ff20fc005402b805603fa099c133002505a60b1801280a7014c00940f78cea000c07b86f70c0613b2013c169004d064e8a99087066603a2073cad301cd03ee07d80e581ca1a8a074c40f01d1064630989de831f063c5d78bb3042e2ec20c7c18f041e08745dd418f977a084c5dc418b9822306c3438c168137027404d41898316063c0c48be8831f084c10b8bea8317301c5f7820f181d062610e8c0081d7062407582150e7106260758d370436343a0c2cc6f0402327a095c12b0bf905560aa86990575055609e800719aa05541868548830707748ee41819dc61bb45f887710fad021e0c080871bf207f46ec4087842e021a0c0ce151b9a08046f640a18142004a07fc4f1069e03fa0bfcc85186a0aac651417d9346006c02d8a230036018c59b8601170505e60fc873a82eb07e487240cd83f203320b7c1f91d19038e0fc84aa816307e405840b983f202e2010c1f90041032e0fc80ca807707e40714013802600ea0b6c1f9147101ae0fc806a82d707e4344403983f200e20b4c1f910c9059e0fc8f3c801f07e4007413383f204ca0b2c1f9143d058e0fc8980812307e4048415d83f22d820adc1f914a505660fc83ba82ab07e43c8415383f221120a2c1f9028905360fc8baa826f07e409b414b83f245da0a4c1f9212d051e0fc8ade828707e444c414183f2433209fc1f91c9d04f60fc877c827707e4873413983f21e8209ac1f9209d04b60fc8f52825707e45fd412583f21d62091c1f91c65046e0fc8bfc823307e473a411783f2067208ac1f9032d044e0fc8194821f07e4147410983f216ba079c1f90b6103a6122803a81cf08f401d40d583f216aa00dc9a3002600ec00d8af4819309cc17a8c74816f08040ff81fb1c2a321c0448d90815b004c01d840500fd02860eb81dd009e01e416981f90b6607e45b0800105c20b7c05b80c9134e2c7c25280070142010405682a319c2082461640c983f244a444d80c6816f07e45b0800105be0b844d381fd042a07e458f84a5000e010402280a1015a0a8c61540b58ea629ec0fa875a815b02b463881fd18c502b610a82091b71028609b8aba804b009438e409b91b230d41f98ca2810f082c6de407f82a201b6084806d042a085c64a8c9d07e630c2037c01322ee38cc56f8407002a00ec037800700821a7c09b815100d2))) (q (q (ReplayFast.packedGroup 6 0x18c02386d5083a0c14687403d80260b6401e804d002a0112026c2d9129600444d0844500c6262c18288af0daa315c4d440458066033458d808f03ea04aa01ec0111342018c4c581210a9e26643ff88ae802300440284015802a03f2011c051002600f4011899b15b226844d28443115e1b243cd8f390f1e1e643b4848b00c6262c32e90b51332252c027844f07961164387899c807b268c02889a1134a110c029402380a226844d28063131601840118151091201343059040804701842cd84a713522694031898b0c0a24dc25b88af102a00f4011804480c326a44d280631316110c4d3805b831a264a02cc9a900a2268403180711315014e4d480631806262a028c013115e01441e989a30502014c83a83cf078a05c44cc899d126e0474033818080a701441e989a5115e004c4d1828113520f3c4cc843d078a2672028c013003e266c56c91c500a22694002840913450146028899d00262b644cd88af00a60f544cc805b0fe60b640a880591295016e0b88d19126d014e028899d0026471456c899b003e26a44d185830b72175464d40518026471456c801f00a20f340be40518812266a026c59b0d3e013c00a404580c6262c194865d1331008e00980cb0c4e011407d8022808b004c34a8015051a024401fc155014d00f645783d30946108c228844f133200f47c780f71d4d00f64d289a100ea26a2015c00f15e9005e3808017030a327c01e8217194208a4648401784de086410a81ff1c4a378c05181551c6e00ac0229195002d00ae10c832f1c5a045c08985071c62060c0e38c17005636da01ec70104de061464f85df0abe085c64880a302aa0cbc6518c9709ea0c5401f81ad007a045c2698507232e3264642851502f617fc810878b03ba185c3a68083179900f60518045007900fe0518113029600f68ca817e804f3a945f64025874a0422011c04b004305d4077401d8046027a00bce1105563412006c025010e004c027800d06220c14010801c801b004c0128087009e052c00b908700a60034014807f002e02ba012c00d005202fc0098305062200743f9804f004317cc0874017801a3bec0088021002e009c01f8025007900fe0108017004e0034009802906223a8c54d403d8042005c013800d002600a401d402581320f3c1e98013005200dc01f818917da0544027855b004a00c44ab814f0ab9009e020806880430f3c24f800d0052008407480f5010e3a0409983ac8043127c006801300520c14188801d0fe6131c627804f084602ec35c81230155005e24f800d002e004c0088029096a00841888ea30fe6131c027841f084610941648a9b079e1fcc027807707a6004c014805300d6009a010c00d0042004c014804d018d0086268800d002600a45b1400d8052007c1e98021062200342868aa70025008600f83d30026016c086849f0052131c20f8423074a00f428680210d7a313c0284021802612d4182802101cd016e00f83d300260044284800d0fe60e940a1849f098e108c00980291ec6056c1828064801b004c20e8307017205bc0064027831601cc013403d81aa05bc33e86b68023016c008801305b2043a00bc0290ff5004602d864508aa004c450801113ca02c2008c0110052014c05f401190720434001805b0c8a115401484b500c201ec04681df0a8e153416b8103012a03b41f68f29052e00f40088017068a175c1e28092812b15c42b2800a812712bc005408d80f6018441c809300f6018441c805b005219f40468475060e39e2049c05b0052422c7448e91012a134407f408d99e23a4404a80fe80f701ec23a83111cf101ee1828ed880d71dbc0338a5c80c320e4001854b01f20c1402d88390a961514001810300d6154422a810d079e12bc014800b00c203d2035c3c91ced016e1e9802900b61b52030d13b156620e202dc013003e05b48e2809301ea016c0b0405f88aa00a400982d9062203a4029812300c100ae06e82750055007e02f830d002602bc00f8ad30622017a034c11700250196073831302ee01ba02fc013015e02a202bc0a100dd01560448aca807b199c21a82c50079009e60a8c0d04162ffa00ec6bd0d76108c46b4019809605340774005804e001400c87f302a2007402783d507a6004c01491c500aa064c02b83cd00be184c58e812d123d017e06991c5117a232c48b846d110a308a02bc055002600643f9804f00521284037806a80ab007402a80290bf21a7a02ac3d30026471400280190fe6054400e8029115e243c30982e5120a323a013c019003a0f4c00991c500ae0c1401380290bf24732002c3cd0032015400e83d30026471402b8305004e410c77d87f302a200a40028129024e17e406880930f26212c843805e800b006402a801d07a6004c8e28057060a009c82187f3009e00a476880d1000a17e4089809280bf026c0c6405787a600a4034808d019101561e6801907aa1fcc027807707a6004c8e2805500ca015c03d809d1791015e0698bd480ab034c03b8055013a2f2402b8c1c803b00643f983d300a6194c0098029003a443402f809311fe022a049c013238a02ea02fc0e3219d00761e980130052471402f801d01cd02360098029010e0544843804f00de052c036856b0a1a03ca043c15d002501a61e9802901ce03d4286805300d20f54290406981ce004c0a89087009e052c03440538026) (ReplayFast.packedGroup 5 0x471400f80b2800b001c3f9801c800700140158007001a002425088c10006007c01283c5004209bc005897d130a262421e89788017001c0048003004a1fcc088800d0972025a001c0050026000c0854009800e1fcc0a88005001a016400480d715f100260158013130e03844c440058026001416f800d0045001600387f3000a004c007800b002600a40048003027227ca004c029000e002400f83a10fe600b2004c029000e004c005808a8007001c3f98005000618b431784db0011002e00387f30026002c027810f032a004a005c0070fe600140098029009e045401080250016023c0fb84d9012a006c2fe83d50ab1006e0148095001a004c25c801b225e00c48d18df6804b0e9400f4021800a004c00387f30052013c08a80ce800f001c24e844d004a007c1d08401020a0084009815d005204dc4f94025800e004c0ae80430043001c0098153004e4712003c0050026003c003401d800a004c007c04f0229001e1888006801300a425080e4800f003c009802901d2471424f803b0012001c005818f02e212c40b2801d0ae61daa00ec02901fd003e0098029154d0016009802102ba0014027814a800b001401480210a221434009815d001e00948e2803d009e020400e4025801e003425c80050036009401480210a22143434f85070026057426884cf078a0f3c2e7824f10c2004c1408151006a01643098b0707662caa01ac1070d65003e00684b9000a006c012802900421444286869f0a0e004c197815d09a2133c0b88151006a47141e283cf0b9e05ac0074035802600840ae815100521444286832f062201b2007c24f10c2055c00786190c2e00d2007c19101b50016012802900421444286869f002605741e98005001e004c197804f0296058c0a8891b00fa420c17089d0804b0084286801305b205a402f9075025a0072010c053004a008400f85090006133c269805122c6004c0149075009e23c4160810f0625009601085090052014c54f8003099e134c0108051003e14042d08013004a41d41e7802900f2037c0878b1280b32c9c06b898480a7008400f8003099e134c02885a1002600a401283368043134400980290042004c021c0290095005e00b804280a3040400f403d9d5600f403f8012809b030c009404789a2045a022c2cb02cd00f684383cf1d01004600889a5004600344d080631316110c457811f126e46c44d3848d216a1dfc3c34011802600444d08063131600f44d1804501fa269c023893705de09d4061845c808f00444d08045134e018c4c5844514fa016c4d44045807a268c02291b100b101160098011134200f44bb82d91296061c4d1827f00de)) (q (ReplayFast.packedGroup 3 0x5600280331bee005c1098175006e011c6cc401180260b7c008400b801600540078374802b004c09c800500260154569400f80220134017400b800a015c009801f0272002a006c0050026129c0ad800b000a015a005c005002627cc1d2800501de004a004c0051c49001e0038de3044231ba003c2090109001618680051a66001c62682dd002607fc0524007861a004c002805d01120c2c0028d331a3607ec6a1400580260c2c09c80fd002a0c3402784a5000a02bc003869d023204148c28574800f0014057803e800b0054027830d029a03f4252857502360cbc02483ad011e04d2001c029000e000c83a80050026) (ReplayFast.packedGroup 2 0x6001400580130002031c0a680168003002c00880090002003c00580130012001c00691c4800300140098007008205240008cb91bae076401c80451685001e002800717a500260088013001201e40964011800a002c00c801280130014005801300220024000801523b203bc025808f02f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25836 : (runProg 6 (evenMask 217) (s25836,get4 s25836 0) p25836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h72 h76 h78 h87 h90 h92 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25836 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4004 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1099,(R Z5241 u90 90),Z1099,Z1099⟩,⟨Z2203,Z6820,Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4544 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1217,(R (R (R Z5432 u29 29) u90 90) u93 93),Z1217,Z1217⟩,⟨(R u109 Z2325 109),Z6983,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3163⟩,⟨⟨(R u12 Z471 12),(R Z4848 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z5620 u90 90),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u113 Z2549 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3436⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5122 u78 78) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z5748 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2749,Z7430,Z2749,Z2749⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z5263 u29 29) u93 93),Z1115,Z1115⟩,⟨(R u107 Z2228 107),Z6892,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2983,(R (R Z7790 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z263,Z4716,Z263,Z263⟩,⟨Z1312,Z5453,Z1312,Z1312⟩,⟨(R u109 Z2358 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4891 u72 72),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1742,(R Z5645 u90 90),Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R Z7311 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3488⟩,⟨⟨Z960,(R (R (R Z5143 u29 29) u78 78) u93 93),Z960,Z960⟩,⟨(R u104 Z1981 104),(R Z6040 u16 16),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2777,(R (R Z7473 u64 64) u128 128),Z2777,Z2777⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1145,Z5308,Z1145,Z1145⟩,⟨(R u43 Z2247 43),(R Z6924 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u23 Z308 23),(R Z4769 u72 72),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u92 Z1387 92),Z5486,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7176 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3317⟩,⟨⟨(R Z639 u29 29),(R Z5069 u78 78),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u107 Z1818 107),Z5694,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2659,(R Z7341 u16 16),Z2659,Z2659⟩,Z3575⟩,⟨⟨Z1008,(R Z5176 u78 78),Z1008,Z1008⟩,⟨Z2048,(R (R Z6598 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2808,Z7574,Z2808,Z2808⟩,Z3817⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4460 u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u23 Z1162 23),(R (R Z5366 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 Z2305 45),Z6959,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u92 Z3087 92)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4810 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1537,(R Z5593 u90 90),Z1537,Z1537⟩,⟨(R u113 Z2515 113),Z7215,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3370⟩,⟨⟨(R Z749 u16 16),(R Z5090 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1873,(R (R Z5732 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u49 Z2686 49),Z7399,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3654⟩,⟨⟨Z1031,Z5206,Z1031,Z1031⟩,⟨(R u104 (R Z2101 u72 72) 104),(R Z6766 u16 16),(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,⟨Z2847,Z7628,Z2847,Z2847⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5246 u90 90),Z1103,Z1103⟩,⟨(R u43 Z2211 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2942,(R (R Z7684 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z218,(R (R Z4552 u29 29) u93 93),Z218,Z218⟩,⟨Z1240,(R Z5437 u90 90),Z1240,Z1240⟩,⟨(R u45 Z2330 45),Z7002,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z478,(R (R (R Z4854 u29 29) u72 72) u93 93),Z478,Z478⟩,⟨(R u96 Z1659 96),(R Z5624 u90 90),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2553 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3451⟩,⟨⟨Z904,(R (R Z5126 u78 78) u90 90),Z904,Z904⟩,⟨Z1949,(R (R Z5752 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2756,Z7436,Z2756,Z2756⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4210 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R (R Z5267 u29 29) u93 93),Z1126,Z1126⟩,⟨(R u107 Z2233 107),Z6902,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2993,(R (R Z7796 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z270,(R (R Z4752 u72 72) u78 78),Z270,Z270⟩,⟨Z1316,(R (R Z5459 u29 29) u93 93),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3211⟩,⟨⟨(R u107 Z557 107),(R Z4897 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1768,(R Z5651 u90 90),Z1768,Z1768⟩,⟨Z2626,(R Z7323 u16 16),Z2626,Z2626⟩,Z3496⟩,⟨⟨Z986,(R (R (R Z5147 u29 29) u78 78) u93 93),Z986,Z986⟩,⟨Z1988,(R Z6244 u16 16),Z1988,Z1988⟩,⟨Z2781,Z7503,Z2781,Z2781⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4368,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1150 23),(R (R Z5316 u29 29) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6929 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z322,(R Z4781 u72 72),Z322,Z322⟩,⟨(R u92 Z1394 92),Z5493,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u49 Z2490 49),(R Z7184 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩,⟨⟨Z677,(R (R Z5075 u78 78) u90 90),Z677,Z677⟩,⟨Z1840,Z5705,Z1840,Z1840⟩,⟨Z2665,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2665,Z2665⟩,Z3613⟩,⟨⟨Z1018,(R Z5182 u78 78),Z1018,Z1018⟩,⟨(R u104 Z2080 104),(R Z6715 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2821,Z7584,Z2821,Z2821⟩,Z3829⟩⟩,⟨⟨⟨Z160,Z4508,Z160,Z160⟩,⟨(R u23 Z1166 23),(R (R Z5370 u29 29) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 Z2309 45),Z6964,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z4827 u29 29) u72 72) u90 90) u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1560 96),(R Z5597 u90 90),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2519 113),Z7229,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3380⟩,⟨⟨Z773,(R Z5095 u78 78),Z773,Z773⟩,⟨Z1879,(R (R Z5736 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z7406,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩,⟨⟨Z1042,Z5213,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6781,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7639,Z2867,Z2867⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4140 u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z5252,Z1107,Z1107⟩,⟨(R u43 Z2216 43),(R (R Z6855 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2957,(R (R Z7729 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u65 Z227 65),Z4632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1270,(R Z5441 u90 90),Z1270,Z1270⟩,⟨(R u45 Z2334 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z4858 u29 29) u72 72) u93 93),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z5632 u90 90),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u113 Z2557 113),(R Z7296 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩,⟨⟨Z908,(R Z5132 u78 78),Z908,Z908⟩,⟨(R Z1965 u40 40),Z5854,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2763,Z7453,Z2763,Z2763⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z5289,Z1131,Z1131⟩,⟨(R u107 Z2239 107),Z6913,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2997 u90 90),(R (R Z7845 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4759 u72 72) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1326,(R (R Z5463 u29 29) u93 93),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7078,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5058 u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1778,(R (R Z5656 u29 29) u93 93),Z1778,Z1778⟩,⟨Z2645,(R Z7330 u16 16),Z2645,Z2645⟩,Z3517⟩,⟨⟨Z992,(R Z5163 u78 78),Z992,Z992⟩,⟨Z2008,Z6314,Z2008,Z2008⟩,⟨Z2785,Z7517,Z2785,Z2785⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4425 u29 29) u90 90) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1154 23),(R Z5346 u90 90),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2271 107),Z6934,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4794 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1412,Z5504,Z1412,Z1412⟩,⟨(R u113 Z2507 113),Z7189,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3335⟩,⟨⟨(R Z694 u16 16),(R Z5081 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1858 u40 40),(R (R Z5722 u29 29) u93 93),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2674,(R Z7368 u16 16),Z2674,Z2674⟩,Z3635⟩,⟨⟨Z1022,(R Z5190 u78 78),Z1022,Z1022⟩,⟨(R u104 Z2087 104),Z6734,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R Z2835 u87 87),Z7601,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4528 u29 29) u93 93),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1202 23),Z5387,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 Z2313 109),Z6971,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z434 65),(R (R Z4832 u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1590 23),(R (R (R Z5602 u29 29) u90 90) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2525 49),Z7239,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩,⟨⟨(R u96 Z813 96),(R Z5100 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1883,(R (R Z5740 u29 29) u93 93),Z1883,Z1883⟩,⟨(R u113 Z2720 113),Z7414,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3680⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5219,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2155,Z6793,Z2155,Z2155⟩,⟨Z2873,Z7655,Z2873,Z2873⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4157 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,(R (R Z5259 u29 29) u93 93),Z1111,Z1111⟩,⟨(R u43 Z2223 43),(R (R Z6882 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,(R (R Z7775 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z247,Z4684,Z247,Z247⟩,⟨(R (R Z1302 u90 90) u93 93),Z5446,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u45 Z2338 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3202⟩,⟨⟨Z512,(R Z4878 u72 72),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5639 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7305 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩,⟨⟨Z932,(R (R (R Z5139 u29 29) u78 78) u93 93),Z932,Z932⟩,⟨(R u104 Z1972 104),Z5868,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2772,(R (R Z7460 u64 64) u128 128),Z2772,Z2772⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4272 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,Z5300,Z1138,Z1138⟩,⟨(R u43 Z2243 43),(R Z6918 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R (R Z7852 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4764 u72 72) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1371,Z5481,Z1371,Z1371⟩,⟨Z2435,(R (R Z7144 u64 64) u128 128),Z2435,Z2435⟩,(R Z3260 u128 128)⟩,⟨⟨Z618,(R Z5064 u78 78),Z618,Z618⟩,⟨Z1782,(R (R Z5660 u29 29) u93 93),Z1782,Z1782⟩,⟨Z2649,(R Z7335 u16 16),Z2649,Z2649⟩,Z3553⟩,⟨⟨Z999,(R Z5169 u78 78),Z999,Z999⟩,⟨(R Z2021 u40 40),Z6458,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2795,Z7567,Z2795,Z2795⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4445 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1158 23),(R (R Z5352 u29 29) u93 93),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z2297 45),Z6941,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3076 u28 28)⟩,⟨⟨Z356,(R Z4801 u72 72),Z356,Z356⟩,⟨(R u96 (R u92 Z1457 92) 96),(R Z5589 u90 90),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨(R u113 Z2511 113),Z7198,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨Z724,(R Z5085 u78 78),Z724,Z724⟩,⟨(R Z1863 u40 40),(R (R Z5727 u29 29) u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2678,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2678,Z2678⟩,Z3644⟩,⟨⟨Z1027,Z5199,Z1027,Z1027⟩,⟨(R u104 (R Z2097 u72 72) 104),Z6759,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R Z2839 u87 87),Z7608,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4536 u29 29) u93 93),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1208 23),Z5412,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u109 Z2319 109),Z6977,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z459,(R (R Z4836 u72 72) u90 90),Z459,Z459⟩,⟨(R u96 Z1605 96),(R (R (R Z5606 u29 29) u90 90) u93 93),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2529 49),Z7260,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5118 u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1904 45),(R (R Z5744 u29 29) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2736,Z7423,Z2736,Z2736⟩,Z3686⟩,⟨⟨Z1095,(R (R (R Z5236 u29 29) u90 90) u93 93),Z1095,Z1095⟩,⟨Z2178,Z6801,Z2178,Z2178⟩,⟨(R u104 Z2882 104),Z7663,(R u104 Z2882 104),(R u104 Z2882 104)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4008 u29 29) u72 72) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R Z5243 u90 90),Z1100,Z1100⟩,⟨Z2204,Z6821,Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7678,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z4546 u29 29) u93 93),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1220,(R Z5434 u90 90),Z1220,Z1220⟩,⟨(R u109 Z2327 109),Z6988,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3165⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4850 u29 29) u72 72) u93 93),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u96 Z1653 96),(R Z5621 u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2550 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5123 u78 78) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1930 109),(R (R Z5749 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z7432,Z2750,Z2750⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4176 u78 78),Z35,Z35⟩,⟨Z1122,(R (R Z5264 u29 29) u93 93),Z1122,Z1122⟩,⟨(R u107 Z2229 107),Z6894,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2984,Z7792,Z2984,Z2984⟩⟩,⟨⟨Z267,Z4720,Z267,Z267⟩,⟨Z1313,(R (R Z5455 u29 29) u93 93),Z1313,Z1313⟩,⟨(R u109 Z2360 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u43 Z531 43),(R Z4892 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,(R Z5647 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3489⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5144 u29 29) u78 78) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u104 Z1982 104),(R (R Z6097 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2778,Z7479,Z2778,Z2778⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4356,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,Z5310,Z1146,Z1146⟩,⟨(R u43 Z2248 43),(R Z6925 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z309,(R (R Z4771 u72 72) u90 90),Z309,Z309⟩,⟨(R u92 Z1388 92),Z5487,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7177 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3321⟩,⟨⟨(R u109 Z657 109),(R Z5070 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),Z5695,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2661,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2661,Z2661⟩,Z3578⟩,⟨⟨(R Z1010 u28 28),(R Z5177 u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u104 Z2076 104),(R (R Z6599 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2815,Z7576,Z2815,Z2815⟩,Z3818⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4464 u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u23 Z1163 23),(R (R Z5367 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 Z2306 45),Z6960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u92 Z3093 92)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4811 u72 72),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1538,(R Z5594 u90 90),Z1538,Z1538⟩,⟨(R u113 Z2516 113),Z7218,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩,⟨⟨Z750,(R (R (R Z5091 u29 29) u78 78) u93 93),Z750,Z750⟩,⟨(R u104 Z1875 104),(R (R Z5733 u29 29) u93 93),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2688 49),Z7400,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3656⟩,⟨⟨(R u92 Z1032 92),(R Z5209 u90 90),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R (R Z7629 u64 64) u128 128),Z2853,Z2853⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R (R Z5247 u29 29) u93 93),Z1104,Z1104⟩,⟨(R u43 Z2212 43),Z6834,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R (R Z7687 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z221 65),Z4589,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),(R Z5438 u90 90),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u45 Z2331 45),Z7004,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z484,(R (R (R Z4855 u29 29) u72 72) u93 93),Z484,Z484⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z5626 u90 90),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u113 Z2554 113),(R Z7293 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨Z905,(R (R (R Z5127 u29 29) u78 78) u93 93),Z905,Z905⟩,⟨Z1953,Z5799,Z1953,Z1953⟩,⟨Z2757,Z7440,Z2757,Z2757⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4212 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z5281,Z1127,Z1127⟩,⟨(R u107 Z2234 107),Z6904,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2994 u90 90),(R (R Z7817 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z272,(R (R Z4753 u72 72) u78 78),Z272,Z272⟩,⟨Z1317,(R (R Z5460 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z559 u76 76),(R Z4901 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1771,(R Z5652 u90 90),Z1771,Z1771⟩,⟨Z2628,(R Z7325 u16 16),Z2628,Z2628⟩,Z3498⟩,⟨⟨(R Z988 u87 87),(R Z5157 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,(R Z6248 u16 16),Z1989,Z1989⟩,⟨Z2782,Z7504,Z2782,Z2782⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4421 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1151 23),(R (R (R Z5341 u29 29) u90 90) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6930 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z344,(R Z4782 u72 72),Z344,Z344⟩,⟨(R u92 Z1395 92),Z5494,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u49 Z2495 49),(R Z7185 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3325⟩,⟨⟨Z688,(R (R (R Z5077 u29 29) u78 78) u93 93),Z688,Z688⟩,⟨Z1841,(R (R Z5719 u29 29) u93 93),Z1841,Z1841⟩,⟨Z2668,(R Z7363 u16 16),Z2668,Z2668⟩,Z3620⟩,⟨⟨Z1019,(R Z5184 u78 78),Z1019,Z1019⟩,⟨(R u104 Z2081 104),Z6719,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2827,(R (R Z7587 u64 64) u128 128),Z2827,Z2827⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4512,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1167 23),(R (R Z5371 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 Z2310 45),Z6967,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3105⟩,⟨⟨(R u1 Z414 1),(R (R Z4829 u72 72) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z5599 u29 29) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2520 113),Z7230,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3382⟩,⟨⟨Z774,(R Z5096 u78 78),Z774,Z774⟩,⟨(R u104 Z1880 104),(R (R Z5737 u29 29) u93 93),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2714 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3674⟩,⟨⟨(R u23 Z1045 23),Z5214,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6784,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u104 Z2869 104),(R (R Z7642 u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4144 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z5255,Z1108,Z1108⟩,⟨(R u43 Z2219 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2958,(R (R Z7732 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z232 65),Z4636,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R Z5442 u90 90),Z1278,Z1278⟩,⟨(R u45 Z2335 45),Z7012,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3189⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4870 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z5635 u90 90),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2558 113),(R Z7298 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩,⟨⟨Z922,(R Z5135 u78 78),Z922,Z922⟩,⟨(R Z1967 u40 40),Z5856,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2769,Z7456,Z2769,Z2769⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z5290,Z1133,Z1133⟩,⟨(R u107 Z2240 107),Z6915,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2998 u90 90),(R (R Z7848 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4760 u72 72) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,Z5478,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7090,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3237⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z5060 u78 78) u90 90),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1779,(R (R Z5657 u29 29) u93 93),Z1779,Z1779⟩,⟨Z2646,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3546⟩,⟨⟨Z993,(R Z5164 u78 78),Z993,Z993⟩,⟨(R Z2017 u40 40),Z6334,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2786,Z7536,Z2786,Z2786⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4426 u29 29) u90 90) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1155 23),(R Z5348 u90 90),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2273 107),Z6935,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3052⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4795 u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u96 (R u92 Z1444 92) 96),Z5507,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u113 Z2508 113),Z7190,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨(R Z695 u16 16),(R Z5082 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1859 u40 40),(R (R Z5723 u29 29) u93 93),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2675,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2675,Z2675⟩,Z3637⟩,⟨⟨(R u92 Z1024 92),(R Z5191 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u104 Z2089 104),Z6743,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R Z2836 u87 87),Z7602,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3859⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4530 u29 29) u93 93),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1204 23),Z5388,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z2315 109),Z6973,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z437 65),(R (R Z4833 u72 72) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1591,(R (R (R Z5603 u29 29) u90 90) u93 93),Z1591,Z1591⟩,⟨(R u49 Z2526 49),Z7246,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R Z5101 u78 78),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1887,(R (R Z5741 u29 29) u93 93),Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7415,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3682⟩,⟨⟨(R Z1091 u87 87),Z5220,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2175,Z6794,Z2175,Z2175⟩,⟨(R u104 Z2876 104),Z7656,(R u104 Z2876 104),(R u104 Z2876 104)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4160 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R Z5260 u29 29) u93 93),Z1112,Z1112⟩,⟨(R u43 Z2224 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2973,Z7778,Z2973,Z2973⟩⟩,⟨⟨Z249,Z4688,Z249,Z249⟩,⟨(R Z1304 u90 90),Z5447,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2339 45),Z7031,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3204⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4880 u72 72),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5640 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5140 u29 29) u78 78) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u104 Z1973 104),Z5869,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2774,Z7464,Z2774,Z2774⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4280,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5301,Z1140,Z1140⟩,⟨(R u43 Z2244 43),(R Z6919 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z300,(R (R Z4765 u72 72) u78 78),Z300,Z300⟩,⟨(R Z1383 u28 28),Z5482,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7173 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z622 45),(R Z5065 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1789 43),(R (R Z5661 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2650,(R Z7336 u16 16),Z2650,Z2650⟩,Z3559⟩,⟨⟨Z1001,(R Z5170 u78 78),Z1001,Z1001⟩,⟨Z2022,Z6478,Z2022,Z2022⟩,⟨(R u23 Z2796 23),Z7569,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4447 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1159 23),Z5358,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 Z2299 45),Z6942,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z359,(R (R (R Z4802 u29 29) u72 72) u93 93),Z359,Z359⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R Z5590 u90 90),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u113 Z2512 113),Z7200,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3353⟩,⟨⟨(R Z746 u16 16),(R Z5086 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,(R (R Z5729 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2679,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2679,Z2679⟩,Z3649⟩,⟨⟨Z1028,Z5203,Z1028,Z1028⟩,⟨(R u104 (R Z2098 u72 72) 104),(R (R Z6763 u64 64) u128 128),(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨Z2840,(R (R Z7611 u64 64) u128 128),Z2840,Z2840⟩,Z3863⟩⟩,⟨⟨⟨Z194,(R (R Z4538 u29 29) u93 93),Z194,Z194⟩,⟨(R u23 Z1211 23),Z5413,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u109 Z2320 109),Z6978,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u12 Z460 12),(R (R Z4837 u72 72) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u96 Z1608 96),(R (R (R Z5607 u29 29) u90 90) u93 93),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2530 49),Z7261,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5119 u78 78) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1905 45),(R (R Z5745 u29 29) u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2742,Z7425,Z2742,Z2742⟩,Z3688⟩,⟨⟨Z1096,(R Z5238 u90 90),Z1096,Z1096⟩,⟨Z2179,Z6806,Z2179,Z2179⟩,⟨(R u104 Z2885 104),Z7664,(R u104 Z2885 104),(R u104 Z2885 104)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R Z5244 u90 90),Z1101,Z1101⟩,⟨Z2205,Z6824,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4548 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1227 u32 32),(R Z5435 u90 90),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 Z2328 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3167⟩,⟨⟨(R u12 Z474 12),(R (R (R Z4851 u29 29) u72 72) u93 93),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z5622 u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u113 Z2551 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3439⟩,⟨⟨Z883,(R (R Z5124 u78 78) u90 90),Z883,Z883⟩,⟨Z1939,(R (R Z5750 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2754,(R (R Z7433 u64 64) u128 128),Z2754,Z2754⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4184 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R Z5265 u29 29) u93 93),Z1124,Z1124⟩,⟨(R u107 Z2230 107),Z6897,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2986,(R (R Z7793 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z268,Z4724,Z268,Z268⟩,⟨Z1314,(R (R Z5456 u29 29) u93 93),Z1314,Z1314⟩,⟨(R u109 Z2361 109),(R Z7053 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨(R u107 Z551 107),(R Z4895 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1755,(R Z5649 u90 90),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z7320 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5145 u29 29) u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u104 Z1985 104),(R Z6234 u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2779,(R (R Z7485 u64 64) u128 128),Z2779,Z2779⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1147,Z5311,Z1147,Z1147⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6927 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u23 Z310 23),(R Z4772 u72 72),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u92 Z1389 92),Z5491,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u104 Z2476 104),(R Z7179 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3322⟩,⟨⟨(R u109 Z659 109),(R Z5071 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2662,(R Z7344 u16 16),Z2662,Z2662⟩,Z3579⟩,⟨⟨Z1016,(R Z5180 u78 78),Z1016,Z1016⟩,⟨(R u104 Z2077 104),(R (R Z6600 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2818,(R (R Z7577 u64 64) u128 128),Z2818,Z2818⟩,Z3823⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4470 u29 29) u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1164 23),(R (R Z5368 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z2307 45),Z6962,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u92 Z3094 92)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4812 u72 72),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1539,(R Z5595 u90 90),Z1539,Z1539⟩,⟨(R u113 Z2517 113),Z7223,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩,⟨⟨Z758,(R Z5093 u78 78),Z758,Z758⟩,⟨(R u104 Z1876 104),(R (R Z5734 u29 29) u93 93),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2708 113),Z7402,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3660⟩,⟨⟨(R u92 Z1033 92),Z5210,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5249,Z1105,Z1105⟩,⟨(R u43 Z2213 43),Z6851,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,Z7703,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z225 65),Z4620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),(R Z5439 u90 90),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2332 45),Z7005,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z4856 u29 29) u72 72) u93 93),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z5629 u90 90),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2555 113),(R Z7294 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩,⟨⟨Z906,(R Z5129 u78 78),Z906,Z906⟩,⟨Z1962,Z5812,Z1962,Z1962⟩,⟨Z2759,Z7442,Z2759,Z2759⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4224,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5282,Z1128,Z1128⟩,⟨(R u107 Z2235 107),Z6905,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2995 u90 90),(R (R Z7829 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z273,(R (R (R Z4755 u72 72) u78 78) u90 90),Z273,Z273⟩,⟨Z1324,(R (R Z5461 u29 29) u93 93),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7073,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4903 u72 72),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1772,(R (R Z5654 u29 29) u93 93),Z1772,Z1772⟩,⟨Z2633,(R Z7327 u16 16),Z2633,Z2633⟩,Z3501⟩,⟨⟨Z989,(R Z5158 u78 78),Z989,Z989⟩,⟨Z1994,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1994,Z1994⟩,⟨Z2783,Z7507,Z2783,Z2783⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4423 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1152 23),(R Z5343 u90 90),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2269 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4788 u29 29) u72 72) u93 93),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1397,Z5496,Z1397,Z1397⟩,⟨(R u49 Z2505 49),(R Z7186 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩,⟨⟨(R Z692 u16 16),(R Z5079 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1847,(R (R Z5720 u29 29) u93 93),Z1847,Z1847⟩,⟨Z2669,(R Z7366 u16 16),Z2669,Z2669⟩,Z3632⟩,⟨⟨(R u92 Z1020 92),(R Z5188 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u104 Z2083 104),(R (R Z6730 u64 64) u128 128),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2830,Z7597,Z2830,Z2830⟩,Z3831⟩⟩,⟨⟨⟨Z164,(R (R Z4520 u29 29) u93 93),Z164,Z164⟩,⟨(R u23 Z1168 23),(R (R Z5372 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 Z2311 45),Z6969,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u1 Z417 1),(R (R Z4830 u72 72) u90 90),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1572,(R (R (R Z5600 u29 29) u90 90) u93 93),Z1572,Z1572⟩,⟨(R u113 Z2521 113),Z7234,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3392⟩,⟨⟨Z775,(R Z5098 u78 78),Z775,Z775⟩,⟨(R u104 Z1881 104),(R (R Z5738 u29 29) u93 93),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u113 Z2718 113),Z7411,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3675⟩,⟨⟨(R Z1067 u29 29),Z5215,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,Z7652,Z2870,Z2870⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,Z5256,Z1109,Z1109⟩,⟨(R u43 Z2221 43),Z6874,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2959,Z7772,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z237 65),Z4644,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1279 u29 29),(R (R Z5443 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2336 45),Z7018,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3191⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4873 u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5636 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7300 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩,⟨⟨(R Z930 u90 90),(R Z5136 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1969 u40 40),Z5860,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2770,Z7457,Z2770,Z2770⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z5295,Z1134,Z1134⟩,⟨(R u107 Z2241 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R (R Z7850 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4761 u72 72) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1333 u28 28),Z5479,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7110,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3252⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5061 u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1780,(R (R Z5658 u29 29) u93 93),Z1780,Z1780⟩,⟨Z2647,(R Z7332 u16 16),Z2647,Z2647⟩,Z3547⟩,⟨⟨Z995,(R Z5165 u78 78),Z995,Z995⟩,⟨(R Z2018 u40 40),(R (R Z6346 u64 64) u128 128),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2787,(R (R Z7538 u64 64) u128 128),Z2787,Z2787⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4427 u29 29) u90 90) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1156 23),(R Z5349 u90 90),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2274 107),Z6937,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4796 u72 72),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u96 (R u92 Z1446 92) 96),Z5508,(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u113 Z2509 113),Z7191,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩,⟨⟨Z696,(R Z5083 u78 78),Z696,Z696⟩,⟨Z1861,(R (R Z5724 u29 29) u93 93),Z1861,Z1861⟩,⟨Z2676,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2676,Z2676⟩,Z3639⟩,⟨⟨Z1025,(R Z5192 u78 78),Z1025,Z1025⟩,⟨(R u104 Z2092 104),(R (R Z6747 u64 64) u128 128),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2837 u87 87),Z7603,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3860⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4532 u29 29) u93 93),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1205 23),Z5408,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 Z2316 109),Z6974,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z440 65),(R (R Z4834 u72 72) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u23 Z1592 23),(R (R (R Z5604 u29 29) u90 90) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2527 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3401⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5115 u78 78) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z5742 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z7419,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3683⟩,⟨⟨(R Z1093 u93 93),Z5221,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2176,Z6795,Z2176,Z2176⟩,⟨(R u104 Z2878 104),Z7658,(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5261 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u43 Z2225 43),(R Z6885 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2975,(R (R Z7781 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z261,Z4700,Z261,Z261⟩,⟨(R (R Z1305 u90 90) u93 93),Z5451,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 Z2356 109),Z7032,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4881 u72 72),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5641 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7307 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5141 u29 29) u78 78) u93 93),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1979,Z5872,Z1979,Z1979⟩,⟨Z2775,Z7465,Z2775,Z2775⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4325 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,Z5302,Z1142,Z1142⟩,⟨(R u43 Z2245 43),(R Z6920 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u23 Z303 23),(R (R Z4766 u72 72) u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1384 u28 28),Z5484,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7174 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z627 45),(R Z5066 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1807,(R (R Z5662 u29 29) u93 93),Z1807,Z1807⟩,⟨Z2651,(R Z7338 u16 16),Z2651,Z2651⟩,Z3570⟩,⟨⟨Z1002,(R Z5171 u78 78),Z1002,Z1002⟩,⟨(R u104 Z2025 104),Z6586,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u23 Z2797 23),Z7570,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4448 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1160 23),(R (R Z5364 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u45 Z2300 45),Z6944,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z365,(R Z4805 u72 72),Z365,Z365⟩,⟨Z1519,(R Z5591 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2513 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R Z5087 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u104 Z1869 104),(R (R Z5730 u29 29) u93 93),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2680,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3652⟩,⟨⟨(R u92 Z1029 92),Z5204,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u104 (R Z2099 u72 72) 104),(R Z6764 u16 16),(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,⟨Z2841,Z7614,Z2841,Z2841⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4540 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,Z5415,Z1213,Z1213⟩,⟨(R u109 Z2322 109),Z6980,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u12 Z463 12),(R (R (R Z4838 u29 29) u72 72) u93 93),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1617,(R Z5617 u90 90),Z1617,Z1617⟩,⟨(R u49 Z2531 49),Z7263,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5120 u78 78) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z5746 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2743,Z7426,Z2743,Z2743⟩,Z3707⟩,⟨⟨Z1097,(R Z5239 u90 90),Z1097,Z1097⟩,⟨Z2201,Z6810,Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,(R Z5245 u90 90),Z1102,Z1102⟩,⟨Z2206,Z6825,Z2206,Z2206⟩,⟨(R u113 Z2937 113),Z7683,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4550 u29 29) u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1238 96),(R Z5436 u90 90),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2329,Z7001,Z2329,Z2329⟩,Z3176⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4853 u29 29) u72 72) u93 93),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R Z5623 u90 90),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u113 Z2552 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3447⟩,⟨⟨Z894,(R (R Z5125 u78 78) u90 90),Z894,Z894⟩,⟨Z1943,(R (R Z5751 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2755,Z7435,Z2755,Z2755⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R (R Z5266 u29 29) u93 93),Z1125,Z1125⟩,⟨(R u107 Z2232 107),(R Z6901 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2989,(R (R Z7795 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z269,(R (R Z4751 u72 72) u78 78),Z269,Z269⟩,⟨Z1315,(R (R Z5458 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u109 Z2363 109),(R Z7055 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u107 Z556 107),(R Z4896 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1756,(R Z5650 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7321 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5146 u29 29) u78 78) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1987,(R Z6236 u16 16),Z1987,Z1987⟩,⟨Z2780,(R (R Z7488 u64 64) u128 128),Z2780,Z2780⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1149 23),Z5312,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2250 43),(R Z6928 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4773 u29 29) u72 72) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u92 Z1391 92),Z5492,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2484 u128 128),(R Z7183 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3323⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5072 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1837,Z5697,Z1837,Z1837⟩,⟨Z2663,(R Z7351 u16 16),Z2663,Z2663⟩,Z3602⟩,⟨⟨(R u92 Z1017 92),(R Z5181 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u104 Z2078 104),(R (R Z6697 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2819,Z7579,Z2819,Z2819⟩,Z3826⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4472 u29 29) u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1165 23),(R (R Z5369 u29 29) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 Z2308 45),Z6963,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u92 Z3098 92)⟩,⟨⟨Z406,(R (R Z4826 u72 72) u90 90),Z406,Z406⟩,⟨(R (R Z1541 u29 29) u32 32),(R Z5596 u90 90),(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u113 Z2518 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3378⟩,⟨⟨Z764,(R Z5094 u78 78),Z764,Z764⟩,⟨Z1877,(R (R Z5735 u29 29) u93 93),Z1877,Z1877⟩,⟨(R u113 Z2712 113),Z7403,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3671⟩,⟨⟨Z1034,(R (R Z5211 u29 29) u93 93),Z1034,Z1034⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6779,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7634,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4132 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,Z5250,Z1106,Z1106⟩,⟨(R u43 Z2214 43),Z6852,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,(R (R Z7704 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z226 65),Z4628,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5440 u90 90),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u45 Z2333 45),Z7007,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4857 u29 29) u72 72) u93 93),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 Z1665 96),(R Z5630 u90 90),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2556 113),(R Z7295 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3455⟩,⟨⟨Z907,(R Z5130 u78 78),Z907,Z907⟩,⟨(R Z1964 u40 40),Z5814,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2762,(R (R Z7443 u64 64) u128 128),Z2762,Z2762⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,Z5283,Z1130,Z1130⟩,⟨(R u107 Z2238 107),Z6908,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2996 u90 90),(R (R Z7831 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R (R Z4757 u29 29) u72 72) u78 78) u93 93),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1325,(R (R Z5462 u29 29) u93 93),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7074,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5057 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1774,(R (R Z5655 u29 29) u93 93),Z1774,Z1774⟩,⟨Z2639,(R Z7328 u16 16),Z2639,Z2639⟩,Z3510⟩,⟨⟨Z990,(R Z5161 u78 78),Z990,Z990⟩,⟨Z1996,Z6302,Z1996,Z1996⟩,⟨Z2784,(R (R Z7511 u64 64) u128 128),Z2784,Z2784⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4424 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1153 23),(R Z5344 u90 90),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2270 107),Z6933,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z348 u72 72),(R Z4793 u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1403,Z5502,Z1403,Z1403⟩,⟨(R u113 Z2506 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨(R Z693 u16 16),(R Z5080 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1853,(R (R Z5721 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2671,(R Z7367 u16 16),Z2671,Z2671⟩,Z3633⟩,⟨⟨Z1021,(R Z5189 u78 78),Z1021,Z1021⟩,⟨(R u104 Z2086 104),(R Z6732 u16 16),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2834,Z7598,Z2834,Z2834⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4524 u29 29) u93 93),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1201,Z5384,Z1201,Z1201⟩,⟨(R u45 Z2312 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z429,(R (R Z4831 u72 72) u90 90),Z429,Z429⟩,⟨(R u23 Z1589 23),(R (R (R Z5601 u29 29) u90 90) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2523 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3394⟩,⟨⟨Z776,(R Z5099 u78 78),Z776,Z776⟩,⟨(R u104 Z1882 104),(R (R Z5739 u29 29) u93 93),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2719 113),Z7412,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3677⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5218,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6789,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u104 Z2872 104),Z7653,(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,Z5257,Z1110,Z1110⟩,⟨(R u43 Z2222 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2962,Z7773,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z239 65),Z4676,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5445,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u45 Z2337 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3193⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4874 u72 72),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5638 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7303 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩,⟨⟨(R Z931 u90 90),(R Z5137 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u104 Z1970 104),Z5867,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2771,Z7459,Z2771,Z2771⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4270 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z5296,Z1137,Z1137⟩,⟨Z2242,(R Z6917 u16 16),Z2242,Z2242⟩,⟨(R u43 Z3002 43),(R (R Z7851 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4763 u72 72) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7141,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z5062 u29 29) u78 78) u93 93),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1781,(R (R Z5659 u29 29) u93 93),Z1781,Z1781⟩,⟨Z2648,(R Z7334 u16 16),Z2648,Z2648⟩,Z3551⟩,⟨⟨Z996,(R Z5168 u78 78),Z996,Z996⟩,⟨(R Z2020 u40 40),(R (R Z6348 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2789,(R (R Z7563 u64 64) u128 128),Z2789,Z2789⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4428 u29 29) u90 90) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1157 23),(R Z5351 u90 90),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2276 107),Z6938,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z354,(R (R Z4800 u72 72) u90 90),Z354,Z354⟩,⟨(R u92 Z1448 92),(R (R (R Z5587 u29 29) u90 90) u93 93),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u113 Z2510 113),Z7193,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3351⟩,⟨⟨(R Z697 u16 16),(R Z5084 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1862 u40 40),(R (R Z5726 u29 29) u93 93),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2677,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2677,Z2677⟩,Z3641⟩,⟨⟨(R u92 Z1026 92),(R (R Z5197 u29 29) u93 93),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u104 Z2096 104),Z6752,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R Z2838 u87 87),(R (R Z7604 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4534 u29 29) u93 93),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 Z1207 23),Z5409,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 Z2317 109),Z6975,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z446 65),(R (R Z4835 u72 72) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1604 96),(R (R (R Z5605 u29 29) u90 90) u93 93),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2528 49),Z7257,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),(R (R Z5743 u29 29) u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2734,(R (R Z7422 u64 64) u128 128),Z2734,Z2734⟩,Z3684⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5235 u90 90),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨Z2879,(R (R Z7659 u64 64) u128 128),Z2879,Z2879⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4168 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5262 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u107 Z2226 107),Z6886,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2978,Z7787,Z2978,Z2978⟩⟩,⟨⟨Z262,Z4704,Z262,Z262⟩,⟨(R Z1306 u93 93),Z5452,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2357 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4887 u72 72),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1731,(R Z5644 u90 90),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z7308 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3467⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u104 Z1980 104),(R Z6038 u16 16),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2776,(R (R Z7467 u64 64) u128 128),Z2776,Z2776⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4326 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1143,Z5307,Z1143,Z1143⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6923 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u43 Z3015 43)⟩,⟨⟨Z304,(R (R Z4767 u72 72) u78 78),Z304,Z304⟩,⟨(R Z1385 u28 28),Z5485,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7175 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨(R u45 Z631 45),(R Z5067 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1815 107),Z5693,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z7339 u16 16),Z2652,Z2652⟩,Z3572⟩,⟨⟨Z1005,(R Z5174 u78 78),Z1005,Z1005⟩,⟨(R u104 Z2032 104),(R (R Z6597 u64 64) u128 128),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u23 Z2807 23),Z7571,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R Z4452 u90 90),Z141,Z141⟩,⟨(R u23 Z1161 23),(R (R Z5365 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 Z2301 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u92 Z3082 92)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4809 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1536,(R Z5592 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2514 113),Z7206,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩,⟨⟨(R Z748 u16 16),(R (R Z5089 u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u104 Z1870 104),(R (R Z5731 u29 29) u93 93),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3653⟩,⟨⟨(R u92 Z1030 92),Z5205,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u104 (R Z2100 u72 72) 104),(R Z6765 u16 16),(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,⟨Z2844,(R (R Z7617 u64 64) u128 128),Z2844,Z2844⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4542 u29 29) u93 93),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1214,(R Z5431 u90 90),Z1214,Z1214⟩,⟨(R u109 Z2323 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨Z469,(R Z4843 u72 72),Z469,Z469⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5619 u90 90),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5121 u78 78) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z5747 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,Z7429,Z2748,Z2748⟩,Z3708⟩,⟨⟨Z1098,(R Z5240 u90 90),Z1098,Z1098⟩,⟨Z2202,Z6813,Z2202,Z2202⟩,⟨(R u49 Z2902 49),Z7669,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z3988 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25836 ok25836)
