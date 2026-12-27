import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s26624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 918828887084204060) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 882793497290637324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841)) (node (node (lf 79791760605869320014209030) (lf 116561319460892) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 774711498777133096) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629957) (lf 855774099891798052) (lf 130306960629957) (lf 130306960629957)) (lf 16846332147)) (node (node (lf 87420906365067) (lf 684626312090026000) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635782286) (lf 113258154016826) (lf 130854635782286) (lf 130854635782286)) (node (lf 9003002018649834406036) (lf 107763280150566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303)) (node (node (lf 117108257235077) (lf 918817891967795224) (lf 117108257235077) (lf 117108257235077)) (node (lf 532537) (lf 13959323728) (lf 532537) (lf 532537)) (node (lf 778271) (lf 134154378182736) (lf 778271) (lf 778271)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 10805780625) (lf 116553870163996) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874249) (lf 1062926485121531916) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235)) (node (node (lf 6198790635083801870468) (lf 92367298781224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 92367433465896) (lf 128104447385737) (lf 128104447385737)) (node (lf 936862535504150670) (lf 12349341752) (lf 936862535504150670) (lf 936862535504150670)) (lf 134705544077493)) (node (node (lf 26939175854093) (lf 6346391609265000529936) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602810945683) (lf 116556688949312) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023623) (lf 11945787440) (lf 2023623) (lf 2023623)) (lf 3375389)) (node (node (lf 10268893319) (lf 7822194189957278826520) (lf 10268893319) (lf 10268893319)) (node (lf 12416516248) (lf 738678308946083848) (lf 12416516248) (lf 12416516248)) (lf 1990885) (lf 3375437))) (node (node (node (lf 13221568645) (lf 79168729800720) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 954876376337989660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906121) (lf 91268994875406) (lf 128107668906121) (lf 128107668906121)) (lf 130307900154029)) (node (node (lf 13624500363) (lf 13087260730) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 918828890305691692) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448521) (lf 747687701318516772) (lf 14027448521) (lf 14027448521)) (lf 8523833451)) (node (node (lf 88520417976457) (lf 7379508356586416799760) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987297813) (lf 950360685840629772) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564270233) (lf 9002839868166017318962) (lf 14564270233) (lf 14564270233)) (lf 3309861)) (node (node (lf 101715631349909) (lf 83571339952152) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705567) (lf 8560036922513145774088) (lf 69823216705567) (lf 69823216705567)) (lf 7047258181) (lf 3539285))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 15503532199) (lf 810734802801426462) (lf 15503532199) (lf 15503532199)) (node (lf 59928551710789) (lf 90169885884436) (lf 59928551710789) (lf 59928551710789)) (lf 1958095)) (node (node (lf 95117487743109) (lf 109964250021960) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 918833288486420532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 8560118002699601379364) (lf 1745107) (lf 1745107)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 7527172381168909221904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1044951123033391140) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 9002893914660080746552) (lf 1728667) (lf 1728667)) (lf 3309873)) (node (node (lf 2080595979) (lf 900806791724777500) (lf 2080595979) (lf 2080595979)) (node (lf 46734412161093) (lf 130851011411976) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 105014166282395) (lf 98959939239964) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 1098966279404814348) (lf 15503794375) (lf 15503794375)) (lf 15638257865)) (node (node (lf 110510650499207) (lf 13087260700) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061833) (lf 92363272175656) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132676) (lf 855775199403425830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846315699)) (node (node (lf 10671497359) (lf 684626316519211024) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605713) (lf 918844280247222336) (lf 35737416605713) (lf 35737416605713)) (node (lf 729111) (lf 130853024677926) (lf 729111) (lf 729111)) (lf 3408145)) (node (node (lf 954846693886673028) (lf 83571339657240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542169) (lf 15973638254) (lf 35737953542169) (lf 35737953542169)) (node (lf 120960776274080) (lf 134156257230956) (lf 120960776274080) (lf 120960776274080)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 112155286831132) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 107761535320076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846282987)) (node (node (lf 7379454317793767399558) (lf 918841537910636588) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 900814488306401324) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 12751994942) (lf 1712209) (lf 1712209)) (lf 1103514964915290292)) (node (node (lf 44533509398543) (lf 711647914283483152) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 109959619510344) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 1044936275599491120) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 31337759301653) (lf 810731504132325400) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751532957909018) (lf 936836692550746120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990887) (lf 3359055))) (node (node (node (lf 11074183301) (lf 900827137522073616) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 116556688949276) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262138234951729288) (lf 936826793187737614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1067481769849749676)) (node (node (lf 24740957921293) (lf 113262784528448) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 94566456721452) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448465) (lf 765702099828031524) (lf 14027448465) (lf 14027448465)) (lf 1711436586065756268)) (node (node (lf 720655664502898824) (lf 810727106220032016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 950349690858405902) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007699) (lf 134152364916786) (lf 1007699) (lf 1007699)) (lf 3227943)) (node (node (lf 119309428072601) (lf 918817895189413912) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047669808) (lf 855758700152225800) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693605) (lf 3473751))) (node (node (node (lf 11208417415) (lf 92369915805724) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 86869874786334) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 97866467393556) (lf 59928820162573) (lf 59928820162573)) (lf 1958121)) (node (node (lf 774698310208405636) (lf 112163273277516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11476983951) (lf 98964503232564) (lf 11476983951) (lf 11476983951)) (node (lf 1744981) (lf 114360215797796) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 29139004497941) (lf 918813497277120528) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325415) (lf 14161362986) (lf 4228325415) (lf 4228325415)) (node (lf 1810525) (lf 114361960628286) (lf 1810525) (lf 1810525)) (lf 3227955)) (node (node (lf 86871821664394) (lf 86869874556956) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943859833552900) (lf 9002866866674037407752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274535) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 720663361889681550) (lf 927840484519739420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 8707601870102859120652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241449)) (node (node (lf 84122371432581) (lf 107212987432990) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335525) (lf 954855485616947240) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854107422429315212) (lf 101165807632432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679253)) (node (node (lf 113810124955787) (lf 810727101253779472) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369121227708629008) (lf 927853678659469376) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12617996333166321254422) (lf 101166478721066) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3277077)) (node (node (lf 1237015) (lf 711652312329994264) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 630578717843881992) (lf 3825639449) (lf 3825639449)) (lf 827459) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 8456241180) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 130851279847436) (lf 128106595147913) (lf 128106595147913)) (lf 9224444023324234301610)) (node (node (lf 2885804043) (lf 98966985769012) (lf 2885804043) (lf 2885804043)) (node (lf 10994520700901422022666) (lf 927836086473326636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388905489) (lf 15839002732) (lf 44535388905489) (lf 44535388905489)) (lf 206715971502168)) (node (node (lf 44533509398537) (lf 7527028265980833103888) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579221) (lf 954875279644983372) (lf 31339638579221) (lf 31339638579221)) (node (lf 729161) (lf 15570108464) (lf 729161) (lf 729161)) (lf 3440927)) (node (node (lf 10330573028832560988180) (lf 954846689523875864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592315) (lf 6789140484234552836104) (lf 4362592315) (lf 4362592315)) (lf 1925315) (lf 3211601))) (node (node (node (lf 1105927) (lf 107212584484888) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 7527046288075924013086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 107761669537806) (lf 5302231115) (lf 5302231115)) (lf 1648386740300103782)) (node (node (lf 80999653353768227677749252) (lf 116561319460928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 98964368474164) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432081) (lf 11006246948) (lf 14027432081) (lf 14027432081)) (lf 69827243663423)) (node (node (lf 936836693155217544) (lf 79173159174160) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702322573461) (lf 950350790772703252) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007643) (lf 127555697705016) (lf 1007643) (lf 1007643)) (lf 3195179)) (node (node (lf 7969822190145161576596) (lf 954846692208443416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926222979120) (lf 7010591485112017682440) (lf 175926222979120) (lf 175926222979120)) (lf 15906709733) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 10939269148) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 954849988058808350) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939107644646129676) (lf 104463537258516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906709713)) (node (node (lf 918828891447050372) (lf 113262784921678) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419471) (lf 116553870213178) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 134151425392676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227913)) (node (node (lf 46732801187861) (lf 79173293932560) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396149973103820822) (lf 778288) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 8389369933) (lf 134153170223166) (lf 8389369933) (lf 8389369933)) (lf 3359031)) (node (node (lf 1279072873654468620) (lf 900812289282998300) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377215173) (lf 78074720927756) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 4295442460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874309) (lf 8707628891700623392780) (lf 57729796874309) (lf 57729796874309)) (lf 1925227)) (node (node (lf 92919001391241) (lf 92369916002344) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 900812292907139112) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465414) (lf 127554087092272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852564565)) (node (node (lf 13892837519) (lf 918813493921284112) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 954876376337989696) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 127554758180906) (lf 1777815) (lf 1777815)) (lf 3424537)) (node (node (lf 2080563207) (lf 7527028270378879615000) (lf 2080563207) (lf 2080563207)) (node (lf 3825541145) (lf 639585917098639368) (lf 3825541145) (lf 3825541145)) (lf 942147) (lf 3375433))) (node (node (node (lf 4630814725) (lf 711647910458277904) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 109959619084316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502109321) (lf 87970460073998) (lf 119310502109321) (lf 119310502109321)) (lf 13429720636300764741676)) (node (node (lf 13624254603) (lf 113262784528442) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 7527172396562072010796) (lf 15772000427) (lf 15772000427)) (node (lf 114912858317001) (lf 936853186835775550) (lf 114912858317001) (lf 114912858317001)) (lf 2056315)) (node (node (lf 114908697059469) (lf 774698309066784784) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 14161084424) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 1098982770468175920) (lf 14564368585) (lf 14564368585)) (lf 3178789)) (node (node (lf 88520954929289) (lf 918817891968090136) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523358271) (lf 747672308155727880) (lf 8523358271) (lf 8523358271)) (lf 8929278100447367282850) (lf 3391829))) (node (node (node (lf 4764852231) (lf 900827138058944536) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 810734798238023710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772278987) (lf 10738630676) (lf 15772278987) (lf 15772278987)) (lf 16040943823)) (node (node (lf 81000834017453136398098436) (lf 10939777088) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 98964368523316) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399313) (lf 97867541135396) (lf 14027399313) (lf 14027399313)) (lf 14093884496544365527102)) (node (node (lf 10403094675) (lf 927820693310537744) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 1728672) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 7231979461982978293816) (lf 2056413) (lf 2056413)) (lf 3326251)) (node (node (lf 1269787) (lf 774706000279355420) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 107761266884616) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3195235))) (node (node (node (lf 79790579942186610048679940) (lf 112163272884252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 918821193858514974) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323589) (lf 134150351650836) (lf 130306155323589) (lf 130306155323589)) (lf 1990771)) (node (node (lf 9961376916589078724614) (lf 116561319805012) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 109959619084346) (lf 16040583311) (lf 16040583311)) (node (lf 121510330671253) (lf 101166210285606) (lf 121510330671253) (lf 121510330671253)) (lf 3244301)) (node (node (lf 99516071190675) (lf 810731499300290584) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 1044951124375568440) (lf 4362543157) (lf 4362543157)) (node (lf 1810637) (lf 130855037943876) (lf 1810637) (lf 1810637)) (lf 3522871)) (node (node (lf 34636696870935) (lf 92367432777756) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412670172896167502018) (lf 738678309214519308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015) (lf 3211631))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 86441664369572064459407374) (lf 954857684640038940) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 936836692819181580) (lf 1630279) (lf 1630279)) (lf 7047274569)) (node (node (lf 79791760605869320014209028) (lf 10939760668) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 774711499179786280) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 1044925284241702948) (lf 121509793800333) (lf 121509793800333)) (lf 16443662515)) (node (node (lf 9731956875) (lf 684626312492679184) (lf 9731956875) (lf 9731956875)) (node (lf 130854635749518) (lf 116556554731578) (lf 130854635749518) (lf 130854635749518)) (node (lf 9002984002601856041108) (lf 114360350015526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 117110136316053) (lf 927825091356753944) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 14161674320) (lf 3825541145) (lf 3825541145)) (node (lf 1810593) (lf 129757942218856) (lf 1810593) (lf 1810593)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521290481808) (lf 8321974300) (lf 88521290481808) (lf 88521290481808)) (node (lf 99135754527527676485877828) (lf 101164465455116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846266603)) (node (node (lf 7379382255801213173892) (lf 94568939257900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 810742495222071340) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074416656526) (lf 855785095008075832) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 134706416615636)) (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 44531361898509) (lf 44531361898509)) (node (lf 98968060313746) (lf 8456732736) (lf 98968060313746) (lf 98968060313746)) (node (lf 1630359) (lf 12348489776) (lf 1630359) (lf 1630359)) (lf 3391773)) (node (node (lf 10671546515) (lf 774702707113295896) (lf 10671546515) (lf 10671546515)) (node (lf 101716906541208) (lf 87970057420808) (lf 101716906541208) (lf 101716906541208)) (lf 1876163) (lf 3391821))) (node (node (node (lf 10000375941) (lf 89619861864464) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 113258019799068) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 93468018163726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676941)) (node (node (lf 7453250302387237781643) (lf 109964249595968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 918828890439909420) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858284177) (lf 6789149506826970382372) (lf 114912858284177) (lf 114912858284177)) (lf 8523833403)) (node (node (lf 114908697043081) (lf 7527082309176361648144) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363716797751741530132) (lf 9395920908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1007709) (lf 104465550524466) (lf 1007709) (lf 1007709)) (lf 3326245)) (node (node (lf 101715094446217) (lf 7822320290746845429784) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 93467615510536) (lf 8523341855) (lf 8523341855)) (lf 7047258149) (lf 3359063))) (node (node (node (lf 10134610055) (lf 107212585271320) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 86865714036766) (lf 15503515783) (lf 15503515783)) (node (lf 59928551710733) (lf 9002749779680795328532) (lf 59928551710733) (lf 59928551710733)) (lf 16040960233)) (node (node (lf 112709673787525) (lf 109964250038344) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983303820) (lf 927840487741177908) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728707) (lf 9002839860469435924516) (lf 1728707) (lf 1728707)) (lf 3260675)) (node (node (lf 1220629) (lf 7822320286348798918672) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 950360687585460262) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2056395) (lf 8560226100085774745656) (lf 2056395) (lf 2056395)) (lf 3326257)) (node (node (lf 3959676955) (lf 918821190502694940) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943860034904130) (lf 134149546344456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15369543845) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 88521357582479) (lf 98960341893148) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (lf 15638257833)) (node (node (lf 92919001325703) (lf 107212987383838) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728186064937) (lf 900812289283194920) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117504253868195217548) (lf 828755800662409258) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224480056519836713138)) (node (node (lf 113810124972175) (lf 684626316653428752) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 954873077803057216) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 9002866883166711824422) (lf 680007) (lf 680007)) (lf 3440913)) (node (node (lf 954862087250813074) (lf 6641539518842936737816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543157) (lf 16376291444) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 9003083069142965534782) (lf 843877) (lf 843877)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 113254932676636) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 114358605185036) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 7379454317793767399556) (lf 94566321848355) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962468488) (lf 94566321963052) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523156041) (lf 13154648132) (lf 44535523156041) (lf 44535523156041)) (lf 134705476960436)) (node (node (lf 26939175837705) (lf 711647914417700880) (lf 26939175837705) (lf 26939175837705)) (node (lf 133052920774802) (lf 927853681746493516) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385289) (lf 12751192112) (lf 5973385289) (lf 5973385289)) (lf 3522845)) (node (node (lf 31337759285257) (lf 810731504266543128) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 1044923083607834632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1892547) (lf 3408207))) (node (node (node (lf 13221666949) (lf 918841536031588368) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 8456732700) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769480) (lf 97866064740366) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999)) (node (node (lf 42333143965709) (lf 116553870213155) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 98960341942324) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432137) (lf 93469494558756) (lf 14027432137) (lf 14027432137)) (lf 1711436586065756252)) (node (node (lf 936828446616682632) (lf 79169132642320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 950360685974847502) (lf 134702591025331) (lf 134702591025331)) (node (lf 679963) (lf 104465953177656) (lf 679963) (lf 679963)) (lf 3309863)) (node (node (lf 119309428007049) (lf 918817895323631640) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028280) (lf 1044909887320358920) (lf 175926223028280) (lf 175926223028280)) (lf 7852564549) (lf 3490135))) (node (node (node (lf 13356032135) (lf 98966985670684) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 900806791725056030) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 9002812830075578630164) (lf 59928551661581) (lf 59928551661581)) (lf 16040927441)) (node (node (lf 918813498284261508) (lf 112163273293900) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419495) (lf 109955995140154) (lf 16040419495) (lf 16040419495)) (node (lf 64327135043605) (lf 127554355527716) (lf 64327135043605) (lf 64327135043605)) (lf 3547567)) (node (node (lf 46731190542357) (lf 927820696397660176) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228325399) (lf 116010825220144) (lf 4228325399) (lf 4228325399)) (node (lf 6241820749) (lf 127556100358206) (lf 6241820749) (lf 6241820749)) (lf 3277107)) (node (node (lf 1279038238836817932) (lf 810740295393411100) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 9002947931467330224136) (lf 117111747322053) (lf 117111747322053)) (lf 7449927751) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 855771900802187414) (lf 954862082686615580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1646665) (lf 91268860657676) (lf 1646665) (lf 1646665)) (lf 128108474212521)) (node (node (lf 92918464454789) (lf 927848736225869854) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 92367298756648) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 1310768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566565)) (node (node (lf 13892706443) (lf 79168729743376) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381414416) (lf 954875276826345536) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1777875) (lf 104465013653546) (lf 1777875) (lf 1777875)) (lf 3326229)) (node (node (lf 2080579607) (lf 711652312464211992) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 76974940848136) (lf 35737953443865) (lf 35737953443865)) (lf 876647) (lf 3227973))) (node (node (node (lf 4630618117) (lf 79169333723152) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 918844280247222300) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 134149814779916) (lf 128107132035269) (lf 128107132035269)) (lf 1941613)) (node (node (lf 9597722763) (lf 918841538447507508) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 954857684640202796) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12396576851988690042896) (lf 15973220462) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 206715971502136)) (node (node (lf 10035389073414974177288) (lf 7600815242275805528080) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864371) (lf 112158642765900) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973286937) (lf 15838576688) (lf 5973286937) (lf 5973286937)) (lf 3473695)) (node (node (lf 84628054252196339615170568) (lf 83571205685272) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244511) (lf 90169080578056) (lf 35738356244511) (lf 35738356244511)) (lf 1925283) (lf 3244369))) (node (node (node (lf 1006706695) (lf 107212584730648) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 7600833264370896437278) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893214411) (lf 114358739402766) (lf 13893214411) (lf 13893214411)) (lf 1648378493627318350)) (node (node (lf 81000833945388945089052676) (lf 8322023459) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 98964502691892) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432081) (lf 1044925280483147812) (lf 14027432081) (lf 14027432081)) (lf 1720444884832075870)) (node (node (lf 1204243) (lf 79173293391888) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 14161182740) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 129754720993336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244331)) (node (node (lf 7969822186296669536392) (lf 954846692342661144) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 8560117987306438590472) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 13086752796) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 86869740617758) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871749) (lf 107762072190996) (lf 130305886871749) (lf 130305886871749)) (lf 1941713)) (node (node (lf 918828891648401540) (lf 116556688949283) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819161231) (lf 8322023482) (lf 12819161231) (lf 12819161231)) (node (lf 134704738771141) (lf 828753594659766310) (lf 134704738771141) (lf 134704738771141)) (lf 3293449)) (node (node (lf 83417800140907063963435012) (lf 711652306021744664) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1396146674166186006) (lf 14161428530) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 6241755165) (lf 114362363281476) (lf 6241755165) (lf 6241755165)) (lf 3408183)) (node (node (lf 10478164980977407000588) (lf 918826688060915740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 7010402336126691033100) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 88521357598865) (lf 109955995090972) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535120437257) (lf 9395634188) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939)) (node (node (lf 110511187435657) (lf 107213658521640) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 7822338313941447966760) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 129753110380592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852433461)) (node (node (lf 7600770206283894702214) (lf 927820693310242832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 113258019799104) (lf 3959857203) (lf 3959857203)) (node (lf 1728711) (lf 129753781469226) (lf 1728711) (lf 1728711)) (lf 3473689)) (node (node (lf 253975) (lf 7822176175558769311768) (lf 253975) (lf 253975)) (node (lf 101716973658265) (lf 78074452492296) (lf 101716973658265) (lf 101716973658265)) (lf 106994141370981130044981282) (lf 3408201))) (node (node (node (lf 9463472261) (lf 878294295977984016) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 927853678659469340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595131529) (lf 10738581518) (lf 128106595131529) (lf 128106595131529)) (lf 13429788191944442740780)) (node (node (lf 10403045515) (lf 116553870164003) (lf 10403045515) (lf 10403045515)) (node (lf 15771984011) (lf 7822320301741961707564) (lf 15771984011) (lf 15771984011)) (node (lf 14027448525) (lf 1044939577892864062) (lf 14027448525) (lf 14027448525)) (lf 8523849851)) (node (node (lf 88520417992841) (lf 774698309201002512) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638464533) (lf 116009215295500) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368537) (lf 936856480001851440) (lf 14564368537) (lf 14564368537)) (lf 3195173)) (node (node (lf 101715631349911) (lf 927825091357048856) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956063) (lf 6789149491433807593480) (lf 69823350956063) (lf 69823350956063)) (lf 1876069) (lf 3424597))) (node (node (node (lf 9597689991) (lf 918817891967852568) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 810734798640676894) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 936836693356052500) (lf 13893197963) (lf 13893197963)) (lf 1958123)) (node (node (lf 95117487743115) (lf 13087260736) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 98964502741044) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712273) (lf 9002812838871671652388) (lf 1712273) (lf 1712273)) (lf 3162371)) (node (node (lf 12013707411) (lf 954842291477413904) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 950350791846445092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810587) (lf 7674701319752812838968) (lf 1810587) (lf 1810587)) (lf 3178801)) (node (node (lf 2080612379) (lf 810734797835190300) (lf 2080612379) (lf 2080612379)) (node (lf 1630403) (lf 114358336749576) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3228003))) (node (node (node (lf 79791760533807327459983364) (lf 113254932439068) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 954849990743326750) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 765702107344224292) (lf 114912724033677) (lf 114912724033677)) (lf 7852679219)) (node (node (lf 9961593089371192508422) (lf 13087260796) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 104465014505614) (lf 112158508154938) (lf 104465014505614) (lf 104465014505614)) (node (lf 134704470204565) (lf 7010591501604692099110) (lf 134704470204565) (lf 134704470204565)) (lf 3293453)) (node (node (lf 117108257235091) (lf 83566776254488) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 1071972722139840568) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 127557308317776) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 10551960965571011592206) (lf 810742494416699420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 87970325856268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781927) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 88521357615255) (lf 94566321848348) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302198343) (lf 1044923083876270092) (lf 5302198343) (lf 5302198343)) (lf 7047028777)) (node (node (lf 84122371432583) (lf 13087244316) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 774711503340535848) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 1062939682751217700) (lf 130305886822541) (lf 130305886822541)) (lf 16846348531)) (node (node (lf 87420906365063) (lf 7526956208386795044880) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 116556688949306) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 127554489745446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 117110136283269) (lf 954846689523630104) (lf 117110136283269) (lf 117110136283269)) (node (lf 466985) (lf 15570985064) (lf 466985) (lf 466985)) (node (lf 1777825) (lf 130857453863016) (lf 1777825) (lf 1777825)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 8456192028) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 7010591487311040937996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726091)) (node (node (lf 7379454313395251101828) (lf 107213926957100) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 7379508371979579588652) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1071971074416623758) (lf 936849888300892216) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 134706416615604)) (node (node (lf 26939175854089) (lf 711647909854298128) (lf 26939175854089) (lf 26939175854089)) (node (lf 133052988022946) (lf 918844283468480584) (lf 133052988022946) (lf 133052988022946)) (node (lf 2023575) (lf 855785088431358000) (lf 2023575) (lf 2023575)) (lf 3440925)) (node (node (lf 10671546503) (lf 774702707247513624) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 10738532360) (lf 34638576115755) (lf 34638576115755)) (lf 1876131) (lf 3440973))) (node (node (node (lf 11074117765) (lf 79169334018064) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 113258154016796) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 9529851918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676909)) (node (node (lf 1155085) (lf 112163272884288) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 954857687324721196) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712335) (lf 91270471270436) (lf 1712335) (lf 1712335)) (lf 16846307562)) (node (node (lf 114909770817677) (lf 7600869285471334072336) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716797751741415444) (lf 14161117196) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 761883) (lf 114361155321906) (lf 761883) (lf 761883)) (lf 3162407)) (node (node (lf 101715631349897) (lf 900803496679899160) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564830) (lf 828737101985349640) (lf 1564830) (lf 1564830)) (lf 7852630117) (lf 3408215))) (node (node (node (lf 11208351879) (lf 107212585287704) (lf 11208351879) (lf 11208351879)) (node (lf 1035920284480454790) (lf 954849988058759198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 9932505108) (lf 59928820162629) (lf 59928820162629)) (lf 1958125)) (node (node (lf 112711552868493) (lf 954875282128011340) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983254668) (lf 954862085371232308) (lf 129753983254668) (lf 129753983254668)) (node (lf 1990867) (lf 104464611000356) (lf 1990867) (lf 1990867)) (lf 3285391)) (node (node (lf 15944596496403) (lf 900799098767605776) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228325427) (lf 14161330214) (lf 4228325427) (lf 4228325427)) (node (lf 1663131) (lf 9002947957855609290808) (lf 1663131) (lf 1663131)) (lf 3162419)) (node (node (lf 10671579283) (lf 954849988058529820) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 8707718961494147710984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 105014166282391) (lf 900818886352863260) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503843527) (lf 738667307924226060) (lf 15503843527) (lf 15503843527)) (lf 128108608430249)) (node (node (lf 110511187370119) (lf 86865713848350) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 918826688061112360) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 11409817642) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157)) (node (node (lf 13892722831) (lf 711647907975233552) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132547092496) (lf 109959484866624) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 11408900138) (lf 679959) (lf 679959)) (lf 3178773)) (node (node (lf 954862087049461892) (lf 711652307900809240) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638497305) (lf 5239505895649074839560) (lf 31339638497305) (lf 31339638497305)) (node (lf 876645) (lf 9002947964452679057476) (lf 876645) (lf 876645)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 116553870213148) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 127552744914956) (lf 110514274869385) (lf 110514274869385)) (lf 16846250155)) (node (node (lf 1006739467) (lf 94566322036780) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962452104) (lf 900814488306450476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523155985) (lf 13959954512) (lf 44535523155985) (lf 44535523155985)) (lf 16577872102)) (node (node (lf 44531361882121) (lf 6641584550441164013584) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 927853681880711244) (lf 1482805) (lf 1482805)) (node (lf 729173) (lf 13153894448) (lf 729173) (lf 729173)) (lf 3359007)) (node (node (lf 10330428896601853558792) (lf 83567179153432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104749883086422042) (lf 6125057697579801018376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1892515) (lf 3440975))) (node (node (node (lf 13221798021) (lf 107212048400400) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 756691603112132638) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443753096) (lf 101164599672846) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438324303)) (node (node (lf 42334217707533) (lf 116559171977280) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 918833285130829876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 8707628904894762926116) (lf 14027432137) (lf 14027432137)) (lf 1711436586065690716)) (node (node (lf 936836693155233932) (lf 918813493921529872) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 99517816152213) (lf 14161133582) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007691) (lf 107764488110136) (lf 1007691) (lf 1007691)) (lf 3326247)) (node (node (lf 6789122479188201341064) (lf 927825094444171288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223028272) (lf 97865662087176) (lf 175926223028272) (lf 175926223028272)) (lf 7852564517) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 10939219996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 918821190502973470) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 101165002326036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958097)) (node (node (lf 7527046280383705464964) (lf 954876383787122766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819193999) (lf 112155286831162) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632900) (lf 129753378816036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 46732801155093) (lf 927820696531877904) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228276263) (lf 679984) (lf 4228276263) (lf 4228276263)) (node (lf 8389369941) (lf 129755123646526) (lf 8389369941) (lf 8389369941)) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 92362869375004) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 720654015100207116) (lf 125907840344261) (lf 125907840344261)) (lf 7449927719) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 855771900802187406) (lf 98964368424988) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57729259987013) (lf 765688905688498188) (lf 57729259987013) (lf 57729259987013)) (lf 15638012073)) (node (node (lf 92919001325701) (lf 954870333990141982) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 92367432974376) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 104464342564912) (lf 1695823) (lf 1695823)) (lf 8389566549)) (node (node (lf 10671480967) (lf 79169132396560) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381381648) (lf 112158508154944) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777863) (lf 107763548586026) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 204823) (lf 6641584554839210524696) (lf 204823) (lf 204823)) (node (lf 4362543145) (lf 7010393326728413020168) (lf 4362543145) (lf 4362543145)) (lf 843843) (lf 3293509))) (node (node (node (lf 2483200005) (lf 107212047613968) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 954873077803057180) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 9002947933666353479692) (lf 114912455598217) (lf 114912455598217)) (lf 68726792233005)) (node (node (lf 10403029131) (lf 10939269178) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 94566322012204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513254010252492816) (lf 16375873652) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 206715971371064)) (node (node (lf 79724190736521) (lf 7822176171160722800656) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 113258154393678) (lf 29140480991253) (lf 29140480991253)) (node (lf 729113) (lf 15972810800) (lf 729113) (lf 729113)) (lf 3490079)) (node (node (lf 10330573028832560988168) (lf 83571339903000) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956091) (lf 7010501413119470108680) (lf 69823350956091) (lf 69823350956091)) (lf 1990851) (lf 3342673))) (node (node (node (lf 2617319431) (lf 89620398735384) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 7822194193255813709854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772262603) (lf 129751902421006) (lf 15772262603) (lf 15772262603)) (lf 1648386740300103758)) (node (node (lf 81000834017446539126980612) (lf 10939760704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 918833285130879028) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712329) (lf 1062939679261065252) (lf 1712329) (lf 1712329)) (lf 1720444884831944766)) (node (node (lf 3422724115) (lf 900799095143661584) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 950363984912433172) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 130854232637496) (lf 1810643) (lf 1810643)) (lf 3260715)) (node (node (lf 7969822190145161576584) (lf 83571340443672) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 581699) (lf 9002839845076273135624) (lf 581699) (lf 581699)) (lf 15638241477) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 109964249595932) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 86869874835486) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 114359142055956) (lf 112713566560397) (lf 112713566560397)) (lf 1908945)) (node (node (lf 1171471) (lf 116559172321364) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 8456241210) (lf 16040583335) (lf 16040583335)) (node (lf 119311307415701) (lf 11140464678) (lf 119311307415701) (lf 119311307415701)) (lf 3326217)) (node (node (lf 83418980840614172431630340) (lf 756688302966538264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1396149973103722518) (lf 14161477688) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8389369885) (lf 127556503011396) (lf 8389369885) (lf 8389369885)) (lf 3424567)) (node (node (lf 1279072873654419468) (lf 954855485616750620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377247941) (lf 7674485122781442850828) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863) (lf 3342701)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 10805829785) (lf 112155286781980) (lf 10805829785) (lf 10805829785)) (node (lf 48933166948361) (lf 855760899175481356) (lf 48933166948361) (lf 48933166948361)) (lf 7315742763)) (node (node (lf 110512261177481) (lf 918841537642201128) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 918826691416653864) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 134151156957232) (lf 113813078204559) (lf 113813078204559)) (lf 68727329169461)) (node (node (lf 1187857) (lf 79173158928400) (lf 1187857) (lf 1187857)) (node (lf 7718002739) (lf 113258154016832) (lf 7718002739) (lf 7718002739)) (node (lf 2023635) (lf 130853293113386) (lf 2023635) (lf 2023635)) (lf 3490073)) (node (node (lf 10268893331) (lf 774702703086764056) (lf 10268893331) (lf 10268893331)) (node (lf 12416614568) (lf 7010402333927667777544) (lf 12416614568) (lf 12416614568)) (lf 1892581) (lf 3424585))) (node (node (node (lf 10000343173) (lf 810727101253836816) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 112158508154908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013001) (lf 936836692953399310) (lf 119311039013001) (lf 119311039013001)) (lf 15906726093)) (node (node (lf 11476787339) (lf 116561319460922) (lf 11476787339) (lf 11476787339)) (node (lf 1053936882281627786) (lf 900814491796176940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448525) (lf 936856485370658884) (lf 14027448525) (lf 14027448525)) (lf 8389615675)) (node (node (lf 114908697059465) (lf 810727101656629264) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 950350790235832332) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777865) (lf 1098992666072973360) (lf 1777865) (lf 1777865)) (lf 3227941)) (node (node (lf 101715094462601) (lf 954846689523925016) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341791) (lf 91268592222216) (lf 4228341791) (lf 4228341791)) (lf 7315726437) (lf 3473749))) (node (node (node (lf 10134560903) (lf 918841536568459288) (lf 10134560903) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 7822230222052832739358) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 6567779561946705330196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911055)) (node (node (lf 112709673787531) (lf 918844288233209928) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119165653132) (lf 900818889976905780) (lf 95119165653132) (lf 95119165653132)) (node (lf 696403) (lf 101166076067876) (lf 696403) (lf 696403)) (lf 3195139)) (node (node (lf 12013723795) (lf 79173159223312) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 14161313828) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728715) (lf 8560145035292481929272) (lf 1728715) (lf 1728715)) (lf 3211569)) (node (node (lf 3959660571) (lf 86865311154204) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 127552476479496) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3260771))) (node (node (node (lf 79791760605864921497911300) (lf 113262784528412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 954849990877544478) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510062301325) (lf 90170691289124) (lf 121510062301325) (lf 121510062301325)) (lf 13651140117478999998514)) (node (node (lf 9961593097067841052682) (lf 684626310076760080) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130854635782310) (lf 112158642372666) (lf 130854635782310) (lf 130854635782310)) (node (lf 9003002018649834406084) (lf 7674674288259443916838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383)) (node (node (lf 117110136283283) (lf 83567178907672) (lf 117110136283283) (lf 117110136283283)) (node (lf 466997) (lf 14161526846) (lf 466997) (lf 466997)) (node (lf 778319) (lf 129756331606096) (lf 778319) (lf 778319)) (lf 3391803)) (node (node (lf 10551960982613777399830) (lf 94561892663324) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 10738565132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959) (lf 3342703))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 94566456066076) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 1062937482385784844) (lf 13893181639) (lf 13893181639)) (lf 13282128667113555558440)) (node (node (lf 92918464454791) (lf 10939777052) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 810740296198815784) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 11141382182) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 9731956871) (lf 7822104113566684741648) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 8456732730) (lf 26941055115281) (lf 26941055115281)) (node (lf 729171) (lf 129753513033766) (lf 729171) (lf 729171)) (lf 3375377)) (node (node (lf 810731505810817156) (lf 83571205439512) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466969) (lf 15839420524) (lf 466969) (lf 466969)) (node (lf 1712289) (lf 130857722298476) (lf 1712289) (lf 1712289)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 109955995140124) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 104463000387596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726059)) (node (node (lf 7379454317793297612932) (lf 900827139401121836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962468516) (lf 94562295431212) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071970524325265550) (lf 1098979474886524984) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 134706416484532)) (node (node (lf 44531361898505) (lf 711647910256951312) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089970077883973778) (lf 918844283602698312) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1108004269683425430) (lf 936849882931986480) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3473693)) (node (node (lf 1253401) (lf 810731500105793560) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 855771899257929736) (lf 67623924949035) (lf 67623924949035)) (lf 1925351) (lf 3457357))) (node (node (node (lf 13221601413) (lf 107212047908880) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 116556554731548) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 855761998687109134) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906480301)) (node (node (lf 15944059559941) (lf 113254932676643) (lf 15944059559941) (lf 15944059559941)) (node (lf 24741897609229) (lf 954857687458938924) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448465) (lf 8560036937906308562980) (lf 14027448465) (lf 14027448465)) (lf 14020088513050675347548)) (node (node (lf 114909770817673) (lf 810727106085814288) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973740197) (lf 936825693877698572) (lf 101716973740197) (lf 101716973740197)) (node (lf 680011) (lf 129754318340146) (lf 680011) (lf 680011)) (lf 3211559)) (node (node (lf 119307817394313) (lf 900803496814116888) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356228145) (lf 9127198728) (lf 35738356228145) (lf 35738356228145)) (lf 7315693637) (lf 3424599))) (node (node (node (lf 13355835527) (lf 107212987154460) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 86869740568606) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 6789203541226405904404) (lf 44535388872717) (lf 44535388872717)) (lf 16040960209)) (node (node (lf 112711552835717) (lf 954875284275494988) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819194023) (lf 954862085505450036) (lf 12819194023) (lf 12819194023)) (node (lf 1728659) (lf 107763145932836) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 15944596496389) (lf 918813497142902800) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825623079) (lf 1044951123167608870) (lf 3825623079) (lf 3825623079)) (node (lf 1126020867216195738) (lf 107764890763326) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3195187)) (node (node (lf 10671579275) (lf 86869740339228) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 8781505937789120135176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 105014166282383) (lf 918833285130780700) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 90169349013516) (lf 13893165191) (lf 13893165191)) (lf 15638241481)) (node (node (lf 110512261111943) (lf 89620801388574) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999369) (lf 927833887450071080) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 1044928582776586282) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566579)) (node (node (lf 10671480971) (lf 756683904920027152) (lf 10671480971) (lf 10671480971)) (node (lf 1369129474381414440) (lf 109959619084352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 581655) (lf 1062942977795948586) (lf 581655) (lf 581655)) (lf 3227925)) (node (node (lf 954862087250813060) (lf 711652308303462424) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639465) (lf 720652915320127496) (lf 3825639465) (lf 3825639465)) (lf 942181) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 8322023452) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 129751768203276) (lf 114912455614601) (lf 114912455614601)) (lf 15772246187)) (node (node (lf 2885787659) (lf 94566456254508) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 918828887084367916) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 15570567272) (lf 44535523123217) (lf 44535523123217)) (lf 7852597305)) (node (node (lf 44533509398541) (lf 756683906530738192) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579237) (lf 954875279510765644) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 13959299120) (lf 5973385241) (lf 5973385241)) (lf 3408159)) (node (node (lf 10330573011789929414664) (lf 918817891968040984) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 738665108900970504) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 107212048416784) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 774706001621647390) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7674674275065304383502) (lf 1663051) (lf 1663051)) (lf 69826438291535)) (node (node (lf 42334217805837) (lf 116553870237760) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 927840484519788596) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712333) (lf 828752495148138532) (lf 1712333) (lf 1712333)) (lf 1711436585663037532)) (node (node (lf 936836693155233928) (lf 954842291477364752) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702322573477) (lf 950349691261059092) (lf 134702322573477) (lf 134702322573477)) (node (lf 614427) (lf 114361557975096) (lf 614427) (lf 614427)) (lf 3162411)) (node (node (lf 7969714099905612644488) (lf 927825094578389016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 101164197019656) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6778560549) (lf 3391835))) (node (node (node (lf 1122313) (lf 13086703644) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 927828389891932190) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 9002839851673342902292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941737)) (node (node (lf 918828891648401546) (lf 113262784905294) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583339) (lf 113254932676666) (lf 16040583339) (lf 16040583339)) (node (lf 102762089264516544363790356) (lf 130852890460196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211529)) (node (node (lf 46731190509573) (lf 954842294296150032) (lf 46731190509573) (lf 46731190509573)) (node (lf 3422871575) (lf 1728560) (lf 3422871575) (lf 3422871575)) (node (lf 6241820701) (lf 130854635290686) (lf 6241820701) (lf 6241820701)) (lf 3522869)) (node (node (lf 1279072873654468628) (lf 92363272028188) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 112713432342661) (lf 639588116121894924) (lf 112713432342661) (lf 112713432342661)) (lf 6912794663) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 855771900802154638) (lf 98964502642716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 40136939708425) (lf 93467883945996) (lf 40136939708425) (lf 40136939708425)) (lf 1049465172316979368)) (node (node (lf 110511187370117) (lf 107212987940894) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335497) (lf 7822320299542938452008) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806735) (lf 114359947362352) (lf 61028331806735) (lf 61028331806735)) (lf 8389566517)) (node (node (lf 13892706439) (lf 900799095143366672) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132547092496) (lf 112158642372672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023641) (lf 114360618450986) (lf 2023641) (lf 2023641)) (lf 3408153)) (node (node (lf 2080563219) (lf 756688304577249304) (lf 2080563219) (lf 2080563219)) (node (lf 4362543129) (lf 720654014831771656) (lf 4362543129) (lf 4362543129)) (lf 942187) (lf 3342661))) (node (node (node (lf 4630683653) (lf 711647908310794256) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 109959484866588) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 81373390077966) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944845590572)) (node (node (lf 11476770955) (lf 13086752826) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 94566456229932) (lf 11611234443) (lf 11611234443)) (node (lf 1513254010118275088) (lf 882809991307231294) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 206715166064696)) (node (node (lf 88520417992845) (lf 774698305040252944) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412517) (lf 116556689277012) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777877) (lf 16375513136) (lf 1777877) (lf 1777877)) (lf 3522847)) (node (node (lf 10330573028832560971784) (lf 900803493190172696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 8560027915313891016712) (lf 4362592287) (lf 4362592287)) (lf 1990819) (lf 3375445))) (node (node (node (lf 2617368583) (lf 107212584779800) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 774706005782396958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 134149948997646) (lf 13758980235) (lf 13758980235)) (lf 1648386740300070990)) (node (node (lf 81000834017453136196747268) (lf 13087244352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 954862082686713908) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399313) (lf 6789203550022498926628) (lf 14027399313) (lf 14027399313)) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 918813493921579024) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 14161281072) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 134152767569976) (lf 1810635) (lf 1810635)) (lf 3309867)) (node (node (lf 7969822190145161560200) (lf 756691601501437980) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 614467) (lf 104462731952136) (lf 614467) (lf 614467)) (lf 15638241445) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 112155286855708) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 900806795349000222) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 129752305074196) (lf 130305886871693) (lf 130305886871693)) (lf 130857723298000)) (node (node (lf 43432789811215) (lf 116556688949315) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 109959484866618) (lf 16040386703) (lf 16040386703)) (node (lf 134705007206597) (lf 1044926379994775590) (lf 134705007206597) (lf 134705007206597)) (lf 3195149)) (node (node (lf 83418980840616371454885892) (lf 774702701744455704) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 950373882933149752) (lf 1515577) (lf 1515577)) (node (lf 1810645) (lf 129755526299716) (lf 1810645) (lf 1810645)) (lf 3506487)) (node (node (lf 1302559) (lf 92367298560028) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 81373255860236) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 10805829777) (lf 113254932627484) (lf 10805829777) (lf 10805829777)) (node (lf 57729259970569) (lf 936825693676109836) (lf 57729259970569) (lf 57729259970569)) (lf 7449960491)) (node (node (lf 110512261243017) (lf 954855485616971816) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 954855488435683368) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071971074416656582) (lf 11946688562) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 134706483601589)) (node (node (lf 9346855575561) (lf 79173293146128) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 116556554731584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728663) (lf 134151828045866) (lf 1728663) (lf 1728663)) (lf 3522841)) (node (node (lf 10671562903) (lf 7379472332187444281368) (lf 10671562903) (lf 10671562903)) (node (lf 12416614552) (lf 81372987424776) (lf 12416614552) (lf 12416614552)) (lf 1925349) (lf 3457353))) (node (node (node (lf 11074084997) (lf 810727102260609040) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 112158642372636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 90169483231246) (lf 128107132035209) (lf 128107132035209)) (lf 15906726061)) (node (node (lf 13624270987) (lf 13087244346) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 900814491930394668) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1098992669026058320) (lf 14027448521) (lf 14027448521)) (lf 8523833459)) (node (node (lf 114909770817679) (lf 810727102059282448) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864341) (lf 950357387305697292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777817) (lf 101167015591986) (lf 1777817) (lf 1777817)) (lf 3260709)) (node (node (lf 88520954912905) (lf 83571205734424) (lf 88520954912905) (lf 88520954912905)) (node (lf 8523341883) (lf 7010510420318724866056) (lf 8523341883) (lf 8523341883)) (lf 7852597349) (lf 3490133))) (node (node (node (lf 11208302727) (lf 927848735823216664) (lf 11208302727) (lf 11208302727)) (node (lf 11342766215) (lf 810734802667208734) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 6789140490831622602772) (lf 1679437) (lf 1679437)) (lf 1958119)) (node (node (lf 112711552835723) (lf 954873085252239432) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303844) (lf 918833288352202804) (lf 129753983303844) (lf 129753983303844)) (node (lf 942163) (lf 7010591500505180471332) (lf 942163) (lf 942163)) (lf 3227907)) (node (node (lf 12013756563) (lf 79173293441040) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 950363985986175012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2056403) (lf 8707718987882426777656) (lf 2056403) (lf 2056403)) (lf 3244337)) (node (node (lf 2080595987) (lf 86865713807388) (lf 2080595987) (lf 2080595987)) (node (lf 1613893) (lf 129751499767816) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3309923))) (node (node (node (lf 79791760605869319544422404) (lf 116559171977244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 86869875327006) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 11007164452) (lf 130306155323533) (lf 130306155323533)) (lf 16577896691)) (node (node (lf 9961593097067841052678) (lf 5829855753602429288464) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130853293572238) (lf 113258019799098) (lf 130853293572238) (lf 130853293572238)) (node (lf 8117540287063797563540) (lf 8560118003799113007142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3211535)) (node (node (lf 99516071190661) (lf 900803493189877784) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 14161576004) (lf 4362543129) (lf 4362543129)) (node (lf 1040479) (lf 130855843250256) (lf 1040479) (lf 1040479)) (lf 3440955)) (node (node (lf 10551960982613777399822) (lf 94562295316508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 855771899526365196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870068535266164902) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c2b784f089fb138427e4e4789c2391a782c3b907953c0e3ea880f0d6d3afe2978ebe9b6333dc1478db09e03209c3c288050e2a0f3c35b828d03693bfe2608db49dfb04645584efb8d7a3bc277cc16b03dd3a9e2c08ea69d73138475c4ef79c963bd635a8ee39dc62062727c3b303260f2c7278e6c9de7368476f8e6f0f0d3ace2ba81691d663a4c0d84ef1878236ae2bf8daa9dcf14d47734eef8a6a15d426e816b0d2a13c4769ced30d693b6626e816b1db13bb6775835f0d3e1a842dc4eeb830a05f40114ee9819607b2412c4530acd1cb6396882503fa154436a4ee7836238ec35a4ee582e215bc34d8e589dc7206c4034ee18e521f544104edf8d7a3b7634b86ca9b5736ac0fe4edb89ba3b6634a84f09d1f15d429a86951d1d3b5e0fe8e4f079d393672683cc9dab026c6e14ed39b82201a768c69b0d691dce1b883a90ee61df640d877c9d9f00ec0764771904e1dc2766ce8310093b2e20287c3904e1f0c2884e9f876e39467288e9e9d93154473e4ec78d1a1ad23c5c78d0f153b1641687af8ffe1eba761c16b0d2a397a760c07303693afe0b581b09b5316041e18da89d7b1a5c35a4d9d86fa3672745c3811b3d2a162bf8e8a95032a045424a8387620f2a540ca8307023aa45404ebb89b637a275cc1830a013ade26484a49d6b1aec73e4eb382d207ba745c3bf0da939260f78e491d1536a635d8da91b2938ae2708e2a8e6f1e3439b4eb18af213442c44eaf8e620dc43bac80b0ee91c6640587189d5b1e14755c8271d1536a66d48e7c9d531b0c7514ea79ca207f2752c3771d470ee473cce791cfd393672688249d43138428044fd87d613f274fc19b1cd93a7606281f09d37138427e4e99832a06c274bc1dd03dd3a560f78e939ca61c5a748cdaf036102ae0d2840b0a4d02a6054800901553a3e0b58e5989ba3962746c6bd0d953a2e2bf88250da93a262ba8e729d0f15d473d4e8583ce04041084e618636075a72fc52f09ba397a3bcc78d0ef11ee673087b89d07209c4124e818d7639fe2bf83b90da939f62bf83c30da939ee1dd8e5a9ccf399c3944e79904a209c73bc785079539d60f186bd0b02066c18d83bd07521df440d872f03f939ce1dc8e5a9ce3101c2254e6f90362062736c5810766078c0fe4e6b903a1eec2784e698f7e399e3ea88210d9539963dc879b90361e6a3ddc80b0f75398e40c8e61903620a272fc4f1036239763dc881b0e2d396e2bf86bb1c96206440d88290da9396627887bb10161c940f74e578aa21b2a72ac68d0d951cd63ea87349ca7206c3914d9f876e367c728c3cb1c9f1cb4726c8270f09392e35d86ca9c93209c390423d807208f2723c57b07d613fa722c3970a6a06d23a2c07d0e8a204c3764e438bfa17ec2934e15845e17f470a47f584621fd2720c04301e138fe32883b9061d38f615c85b89c77203c71cc7d50e391d4605b80e88e3f1c7c39c43138ea220543ae8312886f175421b86169c6f1cec40a875d06211fd631380b705b20af2186c30d01e71fd439d40ef81de002c079432b84661a1c19582649c6b17cc34386ac86a308cc1a84e338bbe1a92718c61f1c5938be031852686a3056c1a883289c5b02c41594e2b8aee14021f4c3d308d60fa2714c567017211d407847958fa61e52713ce030e71121e23b84870acd38960ad8043030d388e23a85668907120c2b34e218816008a70fc3d309d60f9a195c015065538760ad83229b2708cc6c946378c3618da70dc0ad0242034270cc5390a4d385e31f85b89c2b01ac1324dc78096371a3f3c8030fcd1bde40a86f69c271d4c3708de68db71b6c0034e1182420c32707c74510261d6c18646dd8dba001a706c8030fe1382e6fe831488030f6424284008ecb120423985668e3f204c3b246eb8dd61c7a704c61b0bce18dc2cd87ed10261f5a703c3d90801381637b87f5902a1d72374c6e90fe9380e40987448e9308b402685e304ad1b8637087488fc3166c37487e09c03188c31285669bff0c3c6fec74510261d6a6fdc75b062137e63a3876b902a1d42372c6e50ed537de1ec804d0bc60ff26fac3d9009a178c1ff474f90261d3a3b3c747102a1d9a249c05104c91236249855709191bee3e986fa9be71be46f8c8030f250ca634183289bdf08b402685e304a937b63f8873d90061cf26f5c62f01820af23edc6e10fb6166a6f4c5770a6e16226f3c22900ae09726f2c8270e59378e288873110161f1a6f0c34b073d377e1a08b9e9bbb01542f4825c9bb71a0c2e986a29bb3202440587889baf1ffc3cf4dd58a7a135c2c44dd389c214dc2934dd184ea09a45db4dcf8976114c2504437886e10ac2934dcd84660caa6e5c5270ace1a143564dc99b460864226c1e70045111e2268515088d371e1ec84fb0bbe10026e2c54103a5370e2a081d49b83206c3dc4dbf83ce030a6dec56f09de36ee0f68db98f76202c3924db788a211ba6dac407094936ce22984889b632ee45e28279179536be39688270e2936b62c081e30d8607fc6d5c6d51b531cd43ea882e83af07741d441cd83ae14640e644b788360f9425b87b18f2220543d84da78c3a18da6d2c5e70c3e194a6d1c1a303ca08626d0c38b0795367e2c081db1b2d367618d83709b37027c2244d998a6a0e1c35a4d97876e36560cd81fc817302d405c85669b27056c1934d91844a08f26c7c04301d5) (q (ReplayFast.packedGroup 6 0x2a9a7c4c0f50216293c7c3c19303b607ea7c2c66109451ef63d387bc9f071dc46ce46ab89b61aaa7c0c553105d3dfe1c381b09efb068c0114f7b8d761b527bccf0b0d953dc63e384171e511aae4ce83870d5532962ef83fc98b7114c24f46ab9ee237746f48ca518b62acc55a8695197e0d5c353c6ab0b421a9a7bbc52f1eeb1a542b68f739da613c27b8cddd1bd22acc4ce816b13fd3dbe29784dd0d2a15b46cc8805100e1f0c6e0841709d90c361868d909edb114424d4f6b8b8636427b4c1a302c13d9e7328424902b15cc0b58ebf07c220527a7c6e70f9d3c161c38ebe9e0317541fe4e5d8aea3a32716c53502d62a9c72e81ae9bbb2ad44ff821f149e37460ed8f4e9b7b1b6c3864dad809a178c12c446d88da1534366482780960ff240dc44f0c66123a40ace5d1e51204e2ea83f89017092c1248e06901314044ff471d82c61c72401c403080a1b4c558864b0949200601e804109fd1ffe03085268a9f15f42a744b787a612da3fec56f1e01124e11784928ff713746de472383c61c8a3fbc3811e091fbe1e08dac847b173c11e46378b7a18da3f5c2271c590fa62e383e88fbf09cc6e847d584f637723c6c21d13bd07fe2c081fe863f08ac18f425d844e0972159c22905650ac611482b0856b08a415a43e587a60f921f3c3d307cd0f8e1e983e28477089411d4241844a090224dc57d093513c626e84f089db137427646d58afe1b52101c581040507ee2c081fa8403160410046d38afe1b4a36cc57f0db112662be8498847f089411f4239844a08e23c0c78d0f011dbe3c6876e8aa71f542a947c58faa1f12394c7d50e511b7e40186de8e1f200c38746f190061bc23e6c8150f991b7640a86dc8f2320543c8473b902a1cea3eec8150fdd1e9e3ff87a68cfb202c33e47c790161f1a3ecc80b10111db6405876c8f93206c3e447a390361e8a3e5c8270f951dee413877a8f071e0c3fe47d38f061faa3dac7830f691e5e3c187968e071f4c38146f38fa61bca388c7fb0e211f4640987d08db7204c36d47d790261fda37ec8130df919f6400867c8b371f742cd47d18fae166a3e7c7df0b351f363ec859a8aa71f442a947cb8f9a154a3e4c7cf0aa514463e485108f8f1f1c28847c58f961442371c7c50a21001e37180068dbf1b7c0034ef18d86078c7784f65833607f62c081fc89fb14e42bd84fc9ec7067c10946d78afe1b5a6cbc5811b2d3cae2608f2a9c3b08cc70e432b8bf60caa718c2291c610ca6119832884b308b412c4257845a095a1fcc3d907f10ffe1ec83fe8d171394345416189ce0582129c22d04a50956116825484a308b41284265845e0992282c4e10a0913fe27084fe8a071384281445d87ba11721fdc3d907f50ff61ec83fc88230f6c20842bd84620af2193c233064d0c8e1198322864b08cc1924efb8a7a3bea6f5c2311bd5153e0fd854f09353d86229848e9ebf3b3435a4f5d807602827adc19506e93d662f986169eaf0cfc1a08cdc9eab3a145274f538d762ada7a8c06f07be11127a7cda9156d39ae34e8e6a9df715e426585889c1b15d477d47938c7238343c94e978aea3a5a40cc69d10313d2e0ed8da89cd713742ba8e6a9e071efc410479b880a36dc212879b0f453bee0ed81ee9db31aec2ba86ca9cd71b2c0b88e6a884f01dc2134c05820204140114aa78a6a15d476c48198aea3c02280cab5150220644ce83991dde2acc29b8ab7156a20644ce8a8107323bbc55984e10a6a1aec2ba8577180a2a9c0ee8723149e087c49b80710f3e058c280479f9d2a06b2391c1931df51c7640d872303e9109e27085350732181478186b70a1e203440787ff0faa1e7c38e8427035a0f7c0b184fe9e0714d41cc80770c0a3c0c0da4c059bd2136c26784d50cea24dc55780ef155a032c3028c04903314fc40c8ab69e8f162426d84cf126e2abc0778f2581962ff2791c21d03a13c6e22985790976122240cca81070a2ad435d85751e962acc2bb8f470a1214c455684d51e46162449b821d149e076c78d881b0e46206472a8f249e3715fc397882903f61b4c07a80f70c963c6a7a3c57709c22ad435d85751e9a2a8c0c185018a021a347a34f4d8d7615d434b8f469e971aec2ba8f498a5a1a547a3c6b5100e206c40c86ca9e8b201c3584f438b02064c0fe4f418ade05ac74b4f3f82c63a8279ec16303a11e76405879c89df13740b58e971b7213ba79dc78907951cae3c6872a9e7315bc0b581ad1d263a5a79bc1db1b293cae3308f2a9e6b1adc75588048ed3200c3b44a858d862a12799c6c3077e3982798c21b033e04240a78211010a02440f2844c9e5f067c2ad8f2d821208423ccc7a90f313cae08c8db49e5313742774ed78b023b5a793ce530f0d3c0e781871c9df315bc77c4f258a7e1384280816309fa3c8c55789371dd315cc7744f238442375272cc56f1cb13c86116835c9e2b0d7478a835e9e0305c472c472d87760e542c081930a6a3c0439646e7800e1f4c3734f1f832606c278ec09b09b2053a6cac5810786365278dcdb515613c661c286b49e2f206c39181f09e2718147894f1580920952789c3850d6d3c460b180c503d93c3e2a0809b02a2053c05980f1008e010c2228f0d8a46073a384ce530e111efe3ea87be8f53209c3d441b7807603a20d6c1b70a1206b2785c5510a8607ba784c7190f113c1e26e852d02e2) (ReplayFast.packedGroup 6 0x1b5272fc56d1cbd1ef61f087bca02f327c19b8c7e8ef31de44184f758a5a3dd280ac1951dcd404e40e8edea0231a6c34b89d0a01f3664766cecd1509403677a8ede8ed71dac3ae5009a012201c805c6950a5a1ad2804ce6f0d2a3972803c1dd0aea07c2802cbed172e04ac61c5003880e13042254fef9fde110a800c1dd03e13fce0b48ff2831f3a540d7418b831e00340c5434389e21f043b783429fff01c43cf4e5f832a1a7472f4ffd8d2a1b2a7fdce5d1cde1cba7fcc04501d13fde05e8022894f04642534e5f86f6397a7fac6830d513fce1bd81b09fe312f42514fef8082381a7f5c3dd0acd3d4e2f086a29e8f1a5473e4e858d2a38ea6ebcde50a2137463bb87750e6a1c6e415871a98e7011412c4c0184be0a9255bc7d91b312ad631085b895671f3c3ca83e4956303dc0994aaf81ee07ea556ce6f0ada1b2a551cdf107c9293e34b8d9893ff1e5c3a141918bb60ff2088c191022227fc6e8853f0aee3d1a49bcf79100d228e0ed81fc901b10442934613899e37a2211c4231bae2034358450183363bc2088cfeb155e2acc6e88191156a184c527819f13fe2a8c55b85010322067c559856b0a7e0e6c45181d51d0a079c037809f126e084455680cb0962044429583e10f362ac2551c9ff0a022abc55981910a7e073c0e8809f012a0e6c55683fb15460f840b88c728c272ad455989ff0c262ade551852d1ea639aa309cab31fd62ad460089ff0a02058c0c8817f07363fbc5588613155a14ac557856b07c23ca43db8e83156a3ad455b46138a7e12fc04f8407088a184c2254fef93fe076c55784510a5a16042b584dd1fde2ab41f08f290f6e3d4c3e54fef9ba2064429f809f1b86148c7ed4fed81ee1f32600cab31ba2300455189ff02e231623dec56b1b6e1ef42764c019fd637446004fe39fc613b2600caaf156606444ff85010736073404c809f012a24dc0778aad07f6032c1f08c009fd737440c8853f1fd315e4452c4cf0b11228e0c8853f114622940bc817f13fe008c280808b073607527f3c1e7021e08427f2c4f11fc737047a247c58f8a203a7f0c7c710553c5e3908de50f52202640481fa9ba306444ff821d1ba2293a3d5cf170f553f7e2d486a49fbb027c26a86150a7e3f6c2238dc71f753f6e30a84d508951e061d487811045396634a8e589fb31cdc4084fd78d021a927eac0b301d13f4e3ec86b49fa314842254fcf880e127a7e6c37d0d693de67298e6f1ef13f2e22887ca9f9315942474fc787fe176c2474fc5821e04540114fc3897a114c7c24db3897a36ca7e0c7d90d613ade3308eb69f7f097c0364fbd813207327ddc5150a46074a7c9c5e31c0d376e1ad8ddb06c526760cf81d49013143c24d4511877a078c7b24191956a26740c8893713fe144440485751f262acc6f485370aee12a426a84cf098a2ab455780ef156219d4039853301962adc3cd8b8f1e9a0f7c4008aa31d3613fc051835706b2017c1534f9393fe3e4c55b4fb980e63772782c1951e093ede1ef846e9f6b03dc3f74ec5808e0ff224cc4991d8a1b4a7d9c7190a9d3ec605980ec8a23161c2884faf8082028a7d6c0f504313eae7638ea09f531e9c3934fa780b6028a7d2c0a31f4700540c34fa18f5e1cca7cfc47f01d93e761c886b49f37010401d848c9f33122402383fe8c27184c7034f97808603a2764c4550b71365605c80ec90073794741871b9d923652288c9ff156a2adc28885771f262aca288cab513fe0644111871b155e03bc55b86bb126e032c4ce8511155a01cc2588e69168e2acc2c2853510063cfc71d4511955e2adc2bf88090a7a18547c9851115651c7622c8659093d14464ce8535032224dc0658575032a14440378e3b1bba1a3438b871d1d41144622584470806101c1ef8ab1095a2d1c6db87a70a213e4e734899c8e3715e44ff899d1f262adc7348ab30a6e26745568191126e01cc35d871b095e2ac422985351bba1c5474186d30c9604642514f95905239bc72e4f4d8a6a3d3238dc99d0a6a064449b8aad00e627fc7348ab31c761aec4ce8191126e01cc29a868d1d360f7c6ee87150e363a0c6eb86d3084a192c201840518b62ac2734c6bb0aea1a547348aa69f2726742bc853508be202413388a3114a104c29e8615156e3e4c5598e4709fa0fac221840b08123e545518f4d87223d327cac6a10d3e3bac2dc84570c7a12227c9c6bb0a6a15d434a8aa70f6e37043dd8e83100e207436986b10d8e179c30d85bd0c0e18e43ee87e49f231aec3694e7d9cfa3b346cc46e389ba112c223840307be1b8c6e084ec9dfb00f405148038afe14cc0ca81af0e2a3a0c3e184051dfa200a7bbc16b070e3dda732c03b09151eb62d486a2885310a473284ec8a9f1cc43d6854e9c77377471d8d989f1b0f0c7c68e7c9f1f004c0514f898d861b527aac3df09193cfe3468f3e9c5b0e1c35b4ddd832a0e1c0da47cd880a126a355c7cd0fc914a602083fa832314a455786ab101212a46ee899d1bd22acc55a8f8f155a12ac55889ff154e1edc6f28f89029e053403780931c5a03c40c881931ea93e3e04e861502a2053c22380471f1702cc07845298d5612a44ce8ddd1bd23ac45598529156a2adc2b686951f161aec3db8dc10f763a0c403881d0da61ac4363864b0c0218cc33b4f8d905e1cd41004f8b954e27fa6e8cdd1156936ee2ba816b1b76))) (q (q (ReplayFast.packedGroup 6 0x1b0c18d88290efa0ea2895c4d50b11220626e856b0f91166e43f88810045020e372859a810302040008082a25319847e751278ae2449634b8e5a9f7b0e6c7de5123834202340e7511f876a447a890c6611b69447e2b5911d8d2a396a882c57107c23b4a810c53502da408210ac217042a14642ad8588a18f14542c450ab8afe3a0c3e185490da942a626385890a2a146425085650421407e2b5901ea0a70a0482950a585a6429284cc27521313fce0ca8ff29c7714d471d4f8d83363e32840c3b9218d40fe01e9080a0570a14854433f867e42aa716c2c12055377629a8e2c8cfb14d46ee44df89be19f22efc5df220931ae05b8c6a847b14d481f4225844a08f21f4c03307d1441e29b9106a04f0d64813511b8d860ed436a4ec38aea3b0a40cc52d1031417e25284a3081e417a70cc4e11c314406030842d082139ae8808362903320642a88e6aa233354c6c4833d19d9445e4148e6f0d8d445629b85771d35444e1ec83dd0af21344244511187b216d42d1853b09fe3a6c0c186a4a21f3c0c364510d8d8a159a631cc5d18de0cbc6314bad89b2443a3efcbad221a1f7c663827f1781366e2a083d907b618546cd510f87b20f6c04d8541088944365d68bcb19a609b467b510b918a0f84468510991d6238c1f088f8a0d30e5c83451078aee13fa882c4fb07fd1b3e2f886290b711b2636485430d9d3eae1de83871f553b3629a8ecd1c59440e1b185d922030d6c34186a28803011c2ed8400a1ff197c32d85b8a1fb11e46fb50fb95221a5454950f98c6216e287bc0571bf91f5611387d48e3f1c7c18f50f580be0282879c14301d141f6022907ca1e30a6433b50ef8bae43b60228254a1d719ec18f50e98de21d4a873c5d30c2d43960f18f42a1c7175c15090e1807e0952867c67705370a6c86750d980fa1bcc3a050a38586428a864c2b9056e43648648264a1bf0adc01150dd8bf2099286dc43f014943662d582630045435e2fb8264a1ab017c02d82fea1a7077474750d192560ecc4a950c3a18e430c53a50cf8bee433602f8264a197186c31c4da5892e3692843c23304be421c2da8022a193005c2dc50c787860efc53150c580aa42d2861c3bd15e9430605882b2a17f187c15950538b86179c829823aa17b179c30350bb823a03aa85cc057216942de02b825ca16b17b412e50b38162426a858c0570bd20972857c5ed1bf942b6378875ea1570cec67850a985020a1c5e240d380660f946f980d2a14f00ac6c850a58b9242846f68638a14702bc84d50a18062364284fcdf707fa0104156509d886a37da84dc61f06221dac159509980ae4262702c3111c0a035284cc5e91bfb0c446fe825ca12f162c2c9863891cf14fc1108eb091cb239c4728022a0eb00ec09a90748cbb1974206849ea12b10ec2ea804107fd2ac62568ab0a12713c46dc8ee8a123056405d80229c1316f4704508f983633441698d32a11b01042ea843b07f931ae16a804501e12ee6007801b01d12eb65dc828104ea0a345d64bb998d60a1c1378bb898d731ac5d7508b801a03aa844c363210f056c6e65085801600640c45083801200540c45081837e028283fc03f20fb177412a476f8d361dba6a0cce918560b346974cdb808a094266bc1dd0ff91dbe78381710f821dbc1a24c6b84f63302633c0b9180a03a262ecc6718d6336c19f8c5c98d70cf419d8c6a98cf3504633834119ad094e2ee8252a0f7010c0c641f58ae6033c0f941eb83d615140fa45f38be61ab283cc615200541de0239075816603aa839c2e9055141c605b80ea8d571aac303506f80921412836c049009a13fa835c5a5001e16dc0c386a51d4136f60148f430402152c0ed81e103be014c3e3817707aa36f2833c7d90e32419a723c53909fa391c346816320290dce113822b06e51cce39987af0e62160407b84050f8e151e2a3849aa0d314d40d850678a6a366479f81b09b2714dc2bb90650d06364c83350638a6e15dc74d90631d41419e35285df09fd41967508e9b02b6418e02581869f5714d428881e30e623a443ec81631f55418626c8df6a0bf116c011505d894a128c29185650431416e29c8e46a0b3189422e50578a72112a602c043008e13fa226cf69180a06967b48217042a069422650558126021c0115023808a408a192c5a10649414e30390518fa61d0a827c563091140c604e90309ed307940d1821293ff27fc1f24d9d83ca3da23bbc3bd033636740f187770e6a080a826c60700fa412e37987e8a09300ec0754ee78d1a3b9a823c0cb184d3b962968ee4a06b367481a85109fb714f47ed4415882a13b27bec1a51ef9411603981aca087076c748504182e215bc34d8f729e673ccc3be882915093dce2968f72a07f14b429889c2a07b042410b503b8f8a1ada81cc53d09ae112a4b6c57f0afa25b2765c57d1d953b4e34a8ed2a06f032c2b981f09f7314d47dc4ed39da613b26cec19b1b39397e0b68e5ea06b1cd43bb4d9d877a3672819c6350d9940c630a902f89b2111a806c697201940a68149031205e3432818c2c1059a305a817c2c7183540a66689029199540b616082cf1a3540ae1648d32a0530b0c6075027809240962f082589d23064c7488f428beb17d42f98526a02f405c65a50238bba0b6c12c50218ad61a6c7b9501f87c23ca280ecf031c95406e34d8946a0331a5c7afc6bb1ebe) (ReplayFast.packedGroup 6 0x15b48c549c98ffa3a2c50b47fd8ffa15e445289cc8ffb46d43fe838b08da259c5998e7713922c9459791cd1da12c9629f846d1bd215dc254912b098a2c948e48b2a914b14fc4524b2d92d22c9c7228b2c8ffb3aec8ea91e911ce47ac73b8b370ffa292a8f5c9d10ffa261a8f4d1d51d760e2c2368b2f1da2201c6e08f071479475675d86970d4e32d28e2c6e1216946b62b68e8c9d3f0e0474f50c78af212ec8638c5aa0d714fc2c45011803e41aa653c6a70ac615647eb83f50bb212224e6d1b5071647144e686a7073e329c8d69010939b3bec1c58de90952134425d91ad121227148e489cca38b46d41c5846d2389472607b8531076e066c39982009c8b064c72251c5a35a27228dac3b722ab1a5c1c583cb0f121f648d591550a8a3a9a8d5c5090d6938ce7548a2295bb13fc7198ea088db46d48d591d5239237a429b8577095244ac262846d142e24448e28a1088db15c42c081db15ba0eec35d91bf1b5620a42868e5308da1f2423181f095bb076c4a48add0f562b8a8dacebb239111b63d18e6f08da46d4364446d8ae211b28efcee103e146ae8d591d49e2f03dc2288f1703e13f4e2848fd2a3ab3a2c8ea51db9e4e0f423d5c0cb0f563dba8ead1c90aee14dc6f483b703363aec89584c5123a28dc8ea8a42a393476c8e486a723be479e34b8cb4a3b7476c8e4c6a723921a5465a51c9a3923a2c50a51c98a5a1a6c8e487fd14454796296910514711ff6296869b0ff9478e0c9816903b615cc8f0ce9520d1477e7458a12a3bb0eec35d8e78a3b73a2c52351d9a27a05428d5c38b23551ff60ed87fca3af0e5418583cea3ab10147d0499b8b02078c36186d51052266c440845116352dde1f08b76a3a70df449f4b778a5a15ac2764b6b96ee2dac0948b4aa3a3027c83c4fa181ee11447d051cf85aa03b28e6c7d90e35472e40081d287930dd43598275079146ae1db819b23553c36786849e8987101c2619132a06715c48194fed88a203dc7f651c987660e2c6d08fd30f113f8e2968fe2a38f0e2c7544fa184023e847f651c581ee11441dd91bf105a20bc3d787351fda143c10051c38c5e11728e0c4ad1b6d46fe1dd8f7aa1cb03dc22885710b02078c1d986bd03fe439439791bd8a1a1f227f7c695222d3fb6256849a88e346d42384f6f896211447f64e859ede3a12715c5371c5512fe29e8407097e1112710c24307411f161ed8e20836b137429a81b50d6a100c3e24fb38a6e30148c94f51897e101c29e8fef200506d629a86b5100e203c6e08e3909da3d440da4e4580e603dc2028fb31c8922ee1cb8e4f0362466c34a88baa3370e5c29a83bb2335454e8a98806a37713148dcc6610ced43962c0845101ee12b487281fb0a1646de3e4872ea36b0f7c8d9c68d2229078626a81df8c2a19da02cc6bb0d7a2bd2003c05903be0784003871102e546c61c086b49b3311444404767872e1f6438c87751bba36648348e4506e20dd433d81550ecd46be3ea80550e891d9e18f87670fa946b61db819323520f2a6dec6e70e9506c61cb81930a6a16041dd86bb0daa4534415882f100a1c5439a86b51c8a06c434a8dbca35715c48aa51a98a6a1e143c487710fb21c641b88d99067206c2352c5a50b6e1a928d3c04522e13f7e2ce8fdea34b0e5c72751a399ba34fc19a8c6c8f031e0474651a18b4616d43524e439c8609922d5c5ab0b6a1ab489f510d8b6a16c41ee910c933716040f186bd08c1241e4cd8075120d3e4e0268f92a33f0d4c8cec04904ad466e35a8805229b3794741914ca11342241ae459f8b3e168436251999bee44528cbc67f0d4a46562ce86aca32714dc7158ca5220d464621a880107f9463e31382bca31b08b411882dc9e0310cc780518b8a5a3b6a8c4c5dd04ad461e34086c4a30b097c15451838b3e16bc352518180b6028288bc6bb222d45fe2cf85af0d4545f60238e06a22f445c7bd517b8d06458a8b7d16f1d6945e6205844aa2ef177412c40ed816e03b28bac10d029945ce33282fca2e3178412b516f88c220a255bcab7103917be2ec86a281070dc41ba831f0bde020a38dc7310e3545b635d8f7b0c6a445a8b5c0bd060545a608b8022a24313048905167849a0b928b2c3c11f1144a6260912888c339bc6e085710a5a1a5427684611101458e2f086a4a2c318d4364502187224082230c4610d8d457e29a81b50d6e01bc30082aaa2bb20040e7515b9dc61aca8acc1931de1455e1dc83b114d145561e58ea70f0e15448a9ce6f1db9400e29e90029947328c2c38d5aa1cb114407b81fb1f42126a648d0e5192145168a28ca09cef0eec73b914f9bca3a0c8a7515186120f42755c193072e0eec7558f7b105620bc38c87351c8a0494100514987763a9c2a88e789daf45246584e77872e39da755c3bb079e3b5c3c285511d55453e1dd914d8daa15447a1514b9926161c69751498b0e35f2872c5871a4d36be1d9819321ca36bc72251478a6a0e5c35b51458b0e353a8a1cee30d8d2b5e8a186970d2a2b5a8a1cad90d362c7a8a0c2bd0b3e096289fc3db09c6149a89ec0db01c2008a405c80b055944ee2cf85a70c2d44e60ce8160a04719bc81182aca26f34b469b84eb18c944d66388d6709d635c2786c5151e1929661dd83b514b144ce22584450baa381a898c05b00760292897c541039e074404f839c9da314b4768512da236)) (q (ReplayFast.packedGroup 6 0x424a633c4e118cd3e7629a8f9ca10f056c8434e47870e391a399c4af0e6510a62958428902b14bc40a479b89561e6a25bc02d096d18c622a8630a3bb3a0c8b251d9833636aa8eac6750cde12328e7c4cd091d472635d83791d452a5e1688c0e926b24d40398a96a36b0f741ec849098931aec3664bf597ea04ac624518b8baa19da8b7c38706fa269a8b4c38b072e26aa7dec39b1f79453e86b8302a247183c891514d808a473a891c6090b7144161c083b7079d3fae2718feaa073191c2474f539ea60d6a811cd891a3e0b1469b5021811a37127f8c45309453f1e34d8fcc9f83139c2728dcc9d7b0e2c75e44bd88a612f42474fbd813e37127dbc4cd0ced3ea630a84429f0b114c7f84f7187ee13fa7a3c45322513b9e0b18ee68227044c8b444b988a612e47e7480988a203dc4044f4381ea3e1274ec4071d393c2e78588289e4f06740bc81ce9e3b05ac2784f13870e419c38d45059d42141429c8df69e171df41d54ee38bb6381a1c7cee3132e0e3c4d34ee387220e645434edb92fa28c40c98ef114313b4634691b09c5f39e471783ca9d6f01240c6423b8b9208ea2efc04b0bbd326e1698c9a994b1e0c3a647f989fe329475047dd8fba1fe275ac38b072a0e5c4ca4eb180ee36ba755c19b076e0802717c7871ca63c2a4cdc1db1d4d202e3468e2a8dc709cc86244c38ade3afc0b58e9486e70f1c6494199800e0dcc0cd8ebb163e14b426e8199137e239c26d8b15164615ac1e18a2f03b6130c5868eab07c22a4c04c814f01ea080c3978dc11e0e3ca47178ad88987001c1b98199137e14fc59183c31d762c7c4738b150ad6235446b809b0dc62b5c405817f0986266c579480b8136073c0ce880a9d57066c2c083850c0a40ec201840516363a760868eb69c5f058c7de437386e6239c7174aad8d7a2ab2717ce2f06e60664003858109a625f40ed857913821aec74e88291d693a7629686950ada13747298dc10f9213b422783df1d3a122a717c37311ce38ba742c64705c938be1b98199000e07fc4de4373800e0dcc58b8f4b14511b8e04d84d70a5a137429f858103361b8c78e86011d552106081814e86e73b442b88ebb000e136c42086950a5a3a1477183e1220a13b47f183770f6e18043028e831db6076c75880990556053c0a882ad01660bdc1b990230ced0dce1b98e2e9d633ac454a4edb9d6a28c2742c52d0d2a14fc2b8858101363c4c0ed8f1d100e37042308edb0d76058c7428fbd1e0e2b6a78ec09b0d6a1ac41bb86011daa148c81c4e858a5a1a5426e8581152a3c641c2819b100a3a147694f138a5a1a542c08a3103363ad4371882b0c023f02771ca27161e076c7584841945a2c840ed8eb50786066c415882f0fb21cd410180f51dc62c2c4208a910132053a771c0f51e39109620284ab08493b4675d8199000e26f4003819912fa076c4e08eb18b021aec8b74eab9fc62014742c3df0f86100c2224e77870a27ba728c06504c9202e26c809b2246476478747238bb6176474d41998e46001c5918723000e06647588537163e137477d8b0d0a6a064c2c08a2f03b615bc0b583c3229a3d0c38a87b70e623dc40d74613808606220ccc723000e2c5451781db0a6a064c26d8de9163e05ac8108ad903323afc0d78377073201bc549880b02a22c340628612833315cc0ed87150e2e379472981fb033207b2722ce971d263c7a706c535070e40ea391ce0d000e136c6f487229c5f090c0784e0d800e136c6f48a310d763d1c516472383b63a3c57887231641365e82d835709f92cb62288fb696573dec3dc89cc964b192c7c8480b813a18544059030938f019c71749b180b6008a45dc5312209216e296856d0d2a46c47718e8c908314c478947fb879a1c3679381f08c270f843fd44d19c9a446a236ca47146e0f8451e44639d5226ca003ce9f000d0fd61c08e5087af3f1c24540078702001a1b9c09502fe0732003cd9f000d07fe2688de8800f001c51141fd89a612320dac6a107ea14120cbc4d30299001e5928197034e11b41968e8b000e3a2c0da8e9f0952136c26284d5143e244c8e48a1a836b37a459540078d2a15b429684dd0b020e041db819b23623b4c7ba880507a600dc6f287710f86365c1008373000d06c618f858f0481065e236832d036a065c39188bb03623aac75d8840832f06d48df88291cde065c2b686951d0e3a344bd4197832e184c4d84197836a46fc417873510521aec1dd846d065a065c4c28de91d7613144bd88fd130243944c14199818a03d40a641979cde394c2c081db0aea07c470681fd03fe1b34056802f0a1a065c0cc87c902ea0f5c231870d10b61b6a11ec977048625d20dac1b5099e3bec6f4823d0b02271c1cb819316563b0c7428a3896573a2c52449b19d3e26c2572c8210e52401a3d5c0c903e106d60da89cb072e064c3d58de91d7612a426284d516591eae5988ec3147d06d62c085710f56271c1cb81931d16292434a8ae50a7a13540da4ae5a3ca29224e3ce8b13111eae6f48ebb0952131426a87ab1d16247c5228e4514711eae2b889891216273c4e381db0f55117605c845c95bf02740a849c9980a03aa452c3f310023014836804e8ffb11447d4846e88db11b43fe89c915be15e457288a513512b963fe89c908da2b7c3098ae515d20e5c0c9914f0e2a3afc50a49c993922c961c091dc939b) (ReplayFast.packedGroup 6 0x363a932c09f088d3d061bf81951e823afe7498ebea4c733fc1408cf2a4c349145de525f9ca640da3cdc3e10f35497602583fa9fd7007401081e91fd53f3e2608fcea4b7174c35192598b52185a214c0750ad610a278bc5731e2d3ace0ed81931d653e860cd8fa09bcf015c6f380f90e061d2a780c47b1e0138a60238e28a3cb1754762407f835600a403f47058bda125c07d86530f061c126cac0471c46365203dc053005a171c20d9239024e01ea8edc53b1d3546a664682c51925387e01b8e1ea1d701740de80a0a0cf05548754fcd8fca1fa48f286f300fd3a660d383a09b8701040c84b2788ce04b44b04905920a033406788fc920b2414064898095fb1d9c570cc9317fa0b0c6464a9d8b5e19223b3c2bf01dd15162a2876694f308840cc49cba3b607aa4b4c3cb126f1e2438c8e988a8b06548d443c99f8a37220fdcb33147e07ec2a289ca83f70e040fd83c88a8b0e5c0ca8ec3166214dc2bb90670f1248fc57e41fb8d1a1a540fd8b3087930f242a28a9c87932bf472e83b1102e207441187710fb21e2c8d583c88a8b2bf449b800714f2067c72e83b1103a15143ec8ae10d6a370c2988b26926f08747458a7883f715dc92c8e2b02c628fc2ba8937162e15dc92c91ab1d722b8451f8e2b03f629e410e8de909aa2c9c2988fcc83f715d40b1800703b608840e081ef12d21c8472985871bca1e1c6b281fb02520f4292cc68d0d2e3ae45705257830638aa927c19520cd41be026906ea0d33df42934f5f8a5a3c7634a8f5e9e1305ac79444718e4e1cac3d388230d9a1b242a68470956315bc78e4389872e46ac83441ad82d20e2455881eb0e4a394c38c8787035a04c41e84ab1825e04b41e88f090359203e403880f1022394c71c878b02d20e240f5924f03591c1e06587fd0e0e2ac2452c185114949562b7816b03d9494e2b980cb23813b867708ed88f7b14c434a87bca35b02540e945538d7a137434a8553104246b278bc1db019612b478b52518ffa1c82927c12b07a134ee1f08d3aa49b0a5417f4cfb99be33ec1348d24a49711ec83b520d833e48328cec5e12339486e2f6861f243544762bd83eb09113f4e2b6911c9b870e6c04f8dc29f07058c7154f73816a03aa52ed24b14b91dfe2b58f728a8b1af434b838b06360ea42a28edd201a205c2848f8287530ea43b98fd30efd297652e8a5ea4971a5c34d8a7a9be72fec08f8ba280f71e5c37a807a81af37cc06b4a5d8d2a2972816c1a10ffd117622e856699930b2c6644e2d9c5a253a217c42f00c2104280dc22f04620bfa716c6952035332e665902d1c5a3432665ccd119da0b146654f038d2a397478189cca493079c1085247801a3732922c28304ee33127abcf5718d933669228333067a3362922ccdd066e34fa7abcf571aad10a625883e10851490e32c8fcea4830de46cf495b8532435a0e4c1c90376149a4a7c94f12b5075e35e81d69d471aec4b7c3811d45253e4b7894ea4771aec91d520d843a14fc90691ea92df0e04754896ea41b4834109523f87022a0a91ec243055e0b823c0c6bd06361e027bfc1951efd48ee1bf8ea2a1f3147c273855d0432122424780471f89384e1cb8ea895671b9c3ab46438c8616e24e1c57712c720048c9493587a62aca1b9cca906e632823f5ce130fd51c7e2c685970e3e09022afc4e309ca15742af90f8920f241c49a807700e2258a483c9071385430630e90c0a473119420d83e4a46f10cc1fc5235892e487a919c497096548c628c9228a45f32a41d28c8c83631d4c39e8769036145f62ea917ca3d347a412b522d8bee48a2915c647091948a670a826500d2149a6f6cded0481352621d921499e331fc6498269190d31a66348c6119e20ce466c4c699a9231a419b8c789a930d0419a8d48a44f048c5fd52258026002c05052238cfe1a1c1b0522183961104054417582aa05d22e6c5cd068200d411f521f816238c407d87030ead48763a687592437097400282b2a43341dc83a8444a42f0dfc5414e9986fe3a6290ac5d50c2d3b062998ec0a42715043e28023011a1112404c1e504211ff63d48de503b62022263c5731c5644540b183df0ffa07aa085c4c7021546460e691911bd148460aa8172a41f05640f44fe58a5a3f92817c66f205d375610f8dd49cab3954715520d83aa074402d803d2121482e01f92098bae095a8aec53b03024572101c1e303360ef4101519d86b24672903c5c10faa0f943c88746a40b071405051e58b9e1cec3c891e5047d480e7758e2aa11f3c1c0b887c10e5607aa54bd08f152d45ae8b582bc9d7314ec75c48a58a722292900c72b1046392a8ffc62d057947f66a48cf1065e355a8fdcd531d5b0d9c6a343cd8d760eec75683cca3f314d41cb86b4a3eb15d47298e6f1d2e47d474651f78e42205c74b8e5d23eb058c40551f386aa45c2850c281214147c602f8293014d47be6678ce104ea330a62fcc5f0672338a847d1ef211e0b3461751ef85a60b3c60d4a9799da2a5c84750a9899a0fbc244848b0cde00ec223410b821642a410f85570ab612842918210a3db47b436a882b105e1f1c39a854b040547b62a885491bc6080a8f5c19f043a085a8f4c00d00120c9c2d48264a3cb05b41f34e4d9c9a3a027a9cf5306bd455e1db9156a153087c854501f8a56407a898c1352261432611790c8a0cf0e1c83350938ade)))) (q (q (ReplayFast.packedGroup 6 0x3b622cdc28b050a2eba2a9c6bb1f1913462758c7683e3058c3468834803b0a7c8cf401789a2211c0f8853d07b2004401083db003a005c2a985b109aa23b422188850b3618042b6852d0d7a1c9e34a8c5e8aa7154c1ec801107b6005c29e8aa509aa21cc26c83d907b614f4222872700de0e5c7098f391b5e23e444b85771ba916c61ec801107b6005c428853d154a13541cb84450142393c4338dd50af216c22a9cd9b175a07742a9911b1052394c0ee8ea9072a20ec81b88591139154e5d6857d10b223b447d81fb0aa623e2425c21b033e3b523fdc3b10ff521263c3923e906b15d474b872b10463a323bfc21b207913be0ca8e0c89a3211c0f8884909a213bc3bf45538ad611442a9477f90b216c62d8887889df13bc2d8c889110a446c4148e6f07b20044010801d002e447c2b88e4b2366166a277c11d0022138c010801d002e20d4428853310f222242bc8397076a44344428f1d03d23c3c2cd44d18022008400e801709a213bc2d8872711ce23b447488eb11ca0ed47e9472790c615d442545b18b6a16c436284db07b2069c393857922263fac337821f195632bc20c8cac89df134426d877f0a6613bc70991a51bd2087c44b477f89b615cc228887d03ba15f442582210a7e29e447685890ab61dfc47c855311f51dfe228857d223620a4440877f1129212e1ec886510c60ed455e8e5b23662182277ce1309de23e2393c85d11d513be2b983e109dd1346008801d10b203ac0ee884d0e4e212c47586c3076a446c8e38ea909a220a4459839506121df444e88a9247a0eaa393c8590e4e1ccc42747278ae607741ec90370e421c9c74187a72236494c884910702c621d4476886490eb0e5c039879e909b19cc426485d9c262172426c63310b221f4008801d01d6077444d8573114e213c42688752235229e2b984510afa12bc81b80cb0e422d1c3e5489b83f623a488d857510eb398c624485987b200441ee801d1171212642383d907ba21d40ee88591092238c1da911b09a220a41848e53114e40dc47788dc90b3238c1da889b0442384c42c489b89b637a44708abd11bd224626980e5245521ce050844490af1334323911c908f211c42b887319b2235a423c89b108e22440f880110b6a00742d1821d0a7e3fa443988c501d6235c47684ad0196234435188c90d2a135461a48919136211c0f8889101ee1fbc46d489b91b62b9466288db15ca230c44d8857073221cc10f84db1bd2235c77788d095cb224453c915910ad230e62e88471186215c29f8a7918c62242461cc5d108e07c41ec83dd2062230c26d8d8d118a15e4889887311ae122c31985750d7a031457286cc9b1b136c1ec85b50b46117c2558f131122087c46b8de911a2442c35186951b193c4e0c98ef111b53c3e10f81fe9d67136c10f8de89ccf441c81391149c2f4454671c68d1c75336635e83d903ba15d474788d1220e44540b1868d1cce3a5a62fc6cb1cde3d1262ec1f1023a0f6400883dd003a2a9446488b98af2133c24488b909152a961ec83db0a7a13547d448c990e6231406584ad023a004400e80eb11ae005c46187bd11a223b442b80a300e62e4a45cc64701d10cc61988c5d06660cdc62f489399b247f241ac87911ce20d243ec6c30d7a23ea42fc195154907c643e88b91126217c46481f1126f14d449b923e91e3076c74a8f1e91df133c2bc86470911224e43e8cc5112623c44648f370e6e20c474088ee998b14fc631c19f0b552ab68058695155a201a49dc53b09fd23b62bb91108caf14ec49d433198ba318c198833519c51956150920a83e30f640b1816b220e23b20ecc1f1026607647d645938caa164c32b4b8f8a6a0e447594ac98c8a385a563c7830eb11c1630d8704958b0a748f94ac388f603aa560c18320b52afe0908b8e8f3319fc8ca86a2893710141f08451084a1e6424d4abd9ef61a547ca4abb870a328255ccf211e290c96192825695572ecc1398cc49553065470983b90a8a1fda552cfe11509294e1dc81951d8242ac38a45458f120e042a247c58896111c1f787c494a304647e14a0585e2127a4d2c26b1a51268e1c58e2e9343064c8a4499f8aca122249dc1830a0524e629f88ad843a3fa2383c707022122ae0c98f128e0f2aac3998ac88d5712b438345eb8d5617ac49d89a102223bec456899f0aee22ac5024921877244b2456cefb115a03bc29f84d51bd216242ab855b1242044449c87f70f0e394c3c28e831ef61b545608551206d24e64a78fd3127124861d791291ec624845288a53019612b4601493b8d5617ac45686ab12763bec56180ef1e4a281a4d0c0070221267e29f912a915b3bec26b8f0e915728044fe911f14051dfe0cf8f2c8e671b0c4b746ab957e04442f5853f157a3fa455c86ab076a2aa2355c571224e3f4c72d8aa515761a3492b45eb8bd62afc2f5899f022248ec55e4691872e3bba2f5c1110bd613546f48977140a281c1cb853514060ee478e45eb9df614f408884d51bd216242b485eb134626944d086951ce517ae1cb85eb15923bbc56345eb8a6a0e5c91d88ab115a2b140b583b9032a3c1438a87190dd61dc474190ab0f1220441ba86d50dae17ac1e7914704ea1b04348877f15811a4634c86910d55152e39987c70a962aba8dbc1db24a23ba2101c1e3236e080a934d06d20493a4e74981ae9f4b00f47d252678166) (q (ReplayFast.packedGroup 6 0x99c132805f16ba09fc59c43a784ce0e9c8668b390b32030c5b483a70b222d4c144828d005e03145c38b8b16ea2e141a382e90b2e2dcc5a68b7f04560554056805307a613ac36d878f07d116661aa8b3905122dd22cbc55d09c215547c98df50866123a2c8c23109ca138c31385dd0b710e9e2fb83a7051a2e121d3cb390b3a099c0618b690462138c273803f00be437c12a42f981862da417882f8856b09a415a436d84ea42c217cc36d00620be41d38b5d057e0cb413482390e761d745a6858f82420c421d3c0c3074e2da217cc0c316d20e9c1b6803105f2163c1348b5c8b1f0cb45ae8b4d00ae048405682cd04721ce43a086fd0df6044407c8d9f1c350db60618b6905de163c1a380c316d20bac5b98b7d06da2d922c7c2f916e90e9e1758b6485f3030c5b482eb01862da417782f8867309c41458b6685f32d941b48b7c8563048484c4241859a2d72018c031005e2d3a0d8c34f1715030e0618fc116e5030e5a982b100620b0c0578229065a055406190bf0ea61d5c39e82390482099c14082690b221b9c0288b6521ae2e12061c2f90562030c19c83a5074e00c40aa8235055e03145b282dd03610be6158823506320ddc1ad42b196ba030c1d2858f05f22ebc158458f85622ebc05782c3217e1d5c32580c3074a163c127824d0b2e17dc15780c5170a0b8c14590a3025e19cc5c14597845a02bc1578229018a15842ae84e509c6138427385b90abe19047718b5316fa2dfc017815507a61b9c0288bbb0045163e2c782c315020a2c1448b8521c62ce22c7c24305860d961c0811085630b0c05782b116ba0ce430f90bf0ea61d5c5ba86fb058602bc1578229018a13841aa829116a62e2c017815506ca2dfc7c98def08be0b8c06a8479092704bc5c143658cf60f4c2e586e70fb61794249433981860e9417ccb7d05ea2e22158c2b116b90ad613a8b608563030c1d283a716ea2d4c0aa8b65005e0b0c05782af0562192c85f87530dc21b8c59c8b59007e0a740e28ac505fd0ac65be822d055e031427284e3171206c412782e30c4217442dc8b850bca09d405783c505f207dc5a681211bcd06c65c48b7d058602bc1148111078a0be40fb8b4d0242015c1e580f90f0a1c0474186df0db222ba061c2c3015e030c0d88b5d16ea0d545a98339171506c616180af065a00c40d8815516a506c638f81b10569030e16180af055e08a4062832d0ac2157427184e70b1e0ac439c8b490eaa00bc0aa86e5063e16642cb836706ca0ad43a986df00a22d9411785f905ee099406182f5004609245af47558b1e0d9c1b28b5105ea2d52158c74f0561163e2c78b8886730ce4372c6e50eaa0ac22c7c2c3015e42fc3a9874f0eb60e045fc858f16a52d26018827d0471163e3b4873d058602bc114832d005e055418f836706ca163c2cc82410dbe01445a4826717812d267088bd516922d6c1798b5e97f30b0c05790bf0e9e1d6c1c08b8505160c3a5eacbc1052a2d925e0d0d716c92eee17980c2975f0d9c5b24bad807e0a749024b479f26473c6fa4b279c061b8a572c6e304e6383a562c13b23012ad614f9208956313842738eb6954b010477149ff8b8609bc2f486068be3104c05445d18be21742461c41f1185174627284e30ba22ad24e1c053024a01f24d2c4e109ce00f44d249b18076138c27380b3136126960df81888f632d4c0d58b3889670f943d884b28f67049c23287b2926317b485c8ca50ca523ee02b849711f342e43a5870301f523be20d8467126218544b042cb859623bc61782c5182d23be16582d10586346a165cd3318360b2c68648eb91d60b3416882c3199923ae4758c1105823062475c2c5059e302a474cdf7233a3a6a472c1fb162d238e2a0809f1ce123865ea841b1ac1237e20d8b2691bb146c24e8566867f3d5c19f8c61067a31e246bcb0d07c22c7a159c61f218a37e415948d1804e04b403e47b39172106c6f887b32465232634a8b76918b149491848c3805a481a445c56d1115218601c8860918314d47bf48bf8a5e3c2245ec537138522e62e39238916f0b3485048b3858a430219cc33920cd22a609c924a914f14bc558445988b2490a44ec2a32441226e2e58e1e912f00fc8f84895807e2b12287c2db20f9030606091c28107143c041488b8a5a3b4a444c0e51d0922162968fc6871f3ad41c7487d8aee3eca43cc2a7038a0aa2439cffb0a2121be06585711ca639bc81b81eb0aa2058c72a47ab83b61eaa433c03b1fa9219601d80b721e5218e14f91f290c3173c4ff822490bb01241a9825090b3011c200848520ae0642429c5c91b21214616782d117f1213e2bd8f7084ef09dc4278db105160a245e0484f84ee2eec679828d19fd09de13b884f04e609d45e9484f84ee2f1413d8d2884ef09c413c827717952136427884d23de09c413c8cd2909f213c931827d050a33da427ccc319820a2c663484d84d209bc4d241ed94e61a5453840c78ade031c0b781ec906b090c1cd82a487b3090c6ed43cd86120f3200bc01707b222dc745886e87b3005c41a886f10a622fc1ec88bd0d2222da1ecc017106a230443788530a6a0f6488a868d0b62005c41a838710a50d5e88383572229211e8838ee7222920d6662883490770ddc79e4503832a1f0a010ce9b06b213fa008c3d9002200840c391a10a051dfe0cf877e906b005c44545b19dea) (ReplayFast.packedGroup 6 0x15f429a8fb9095e101438a87a90a8e140a467d0011ca62122465c6470ced19f62c38676863b19f418e42f98aea0be233ec67d0ff7274c75189d08cfb19f447988f7160a059c59b467d9c2648ec581431d937a0e1c0ca8b2115e22a14664900f0d863b34414882b0e321dd41b88375063a17a4737877d0b7e2bc40ee88cf11962c7c2ba86cd075618743f0874d0faa19f23b9c54507951dc60ee87fa82cf06542ba839703ba1af454183b1126e1dcc3c287870f12059c0b2831d0ee21dec7298e6f0fb21c641ba83ab200e39743668ddd0cfa015405786930c3a2a6a40dc81b0d9933de83882de99e70e1479a4ce1834207525adcb5b200d33662588bda99ab15d43d586972401334e1af8f1105c5085e7b48fc5042d3336178814a99930efc1d88b20998f0e6c1564cc38736092466146438c7a190a662c0e722cd330e04a82a49983472453d4ca591221d2444441df899a077a598cdf511112cbe1c3915e96272c4c5978ea31661153e07b81930b0214cc25784050a97152c2a742398d7a08e2474c8e9193f37dc01048e9a0da23a48b88504993716943528826904b14fc10e819f039d061e2bc8824803f007c00781c1030d321661f8341186d318e4268277007e4622320c045241105b6320816d12f912862509055029d302e6058ce898c319fc3564c5f8b42496260cc27518313176004801301e1308602a85e92099306670590b089430f742504c178586346260ac295182317dc7284c0d97760bf22c6c7030ec1162e2c5858d0ca5302e68b82c11a5d301e63f8c8d0582324a5fdc3db07ba127c00b4bf9853e43ba475c0b711d52f5605b82bc9783337468882c11a4512861ed84a1002d2eee330801721fd2e5e0ed81931d7e49525bdc57d1b312de669b8c330586347a264c019001a03c2250c4c909412d9e0b4853520850636007801f031906967e281a496c7380c86248eb807603c2428c8eb10a232141668c0691d731f464d8bfa858f23ac16342d38232005a164d2691d350b1e16382c905a63322164cc0d059230525b0c5f50c2d2d7e00c800d01d12d6e8ee872096ab06fc01e818684a300fc1284b51826204945fa4abd877e2af23d6c59d0f592d3e2758a12969701c44bf4b498af241aa1a8c01921150cf66a58ce516920cf419d8d7106a231c25a4cd4b19ca0cbc6a14b478342408256ecadd05060a246694add9a5209fc67042398762398411c8da0953717a47a748e38c2a238a540c57523c10b1e4758cd51a1e0b1c6104a4f8ada1aec1cb8f4893530e6c8d649998aea3de2413d115104e38aa457cdb9203d22861a79170913f227c0948131172d227e5d1812718711fae1c38381132d1f6e2e182871b211f3e13d8027235d1dae2bd8f608eaf0b1409288b30ed60c423aac6a11d411d061be91a2874b2f5c5e183a517991c7e0ee857523be3972389c5e90fd51c069178c9e8dcf08bc11882fc8dcb3a5c392871911811b6e0048fa2871b05a41c68ffe8db3456c72e464182e205a44de45e5a2c646622c7c58f112516663ec8a4e8b1f070463440d586f603520b6c16d1459124e1c8816d0d3631ba248c5d50ba63a6a1d3c00d01490d961cb89a885f31a5c76e881d0fb23e7215ac53715b9092e0cf821d0425090616e90290e0d08e63bd8784836309ec69841758976114c7cc8f6081ab0c6c69f40c38b9237b431c4031856a05d419680d5006206c411c873b0eba030c33984930621030e15a81b105f2030c5c3824104960aee2358b7e84831384125845f08d209045c1424ba14a186c5c440c3970e0ad40ba80d5018a0b941968031036208e439d875d0e861ba417c80c316d2163c19685c9150213845c48b85169a186c2cc9053214a2dfc209845f0a5241ca120c5d5246d06c606a8b5c82eb035412040d980ae36f206ac0c316d2035406c82bf0362172a06cc0d5056a030c5b48a8105ae2e1c15a80d501b20be4196824b068e0d545a98b8b17122dcc5c2867b0456186c2e2802f09c2179c15d8695113e1f843898e9902e90aee4508e0884970ad406a8a81049e036427084e50d460e9a06ac49104920ad417c80c316d208c427184e7049602f4011805b018a15742708555168e0352125c4910b96092412580d9056a0be40618b690462139427184e70a36147428f83650bca2dd414885ff00da16e415d80228bcb0a4c14e8b7b16962de45b185e7024243da1b2c4910b96090c1b245cb85a22e1a248c24b01b20be40618b6909ca138428d851d0b2217fc14886a301b20e9e5c28b750d5e2e2a0d8c5dd074d036606285550b9615742cb8491056a0be427085e50542438c15f8b8716a62e245bf85c70b3200bc23587f101b22a6c6f8816b09d60f945ac8999171606c420981c516e62dd487385f7175d179606285cb0b2e0ad417c80d487d3171c2cc40d993e6090c50040d5970e2ce45a98b8916fe0b4409580270b8e11ac2cc87f10fe637c437886fb07d2035406c800502d601e22e5c5d701862da42c882d70c160e9e12a800b231d0ad60618b6904ce0e9c13985e5056a0b5c2e542b58bca0e9c33782b48bcb0e9c1348b5d074e09d4138822705f203145a98b75170e2e245c2834706aa186c2f6859716e62e2c5bf867b0b8a13ac1e987cf0f2a0fa22e5d07f16710e9e1d38b648b33186c2358638874f0e9c2cc85f716ba0a045c24599874e))) (q (q (ReplayFast.packedGroup 6 0x32cc2f386731962186c08e85371fd207bc15f86370fda1f5c32880d509aa326c26280170aee067c8ae87f902c6085c1d783811c5d07be0778e84835b032c2d141878022061c1e291571951061e0088de909aa14dc7f4818711da04742bb819f22ba464c0c1817b1936324c7e2821118763dcc0908bfc830f00440c380071d4629a47438992830f06b40088de90a6e3fa42628ea3023a07640fd89cf030e26d20d6c01101ab0e7c1c08ca080230e0400881ad01a9004600881ef01aa08743998a668473297c8e38a6683df3a8c06ac011043a03547458a7e81ab0044730821d01aa060c2bb8eb90d1a0e040f78238856b191c33e41efa2ae07bc1e540d58702035211cc9531bba24aa06ac011043a455c2ba80d514c23bcc53441f1817227220f7ce8b0f0e1e2443787d903f646c482d853114ed004600881f103de08e41cb83e31c26299a11cc9b30a0226420f7c011043e07c475a8e1312a20e5c2bb85370772493c0ca85450e4a20ac3d283cf1cfe15442a1854d047207bc57d42398a6a0e5c5288e4715fe3a3457b41f180222c1c74389d483df032c7748163220e38ac1ef868d08de04c471d41ad877645247178ebf0795004600881ad03de48ec7438e8b14d107be10f923b03b30e5c0f783cb075e39440ec88e51d0e2404580886f019612b44038e0d23f107661cb81ef07960ebc7288537099e395c743839703de0f2c1d783d10aea15dc29b89011602391c9278af90e4a1c2c0398547095e2f6c09080a300ba07620f7c3970f0e1e248fa87d90e32254c43781fb03de1a3471584fd02c6411457c41ef872e26648d581631d82416c57c41ad9d4621244da41878196395206ac1db0aea0f2c75387870f12142472987d903de1ad2008c01103e2061c10680d51d32384c1c440d5802207c40c3820d043e08e4709895115f62b4440781ad01aa032c8fc83af0d1a39442638afe847300440f88187041a14dc5748971160e239415a8169071a07742b9868d10ea1e7c1b28de71651083623189d483e308e410681f105f20ecc35d8a591cf10ece56991a514c107c610681f10d2e228c1d98e1f1d5226321d9c9b50766264a11cc21f0c760e5c29a82f904721aec70985b11cf22b3449e868d075e032c7288e71159d08e656988e5129247d406582390e3e0ebc728868d1ce22b8a31dc21f1d4626d447289ab1216032c34b871e87c714d40ed919b07761a347c18e9087132ba453f91e311c90d96574897111ca2cd40d68df8856b2ba44b8880f1f3903560c380d51cf21e1c2a8925e83e307c44d5423990521e1c4d1418787160d92008c011030d08361c5839722d207c670f898a830f0e7c1c083c522ae352a06ac3cb1b420d92008c0110db6058c10f853708be15dc274839f1b260e048a2818701aa08e45e7880101423e9430a841307d635446a685c107c61e5469187f3061218ec38386471aa5061e29b8381073e451436d816308be15dc2748187041a08e45e7880101423e941338615082607c41f584fd1aa2353434685c107c626643ca88070e2e20a43f48389217a3e444da4239826204b44e5418787961e143c38e8323ea26647bd869715a500467158577056a1a0c6ce867f099e329c7ef868d20b614dc4279107043e4044008839f070245140c380d5138a20443c583d1025204c46268fa7179d061e1c0839f228a087c0c38d4b1f8a313410681291a4508361dc8238830f451410f84e1075e083410782090796374c62681870f0e44048fa8bcf024e2402704cfdf232e3822529c53514a527168fc86b50a622712498c4971261228e1e587850f0e1e246f28e8313321f647bd91ab1146383a4d1c3cb1ef645a2484c9091d0e254206ac909128e03544a8499b87760e2c4d18da113363afe0b187890a1238ac3ec8ec69d6f15d47258e5d14d13ad639989b2920324044a94e878aee14dc7434e9995a22bec8f18a669d0f3a1c90b4849a3ea21226eed1f507663772746c40514a53a1e92787889d0b1c1c54b8a819b5a399a17cc3970d2e0be40b4855113322a0440391aa9ce312b42634e6184423aea72bc185109d395638f84ad1c19394608c8661098a4172724d15d042d387e2ba81db07763a1c35d868d1c56058c72441ef8d1a3e0c0f7470da23a16d622b905b07d613340bd92128b47154438644a78b4616d42534e1187d61232707c99302d22982599ce150fbd2a860c0884e8473254c11c8948871b2c1c4ea8b3315422ba40ee85730719383634684c69b3347d46cc4e098822374a6fcc0cb098d37b67298e6f1cae40da6f3c06f20f1378e0bd81811f8937763c383ca83e3416c0f884fc91ef23dc2c4449b8a5612ac24d4dbd8a7e36f2598c8911df62cc2479c57911e536f626d8db99e5e16226d8c57d102d36be33084ba8afb15f47e54d9f85da35b26cdc54123a122be06588ae894f2eec1ee84a7002d36664148e80915f22bc0f54d8d8cd2453a6b0c501124534fe54289489a5306bc0969254920348ec4804d0f891a123c1f68ec882eb15e40ba44bb8976316a4e9c3b913a533fe08c8ff099932c1c7a089d4953708bc11682a489e340742784a838afe3cdc0cd8de293a705ac297837e8f53101425587a91ed926a60bf89a893a315e425e49699956316444d8cb4926f0b7c32082e285070a0c66848f78ab608421bfc37f12d123ce26790388a8f) (ReplayFast.packedGroup 6 0x1c340088ad70d4e1dc465a4795857e00440778c330ee7032406789568ee3004410e8a5b14e62064538470d8e1a1b2e15f8a811bd214fc7308fe90ce61b2a386c011043a088449380c90022296c53986970e3e298a365c0ef152d0c6e04a831b00221b2c4e043758c6a0dd2365c01103b62b6c53c895f1dca2c842bb80c90a7e236c46c82bf164615d434b80d50e56208c36586c922c21ae43198b170b620f4426784bd18561c3458e84af161d0c6e00889c100220c6c53a476f88de41920cbc0e5032d1db61e191d8842f29e449f41f189c207c204ac095042e004456c8f4b15b5085e10b876c8d3747748fb42178d36085a3b6c011164639d457a47259e962c5238bcf4b137d1b4e00889bf0d370f0c34d46b38b5624bc03b89548b5701cc0388a8a875305ac4574095812a05a60d38011073e05a418e818b15ae1a9c0b5838718dd05a600885770a6e05a410b8f4d15960d16542824ba49e20aa0b4c01115b62c8c1bd81690d2e405204ac095046b004408840958e16025438b421780222bcc7998ad8812b067c29f85ab046a02541d786b2812b08740cf853f23d6092c2ad85890cea19cc33686e7042e07ec1ce8095048a0aa417482de846b0c6c29f819f0b5624e410d821d002213842bb8de922ba131433984d506ca464c64d823511d2091c0b18217104e0ebc34691971c1240b44ce8377068a1c1456c434580220d143b6881d1db23ccc579431b8a7e067c2d5821d00222b6c59188d915ea01640ee831b0da60df434b83a90aee0ebc72447178022298c53a8f3314b51c2e00889ad134e3ccc4e046b380222b5c3698705163e1acc56c47058aea396a369c01115b62c84359c37d20811a6e2ba91248d27032c54643cb872e0f2a348c24305511a3e0ca83970ee5194e30b86768c772f1c08f8c448c6f191c7db46038d5e34c22d8c0ef0af6319a1a1c19105c90b4e1218878856b15bc2b98b12841b3c5c58941fba3d60b4c90640119d160e041a1801103f63aa453341ad856a3fa2008c381002207ec1a1820d0b6215bc49c81ad002207ec1a1820d043616c449c821d033e14fc4a8896703ba1b0c88d882916f625ac08c82110ab613142c441ad9d522bec3fb81ad12dd16c63998b02841b0e04008831d068607ec4e9820c87b7098460643439d4607ea198c52d0d2a13c20fdce8b07b60cc40fd8971043629fa198ce8b066207ec1a185b10436216c53445b187022ab44a9434386860cc20fdce8b07b614fc2d88a7f043a180c0658fe903f5180e198856f119e2c1a2d8c3db06621a542b7852d0c0629a475b871f1042031406480cb0f7e16c452b46038a7e08747f481fb1bda201c8d845b183f613b426786471ea90f6e1988cc906871a4442d89b48663004418e8331129e136c53c88f507b629f2198ce8b00220c741a18b1314fa032c008833102c607ac7298787247e2c12198c011063a08740cf833115ce032c2b9853f03a20e6c54f830b0ee22c12198d241066216c41c5832d002241044a7831d11ce136c58985730c0629747398a7a8c0714fc1108db8866300441988637065a1a9c301821d196918de34d86368c07004453e856f1e0e3b943dd8551103a3b7453f45b180220e2c2d89041063a471c19686a70c0608748f38b028c070e2c8208cc08b6316c4301838b065a0044353863b02e21a6c63c8cb50382355a31dc32d00222c4c065863b14ca297438f8a7a8c77004419686a7043a32d431bc697166d180e2d88011063a14b434d8f07211e335c3e080cb0dd63fcc4d745b187160cb400885790b62410418e84cf0a7e162410e8a5d14f61aec76c8817103a208c74187d90f161b4c35991510c9618044658a548b63004419883430ade3c1c77287bb0aa2207476e853f115a29fa1a1c53f1fd2087453e43318716004418e852d0ade05c434d876f06860c6411a832d03161a9c1cf83308b472cb4883454d87763cd21e5c3cb1bb247e22a3cfa51179151625691b68a13011c561450397f6417a1edc3db1e61086e10d8dbc8a0300b43d944c78a3e2312253c4ad0ff90f6e1ed84a6898300ac3ed4471826a219a237c34f22f5118e2b788be88b300b445c43e38b8622da1e8c53b15410f3e0238f008767130422c43898aaa43e21bac57108e108e62bf91ec83eb015c38241d9806a3f320c3c5350a05059e25587bc81ab15d43d54011802237a426d80d5030e00447458929124a20dc41c816704720e2206ac0111bd2136c1c08187002215dc06a819f22ba37a425485371fd2135426287f902c6060c0ec895112e2251c0ee892083b307644b28941071a25820ecc57512da14c40ec83b303ba1af41d8900d107a20fc4a289491a7e10142288e891e6a20a441584990d1e1a4c30286031ca61df43e487750c9a1f840fa837507550ece4a9893d071b0ee489341d9929a40344a140d580223aec0c38909030e004448081d901a90dd6286921d06e907666cc81d912150e2600388fe8473004400381871bd215dc26d892b1d121a3434b8eb9124507be8028df3024a2afa0c3c187023a00446f485770a6e3fa426a867303de327c11c83658aee14dc17282df05f302dc4e442398e0e03bc42841ef802237a433986750cda14dc7f48187023a07bc15f8cb1195e32cc31b861b0bce1fb43eb86510ca60be411c899b1f6a2b4217cc187002237a433a8caf0cda)) (q (ReplayFast.packedGroup 6 0x78c50c454b880a14c42c0819b0a95244e489903512212be64ef8ea313d12bde521801116352ba6539801113cd2b9e18e8a4695c7455c8614ad9a476247a567c1db03262b3a52acfaf1cc901860308dce93e315b44f8478794aa1e1a56ac39715592b4e0bc913895a314dc4554a678d2a299a0d7c52f02d606ba567c52f1df205ac7494a6594ca2572566cdd723ed2b1e78181630d960ddc8044ac394e200444f24abf802227724f0c94b0022244a48bc92700222432393ca6b0022278220ac9550022245a0d4c4dd0ada268c34a84f113661c9c0d4881710421f0c3df841486eb14fc2bb81830eaa0dd242fc57f10bd2aae0cc8a4c95530e1c4df4aa1950a26b21bdc37b12f92a7e297816b1d263a5a54ec1db14c5267629f899c94ff30d45f5812b1a7929f65d18c99050e31f253dcc9517fe04ac5d34a778d863c2a3b9c773164529a64af8a5f94be249a3b9c77314e5299e8878aa6834b3da40d244c38326076c2614a659e96257a3cfc3bb0f3d1a3e1cb8e4f0d1d037e22b80df11e521ce4398af494c30d14531479b8ad61e6a52fc3c11295297635d91531d7929661dc8fd294af2aa44c34a559cde40ca4f8c571162513c629686950ada13c24eac01107623cec3ec900b249e29224e9d1a51449273e00889871d4626224e6c129025e2e324e5c12d17dd27161c287ea936b0c7451649b38ada3ff24d7c9891fa626124d5c4b11471269e25284a30a2a155c2c449a38ada1a542968ef6933714b439349998826185a4c5c9251315264e2ce8992932b017c72149938b4e1922259c49709652636008892e931735ec5ed841f1ae525b64c5896d1319264601f825690130b0c61541a3834620224c5c98b17e1263662281231a5d262e60d8129185525c6006832292db04bc0908c5292d702dc767496786f601e24b2c2db01663e7a467c8cf16dd25865fb8c2909d630ca490c27104ea3542465c8cb178e306c0968d2e90cf24844338cf492a719fc8b148a3914634c4691828f178d21be4378cd1178e0a1c6984941909e25045e348c5958e369231dc8c50c75254662a82c5188525360a09048928f382c3714945816e0b547fc49438b8e119431c494191da34ba3ffc05d0ffd227644e90eb0be924b60a08cb081d30afc074492b8ab6267a490c86712423342468c05511a105b60b689a69253156c7e4448388ea120a3d8c7b116e909b64968073132909ae135926119f109ae135826d248a3372135cbb304d62f3a492c9251aea10845ec49258832106c5ee4923880e4862490c26d178d18ee31d8c1a9217055436f48ed824e31120e3c1c70372149a3b5cdf70ed637d2465c8ed11951eae3d58a2e8b3f1b148c3859f0d120d7c639490986461a2a483c95d127e397c48149019efa086247fcdf1113523d630e85bd104d23b6098812b185523a634286c491c730fc6258335186d213e4278bdb02522e6a46dc03f21e92346013807c919f00c45a248cb972604bc5ed48c5918a2e4c0908b9a918b04940958bf0917f09d45de48b997162dfc2758b52916f1d3c90d48ad9bfe1b8a451c8a317ba0a246a848a3851a0a2c5e74875859e360a21ec05f0076050c21e486f90de2ecc1468cea90df0a0413f8bdc90cf2aac13f82691779216e0e28cb090a74144112485188260ff241ec41f1079213e098812518a521260a28cb081e703cc40d47e58876123207dc053024e03ea1f2c5e90c0e1f8c3f28e030f22097400083e48fe3017c14990dc8b9309a416785c921961fb43f88e030e7a42d40008852907f170c2f489ff0fc61f94701873b04ba00046c8483d805a17044e1904b217910f687580a5087a390a41cc03b0286436a41bc46510c1209e2f486070fa6487240dc12506211bee01386fb0de6206c06840d3815a048c06940d78066035c1f2481b800a2342069c41908ce170406948198bb63b12408c90f12ea01cc4f847b38f662612407c4eb120d1ff67018dfa8fef170485e47f3807646023f0c7e10fd30ec41dc8a248fc328641df8a308fb7240c4db8075132d1f260b188bc8d1f0edc34747bd9ebe27da3ddcf5f14791ece4c48f5f130d1eae34a8a2c8f3f0ed449247958ae231223b9c3c107762bca316c62d0d891c9e35d87268e1b0664531470b802215cc2ba8b148e13066453946d3870a29320f9c56f139a1f043dd872b103a07cc2a88ffc8d9714fc19744bd80222c8c38f8af486eb441c29b857723210cbe0cf8f22863746a4658424199262ff41668c7e82d300ec7c780e8812b05a404a42178b422a72099c53b1b5a49a48ed40ef8e1204ca04ac31b012a03bc385417199da0cbc6a340ef8da629e4008817101de2b5c353879481df0afc0b880ef0ee21b4c0088a810d961c3460785871856085c56c8ad506ea035210bc011046e335458a8a931e2e12c458d88e3161905c636981db0022090456b86a702e2085c772894e82e30afc00880c918662d7c83d8c79097a2b640b88b1e897b3b8406a4241899e1b4c29f8fe90af20afc54083d10e1a09042d880e9016e329c88a84851995090606480111686303c615877304822b6411b8a928483090458d84af161a18541f59264848312f4229866f0cca090443c82e909451dce0ed857f0aea1aec06a87210e561f2c411881a8e1b076c0088da912b91b4e00886d3134d1c2e04a870d0e151dc600887728e1b) (ReplayFast.packedGroup 6 0xafc8704d95857e43b2099c2bf0265364e15f8f968b3f0afc2cf4197832e0442540c2bf15010b4e16981108d231a4408846378c6e04421b2c365022106b60d6811083ff07fc08848f391e6044249bc9370221364615f8f8a84a30afc12844c9857e1322652cca50221317615f8c5c97f30afc5fc4d75857e399a6b0c2bf1ff111c615f847096bf0afc5af4d3f857e463a1ecc3d90221217615f885c90cb0afc4324ac99592044242bc8570221224644881109a7b0afc7144d29857e365268fc2bf1b59343e15f91fe911322240884cf7857e4092675c2bf22ed03b615f80ec98c7318c0884ce1857e450266bc2bf21c5335615f90ee99a743240884cc9857e3f52129c2bf04a5330615f9026997b0afc7204c9b857e37ba625c2bf1bd50b6e16d8110848b0914088424d849a044212cc2bf04b10b5616a811085b30b6408840e781ce044216bc2d702210ae615c8110856f0adc08842438486044212ac2bf04a918fe31f81108c8f191c0884649857e1922078c2bf01e10af615f82bc85cb0b9408842e185c20442123c247022119163228110849f093c08842dd85ba044206dc0db02210386070811081cb03940884017802e044252fc32d02c925868b582fc8117067c1cd89a903a2022c0bc8b43116f492401147c782f2008a160cb6916de0b045ae46038c06408c6258d530d5e360a301d0230c06348a071c0e308991db670188b689d744dc4b082d118ee35dc2758d888e3735f467482cf1a5d1ade86c823e8b6332c463f82cf192515261e18a5e82cb45640ed81930a6a15fc1c383c30eda200c38d8dd12086152436086bf100a05943e386b50d6e16fc0414017802e16c2089c0170225069600b81a49933005c8344901802e240264ac0171bc50f2600b83c88c87005c3214ac9802e2b22641c0171ef931f600b920298e7005c8914c63802e44f2367c0170d9d2fee00b9090889b005c2264ba3802e3baa55cc0171dd929de00b8dc88b73005c2dc4023802e008a3bccf7b0ef22e8a503c56f1335280e7af8a368adb15b47f7487599d621d46984a0195d218d4436ca6d0022278a435c12f21451b2617481488d4b0044436418d8022221a00fc6c9045a08c416f86a5003e063429b857714011a96435822d04661a946344a018ce61622364c86b0d92025443846c9845a08c416f86330466224c3468011110e220c3648e8093fb08c4116918d2052044216fc2df199604424fdc559209d276600b82311fed1ee68448ab9248e09522f5c7b91191005e00b84c50bd50b2e16582e385c60442383c3c515c632522f5c66117f50f0609b80b31f2e3fe41b042358d2a403a088c23502210ec61e08a771f11044608885eb076227f22f5ca070e0e3f4c2f549779f361f122f5ca0318c627644bb8111043a17ac29884130aee067c8ae87070a6e004449c8a0714021fe42b8818314ba27ea4bbc97718e52766088801113b125de4bb85370aee1c1c0888c7984963a024bbc111002225da639c1110022281a633c0b712d9318e08880111d3e27f2501c1110022280a625c2c51a32347c3578d10916310b421c85269133004451d486b9162004443548699132004443441f5816207d2610c53b18411d4654b8751199530d66f78020859336b41644c218302472a40ac195102925260b188f09227066c7b283851d5d2436489890c927b252449e4c0f812a23f2606d06d180a0b925ffc8931c3a0cfa1ebcdf509120b6c1eb4bf7811e45e2045c08b19c1297e7bd882b0fb21c643ba8a5e97e30d8c0ad835c8e63133470841af83261cc438c81ae97df20048c041d78aea075a5d0cf191fb23d924b8c5150a4607524a4cd6112910c964b883248dcb1b940b18e2b0d1a2ada597c01b001e08b4118918d01d6191c16f4a7d94fa2cbc5d0828d190514161a9850497d728547af8a168f7b1ef44fc4327802a0c9a5d5c6bb0d2a450c8054b2f94fa0a0413f8baa9583339419a8d428e5f0b4469745b185ca0b8c1278e3c874f00541d3457b82d61cbc3988e530e3234a21e8cac10a8213342bd83eb09fa0f442458ca710ae16c22b0cf3312bd02ae89f8b43079208642b080aa962f33dc1724aa19d062a8252fca5f04b62e8a3bec3611c420d7a1a1cdf706851b56782831c83af1af436a88291ca61df473781d694bf065459748ad8aea2c5a198c53b06611e7e3cf8a5e8da70e04369483f84e622b221ec29708790f76137883e87a30f741e84ba3870e3d6a529c38122dd259609c8964907b0a3441e499d8b7a42f21f4c2d107d1236e10e899c90330a4c46d47f3826a1fca1eac4851031020e1ea808291df0e0452945b5a36a343a271c12d11dd0e26271838887a30f442da4b3184f630820ffc1ff16612e361338c629687046400b8fc4966f40a48c78a9683af1aec0ee81d71c9631241d583190d1a18cc1578cd286d70dac76549e993d2004453a4b3580222892364ce630d912cb659180111495230674a88c0956f2adc72e4b29830606d62bd81b496370f842558cbc8f531ea43d04b178d7a07743e54b05960a204403a897e8e4b1c94536479b8a561e6a583c52b00ea1e6a582c1a700e22042581c6bb0d86288a3c4c78922a105b6274801102d605b2580cedb13bd258e7b787af105a3dea198c1bf12c50cbe19889a31cf6058c1bb832f13c52bfe5248ea914411e1e3c3915095f7))))) (q (q (q (ReplayFast.packedGroup 6 0x3cd425e437f882a27844a7837f002207744ae8dbb12050dfe48c88bb12390b4e2918515073626a43e38fba83ab131433080a7134e128c22d862f0ac6155c252840d0a4214547c282d3043a07544f08ae3078a24f41f185611229075e0eb8bdb172227345cc41d584620af457183c503aa0dfc07589c9001a1a9c484437f83ae2f6c5c88b9c85a7131433080a7134e128c22d862f0aca155c252840d081e148c28a8f85224208c41118219075e0b9c1cf8a53057a0a940ea8df7229a091401182d316a2075c5e242d394a60e7c20a8c0f13c214cc169816303164454346837f0942257c799893e85a7367427f86831c5a23846b241e1873e0ab2093c127024a32420ebc493139505d65e79145024e31320b0cdd905ae194a08ccbdf178e0b3c5d94117951612c454640a7822e029c08680bd1a7e2a5c3a88767008e3c6a08bc2b9014e0464174810d0cc213141188161022e0754206860b0cba17fc2ab851703ae162208bc11902c2029c17482ed021a045c33085a103c205d457184c505a637a424f87071972322464084b9097646ec1548f511976370c1ee8419196d12ee30a82a310262e9c65b81310836105225cc2a5054e376c30a8efc893f0e6c66182a70cde2c5a169c223106a0b4c6cd839b198606fc8c98dda82eb168432390c7097205d4111849d8d3e495a0f0cae3098a0784323867707060a8c1f1809517ae34ac6b4813112290f8e0088bd71a5635a4098890c87070cf404a8d4b0702282a0f0cae319522b8c11188790cde0b941b28b17008e499c353800d0646163c04a91351425075e43c822283ab2b242dc86110ced05860538119021a02f433084c502c2075433b82e503ae0e841118de9218e499c6ed41d7898a0b9433b853f03ae160c0f08c5b097236cc206921483c30b944e49075162e363c83b800d097e317c92d8dcd06c1075e262853f1fd2162483a8d8f0aae3c320eac161014e046417482ed021a03d432387f50cde2b8c26281d503ae07843ef81c519e10afe6de8a2c84db247448f856d129d07860f089ed13f21fbc4eb41e180222a34823892e83af21346a5838115262a544f781d7151107561d0884d0fd6337c6128d5d1a4a356c1f1812f1c6d058608c8ae3014e0ba4176810d022e03d433084c5073a058433b8b8d012a27ac4f6877713ad058605e84c50cde0b940ea81610a7a12e4491416185ca0e7430b840d02c212ec07541d58cde0b94262839d0c1e174c2ea913117fe05844ec81e10a7e06740ea8b170b0636ca0f0c39d071e337c67d8bd11abe356c6ac826d106d0586172803b067a09ac04a89ea814f046417482ed021a045c05e8661098a37646ff8677057e0b544e8849d093e155c2ae856503c22b8c053839d24121d2432a8049220e12fc35386b907022b5c5f48d0b1b1620fc69c40a785aa02f4118824d13b2029c28c819d04461622053c0a70a2e17cc33f86871eb2162463e8161207e44ca053c5271ba6161429e853f1f26029c1d086b914f60dcc3f583831205078633084c5021a0bb408c80bd1bfe19dc15f82d513a20784150876b15c6309c6b48d6715c6237c5eb46b9984a2f4446e8d5a893b02f46ff82d513a208c428a85230a36101c24e8b610ed6090c122829f05422b8c35c8de906e625c453d890713691ae6571851b01ea160c4aa8a531f762fec2b386b9184e35a46b3846711ca3e344364955994630945e888dd91be356215fc4c50cc202f46ff86771bb2046417482ed021a045c15f8cd70b4e0ecc38e8617053e2b8c4a280bd1bfe27443b58d7522fe23742c1837314f625546b348dd817a37fc687823111ba37ec5fd89d919c2057e0af835e9bff34fc16b4dfb8092013483784eb1196253a6ecc5dd1bb137e60598065004537ce02a87450dc52d464e68b5117b527365a889cc9bdf3aa44f449e7802227a44f38a4f158637ae29b857718f1333e00889e7044225cc52789e897eb0bc40a64a55817a34fa47cc05711f101860308a550145018602d80608bf317e491447178e2e2702362c6890d89255e20980a692ab253c4aa83e112ad2f2e13e8bca972304a40918b908927049c24949cb97ea04c44e5428795ba37ac1438cce9bdb09fc4304deb851a2b72601cc971806048461e4de794de3a745354de3802223f26eece010bb619226ebc17b0045307e008898895bf136456f4acb82c2008a4cfca0900222b2a249cb5117ea047c60f42119482260c2498a10832f0424108821f032d1286518897d201e2862108cdd7043e3fa428c810909a6087c7598efb0af208443328df5133d0376269814d01ba12826ebc4d3045a04246f38ddd1bc603746eb4de389a604246f14de7808a00fc0a54de3843e05326eecdc904aa37662eb86769baf087c250c1a30941373e2ff85b89b93177412a86469b7b28bc2b68a309a2734ac61382c31a2536b61a983471b3936962e0841f1661336e391864892c303d43f742bf857e25825eac2bf17a91ee615f87b8842f0afc10b43c1857e0f0261ac2bf19b52cde15f8b36981b0afc61a4111981a0442164c2bf05911d4615f875087af0f5c0884b2f965e0442662ccc502212c5e58b8110906b20d4088477d8efa04421a1c3430221264e15f89929b430afc7d841d783ae04420b4c2bf02d106de15f81b681bf037c08848eb857e23aa5dcc2bf177125ae15f896a9b33) (q (ReplayFast.packedGroup 6 0x94a11bc011046e094e75189f8846f0c141c983a11a45062e0b68095031625e44f583990746282c1828d22831702540b68253093e0e3c1d1818b19ba1a3435382371d6625d44f789d707960eec4fc449f812a05b4129838f0746337411b897513ee27bc48785990f1105b6129864702da0b920c5c33f1126062c0ad906282db094c1d1838f093e0f7c25b83eb03161a9c19f816d142a222c509416d8d4e062c008831d15ae05b225bc2531112025425b84bb102223f403b84148977094c4448b05096f094c44480a907460e3c5e7449f84a6222424f80a907460e3c267845f012a353c66e8d4d179e173c25b881108362d2a24fc3a3071e094c444845f0826127c88386db1eba33746918d4d1bda2f3a24fc3a3071e062c353833f012a355c6a68b4f18d9094e2bc84cf0e92094c3238ca5091a122432091a70aba445424f853d0925127e0c583a3071e127a129c749186a094c24644b9874227145e044a18d661f6a24fc0a91a9a2f3c6ab880f18d9124e22384431eba14843ff440d962612c458543e3962a12c4586416d87460e3c0b643b7981232fc0978c9c82db31bc19f816d14150ec602d89d8874f300c1d38bed025e30e21d3c129244d0dfe44f8c97187a04945d442a79b6a0e9c281426d8bd63dea135c493146909165f58a1283f3091417241d592f2088448841619ebe20ec59540a7898a19840539121094a128c4d38f850a2a148c20785570aca18bc22d8161129a075400881f90216086410e80a3075e0af4054824510020b94319896d04d907e60ea801102c2131433080a70946116c2ab84a5081e3e144d39121054e0dfc0fc89e910da279488f89dc83f30dfc33080a7224213144d38f85094a103c251855708b605840ea82a7089e100c135822107620044347897f131207e44c243b180221a3c4c0426b8cc2029c7c29121098a269c252840f0946155c22d816103aa0a9c1bf89f100222534037844f08060ec447283bb04d6078c50e43b180220ec451c8a35223e286a1d8c0110762247c52484b10a620f847b388c8876325b40fc894e86ff029c89086611f0a058426289a7094a103c251855708b607541538529002228f451b846d06fe088448e84b11ae50dfe574801106fd0a9e0088231066222f45d182a715d20dfe3478986854f004415389810d1e21b2153c0110ae20b4c153868f12fd0a9e00882d30a621a3c4c48a5d12f107560b084c50cc2029c4d384a3089e155c25284030a2a3e1489081d5145228c45138a2f054e277c0fc8a2d066222ac4be41f98a621aec2bf857109ba23243db8e830f961f0c0fc8f7a854f131433084a30aae12942078515134e4484085821d0146128440087aa83ab198426280a7134e3e14251845b02c2253431785650aae129420785230a2a448438581d50216086410e80a305ce0af4054824510020b9418e86330cde0a9c1bb837f161a2c5440a89be86ff25b45d5895e83ab131433080a703aa2ba47c284a3134e116c0b0894d094a103c890823114c6077404a896d122e08844c78e8f076229c20eac661014e3e1426284a3089e1c2c2c081db06fe2c8c3b98af31f123bc436181d487632e8c45e437f814e44847a58b0f0a62076c33080a71f0a131438589a70946116c0b0894d00de448457a896d12be08844e08193153e063c3e48b2084d71aec2c08f7b1b5607568de882882c319840538f85098a129425189a702c2087c110814b2242103c22d81d506fe2c04157826b1382263c0ed83b1135909ae33080a71f0a131425285150946155c4d38161043e08840a59121081e116c0ea837f160212541cc826b1bce2ba42138eef13690dfe008839505a60dfc4bf8989130e14c430286bb0a990dfe008872d14723ac451242d380220dfa0eac221043e075400882d306ff279c4b942d3802208c4347898112fe26244c385710a6246fc52e882912f23704464837f130907560ea8b0104620b4c4f48ae9131e3d347778a5b063a0dfe5d1887c85a72c040ed826b138236a44df426b8e16031429a8b97063a252443e41d586ee07545188a2f13de277c2a4897c83ab07541c3898e83ab0e1c38b4161898a198405389a70946116c2ab84a5081e3e14890823103aa05841bb838507020dfc4978a8b151a045c2988bdb00e6265c10e8fbb097229340b190fb1522076c849416183aa131433080a7134e128c22d862f0aca129420685231f0a448416983b70432087417382bd074205841358175125d0ede1bf83e3076e24bc54a8a93151a29340658b5b15110f8e20a872716122c3c58680cb16b62baa1dbc3b70e4a23921dbc3e312be257435d86050a6229a479a437f922a28a451383e313dd0b4e0ea84c50cc2029c7c2912100220b4c1db87bd06fe124c24f83e380ea3362169c011098a198405384a308b6155c25285151f0a0b4c1f183b7875e394400883b71bde277225cc5231f7630846eb43e383aa1314053912103ae0dfe20a890f123e247429886050d763cd2169c01113922bfa0eac4c50cc2029c4d384a308b618bc2b284a5081e148c7c291210462075415e824305a6088c10c83af05ce1a4415286010cde0ddc1728365018a0dfc1f180110f662bfc249807317b612c424fc7bb11c9124e5018a3887c726d41f187ab09410f8e38583e3161e266c58643e38a560f8c5798b231d9a26fa1f1c0590d2a) (ReplayFast.packedGroup 6 0x10c45283a11bb502ae29e80831272047426786470352062c59780ab10ae13f410784550d3e31ca055c083127206a40c58647198a037c08e8b2f190614f408a84cf04021824334821901560e844e281df086205d20efc93903be0e8429e811d0af209ac29384751c6a1e64222835f21063d72055cda3060602ac0c4832b0f321df2135c20903be372a10cc7e503ad080604189390352062c3238cc501be04745978c83022a133c33e820112520b8c17782188403191c33e865f010624e40d4818b198a037c08e8b2f190614f408a8579099e09ac1d081df09260fb45dd8201116205d2100c5210f321a1c100835f03ca184a135c08312722712107c4e10e620fac24941e1801e00344bb41df874227145b541a981be191c08a853d0826020c49c811d099e18545fb8b2f01ce077c0118da304ce0bd4177820e822b020c49c81a90c8e07841338115082618540ef82f705e2083e16f824304170e7c5298d531a22354447a8cf88403110c23a8dca822b020c08e81a90c8e0784597820f040e082c26783890b0a020c49c811d0c8e039c7d3811505ee19a41558691073d0456041811514a224e408e864701ce3e9c26786770402182c40640e781ce07e2100c083022a294432384cf0cee1844305811d165e037c49c845f1686080416f82e905720a942dc83770d0e19fc1cf8d9d18fa058c1358bdb06d61f8418e82cd095e3dd457b436b97ca2f245f38bbf0b922ed2135c08312720dac00887e104d601cc3d9436b810624e44da82cd00e625f44e089bf0ade0daa166cf75093d080614a82fd05aa232a0f0c1a90c8e133c041893903c20e844e28bcf1a4604c48a241e19f362b120d4c083127204742bc84cf035233240f08ac504020b3481480bd057a08c42d385af0c4e16d2166c11d19920b341d2c11d0942004458242cd97262ecc1668bc68403326c6e4848c83c304740d48cc903c21d4452a902883c3047404181a91992083c49c84cf1196206415081e1017a0bc46ff867c83c304746649173059506a626781ad0106081c10782010352003c08e800b07a2092432184e50c7a24e42679029181611c46c984870d8a1a0463483c103c2267c33183a505fa04c414c8a531a450f460418207041e08040d4800f001624e408e84cf0316092431e864309ca06b459b84870d8a1a041e041ad808a06b2124c2cb1ac20b7a0d4c1a9010624e400783d1031612e4022824887a316a42ce83da84931eb42d4859d04920e843dc4249849240a2100c2010106081c00581a907a20fbc6fa8b3687a308042bc84cf1896122a100c579099e011c3fa8c4b091106b601f88ca8353020c49c85790a6e06a472b8c0507ee2004836818b23aa07820d4c4e1023a15e466481a9035a40a46ba8765059506b62708c4b0acd06a608e8cc9099e020c49c85790ac6122c1f58fa7119504ce6539062810706b40418f47023a06a405383d1099e029c7a384530cba15e41008f61091640a46fa8133093a27f4321420188a6133c7a380a704023e142bc8cc908e2011c0228489181619bc4924201899e114c32e85790cb219946d9848f05be2ee42f18df5026612742dc41ad81063d1c393808308a6133c7a181ad01063d1c24f82010aa62c3a0d6c083023a029c7a3864705be2cbc0d681a887a3191c59782df035b15e422988f301ce133c1eb84e10c8e36cc2f1853f1b5e3f0c3308523022606b40bd8b6105420a7c7dd420180220f3451c41a98cc2088c863406188a615e4030416f8d7615fc29981a8818f0cb404a408382de031c041811d07a2080400888728403004434686970d2a2b6c590925704010f460b780c71e96020a0b7c0c70022047426784b70a7e3fa4537888f012a05bc53883d11652495c0c187270d1a1a7c88384af080a2eec1ef84230c0206b40648c2b090a19f2211c531084505be25b89e9018e00445378083012a223429f857508be05bc1b5c6bb1366266c40b86011d062c940d6416f8d2a14b427484dd0d7615d40648a07136607cc38289a3102e208440e816302de0ddc74187bf1f2213b4327864d0b820dac49a867909be0c647a944b7818e0044041811d0402263c00883cba1a6298a100c4cf063a088c6f440c781062be406380f7010608047558de50e6e1e144188e81247e2892100c0c701ee020c2a98a30818f031c0cdca4500222c72063c3c30336020c7bd882f0e6a3cdc5158e6d143d020e57b8ae90796047424f8b2d1df6088c0cd849f01ee047422f87ef0786200c6e88f8d04021e1440287210f6e15442a186bf0d821cdc41886d70c96193c25b8a2f11aa234c1e88b1f0a5a22140638239080612ec5498ba1070a244c34c89350106055479444bb813e3f6a25bc011220a475c18489f70c8e077a24fca3700222c321e5cae9072703dc257854a871f29042578a3480db01b40114237802215e44c483931df6391c52482371baa274c6674237846e00444c4838f13f10e4e008898913f215e451c83930a6e109a1c9c011046e27e44c48a3900ee18145ee80111492292c4fc8a3913121a5403b925b17c508de0088a4b046e26221c7c011123e01c41cb83a1179d094e11b80110af23acc6ea838f04a6293c4fa425380220c145278a3500ee2f1a11bc18b046e094c1c980112476289472789e9071e02a448f830b15aa348c6cb8a48871f065c44442538022))) (q (q (ReplayFast.packedGroup 6 0x7040c0821d0b0e038c06f853f00c20044005911502de276c0b691bf0cde0644416900308961ebc0b4416f8d2e0e2c6ab416d81ba0874071811d01be0184008800b13b60eec8df882d10621ebc3c591d713d62c5c6fb8d9b097605a650884031fd904ce071811d00c2037c2b886bb01ba004488f83b52236449c72d882914261a347378e2b222a40cc624818102f618cc0938de9043a2d5472689db12c2213a093c00b09aa37dc58b40e380c2037c06e853f034e004407181d51222001c26d8e6113b61624509819f0ab604560b083af1ec5038e2b886970716449c4d18e7b075e0ed40718e6113c1038e4a7877f1585037e00880e281bb004406e80df01c728548e38a2281bf01842b880df01ba0044529853514ba0ee46f5824481bf03740308011130e0e344bc40dd8022037407180df1d6625cc00883bb07ea25ea06fc3b901be0374071801111fa002c03081151ef620a44188e6f0f16475c11e83650c661e5208ac01111fa241418487671835039e29b85770016136c33984d5193e0b7c1b282f9152d038e91d80df8022295a06ec3b900c2004406e8ae7130a0e047bd86bb0a6a06543bc882910563cd412d8e6f0fb21c643ba8601206647e41b8868d06321df40b181b300de09ec34889f481bb004452c83811c650186008800b00c22c4c51e89f101ba293c4c040dd802228f434a853f065d020e2d2822d0b661924665406180c213546f48011001628f404189810442087448c89e3077646fc8aa8831141e1e2c92b91d713e60e6c7ee40838022002c6f58a3c80c314dc2bb8011001628f451980611bd2131426d8a3b1232101404188ef1301020e003886d002228cc298819f22ba1fe40c18a0f071640641da8a1c80c300440058a330a6228f4030821d13c60eec8df91551056283c3ec8ed124ad0186008800b0a6e15dc63c89808017037c041800b122a002c06f89e10016037c2bc806101ba038c734894f0a6e0d12071c0df0106002c4ae40df8106038c03080dd01be234c51783c3070e2d9c0b240e380c2037c06e857901061aec7a58e7d15a21eaa06fc0dd010601840d380df136a14dc2bc8eb30106298403040df81ba018429a85790afe020c26e80df145e29cc0b58dd50216127c57b8405070e06540c384ef0e2a1edc0d9841f08c5037e06e85790106018406f8dd50796277a06fce6902de289a06ecb2d010601840d3800b0af20374518895f03fe2244444821f13d2064c5c78adb04862a541cc8ec3136a14dc1f58427161d0376041800b12be01841c38083146215d40308535034e037c4f488f1098603740b1880b1369037e0418061034e3c3c0cb89b502d6299c0f98633018a2a5a06ec579010628c403081a7098626d429b924f103a397457a408380c2020c34789e68107020c03081a701be08dc0088887043e037206fc061072e037c4d089e681bf018429a80830022069c2bc8dd51e1e042c06f849f15ce2bdc20284dd10be288a06fc0831e1e087c0308011034e094c527887f01bb042406e4083802201840058ad91239018603080110016020c47380ab923a3a8c48f4083939e018600584cf00c224e448189c1137e215410f8f0f032e25f47f489bd012a146434a84f113461c140b18377075e440c10980e312510186030898f137e27047a5897c80c3002c473891714ca2452005c4cf001637a40418939015601844de89bf13821aec4d98aa1102d0186055800b1df6133c6f48083127226d4030849f144e39a458740619bd226d477d811d00e632b45d284af00c228ac57b8e69163902ae008800b1df6133c6f480831272037c073898912f60ed405540e7802232b4528838f0022293c56a8a2481bf004452b8b2c815700444d7400b81ce02ac0058115010624e408e84cf12da0b544a080df065a3e94093813302523344632834106760cd469b8d231bc23482099cce918ea0d0419d83351b02353c6f08d44824f30fc4718c85186e0cec62b8de11899037e04189390016037c08e84cf022a2504051805100be049c13380ab01ce25b416a864708be05a40b68c41187e04cc62a416d825235f46748d0304761ce43a18e030dd2425c85b416980a2017c323845f19a234cc67a813384761ce43a18e030dd2425c12e4127823a049a073c0ab0c8e002c08a80831272047426782df01ce090c093c0a9074a213c5e340e78156191c08a80831272133c0b6812701ce213c4768bc681cf133c08a80ab0c8e020c49c816d024e037c08e826705be0b2c005806101460a4c150829d1f4a0bec10480e70416025435384af0421049e13382df1a5e314c6be8d17109e187414982a11a061c4c6bd40e9824e313a073c4e10af2005436d81331c46441a06fc083127202ac3238cc501ce05b2055c00b022a020c49c84cf023a25b40b48940801715e4267853d0156037c074800b001e003485481a90f8a11dc01f8b3681d3037c055853d022a020c49c811d099e077c31e866501d2115c0f38c6705fe36fc24284470886489414982970a362f042438a53230e1b141ae40e9823a03a44b641df81be02ac08a808312720474267867d0ea2196c0ef82bd0491077e08e857908ae079c2478489223a02dc64d9085031634a42cf829d128106a600581e083172da40bacb6f058a2e1a06fc0ab022a020c49c8579099e18540c586150cde047410c8cd50ea2) (ReplayFast.packedGroup 6 0x97686a80a084271dc41094253945e1eac5148a3113e245b2089c1130a05093e0228da0848b1e7c8688a6884771d0411bc35b0351086658880f714d9084e48a80cd1451078e005876683c336546cc8b92822f045c497417b86ba06a2054c0a909422f6a0bacd2d178e34c44618cf481b318ac31082de81af378c48140af80b6008a044c1e30d863e048b2406d908a0044419404980da012427085e309ca1a8a036c4e1009201b4057829f193601342f18ab506a602244678401045a13945dd8244815f012403684e11f26146c28980af19360a74265844a815f01242f184e11f2608b42728bbb0c6d022616a82d70b2d01b67e08b75011213845c58b73066606a4121806c8113012402684e11f2608b42738513193602240c580d916ea2dcc5a2847b016e008c5fb8295175d02260248d1f06be326c02684e11f26139c28d8513080211e411b8b690b221834225809f031101265b7821301120d4c5ba804905160a241388b8516ca0a6c59c404984260124121808906b213840bd84130432084c0448353009202bc5ba863300220f1c5bf8b7d0b8e05d4171825d168a035c05682ed169905d65ac82d502ea061c5b48757169905d659c89a516b102be024817516d202bc16d8b8682eb012416b8b86815f084c044835316ea08b4109808906a60d64024824302ea0abc17184130a36144c5b780af0ce6110a057c22d0ba2305414d8b7f168a2ce45c48b4d006602bc14490bf21d2270a0bac17516ea0e045b7833909c205ee87d8b8a82eb0abc17185d102ea10fc5b78b75168a2d945c48b8304e221aa0bacb6f168a2d9459c8b89015e09cc159406d87020e1487d404980da022402481e101b22d12024c51d0a26084c04483530092146c221844900da08dc5b4834d052608ec06c828f0b2103662e58b6e8093022402485d70c2a0952036c08900920864116851b0a2603640c5914d016e0aec09c814300da1124099c29519a9036604482190a36144c06c8449088626940a1914d15f90366044861503c102265b78213049e0d541a7832d082608b4273817b04a62da413589b101b205d40448133087e2d4c5bf8b4d170e2e0c01b85c71166119455187528267036411689b102ea2d4c5bf8b8516ea2dcc5a68b87006e16f414588b30c3a04cc3a9874f16ca1c3c3ad8819061e069c008921081b308b44d8822905b6143c66b829316a62dfc5c28b73169a2d9401b83d302aa02c406c836c84a7094c109428f8cce17fa0bdc21302f6094e14788ce82f7084c12785130a36111422480310bc208b45a28253031636542e8817b2499094e0188b450bc208b416d8252849f093c5c542c7845202c445980531565093e5b78b7f04d6104c5a988b9113600dc3c787970e9e1bd412782bb028a2d6215dc22d09ce146c28984450886335c044424f845a138428d8513129e093c2228b83136204a45a6424f89c2253c147804504260864209851f049e062c6d083070a1e199c5a689c31f7a0bfc40c8b38849f2da4109822d0a36144c16d824f170e22cc1298b4d13621122147c21918d502260448c6284d7233c109425d85762d12109c51b0a26084c32a84d50885084e289851b0892175c27284e10d522ac428f825d1b8a138445c87b104250976289851b08920a7c1ce42538cd60916304855e847b08dc5b4423b96822cfc1b38b3c846f2d141618b6e843313342ae851b0aaa144c244848b088a110c66b82da84271fec4de421185863452107c1f117e2056c44981a882bf345c4048d2e817702ec5fd815f03d1082e1b08c690351080e44b82fe8403060c49d41ff851e166a0f8c363067e06a20f3c4e702b21d92036c51f0a36139c03641e18bba012412a41df842e17ba0eac6270bba19220d9c47f0ecd06a60d48095141506a60088a170e66267a0cbc02d1b49064660682c8830f04dc9334181845e37e20bdc04512c905be16382e082db08cc34185b882d315dc561413384ea209a096c5810405049e151889c81c704b437d40dd895a0f8406e812b024a1ea46db40dd893604843cd4067952e0b92030c0e301ba019c03080e71bd208741dc83c50702352a071c01116063a9206fd02905b9018606f8011148e14b406e80610afe288c581911b105220ac41687a30f3a1ebc071891d0266049c57481e311022dec3f7844f1e86290a099c011148e15ac00584a9098a1354521849f08da11443e68425023e4702093c0dd033e087400880df00ce220c0718a23223620c43c583b50a7e23dc09388db0d9600f40bc8b42824f004448e839b23ae27da071c53f09b629e41108db915d1037e06f8f7b10621e2c0088fd3247e288206fc0110fd1019e030801101be15c4099806701c614b452e8a0881c7004451040678266038c08e80dd0a7e002c270857702d2001c2c484c50ce613540b6818102de049c1b291150bca254c7ef8681157e07c40cf8527085e104403381ee82df2a043a8416d8aee441c43e91931bee2a5c08841698aee04cc071806101be15c406e853f043a05bc0b48e2b220e1a3455f83bb224e445c319811102d905be35d80110f0e0f341c589da82d30ee406e853f01be01842b8821d038205a40b781810aee038c08e801100163dec893882d1062276c3d7878b23ae27ac7ee8b17141a17947b78681142207c405382ca82df1a3431983b9222d05a606e817b16aa)) (q (ReplayFast.packedGroup 6 0x2f7c005811d04b633b469982df00ce09a44758e370449096e33a8d0701a62f7c040800b023a34cc0b8892d185d05c666b86551afa0f7c23380330cd2361c12382711aa622540b88b130cae0e82123ce05062200148e2875e82e322541a984d11b11034e06982731a65034e040800b02e2034c20982471aee37dc12d8d83084235f4424806684b7002c6fb91e500cd091e08e81970836360c33a8d7c82e300b401580291aee33b463b85e30e92467c1a691fa81a70154040811d00fa1bd43e980d31b06065c4ff8b311aee33b42df804d0e9236241aa88a123f5034e08e8d331be60f32040c00b023a099c699808119da019c0698d830c22185433a8ec51afa35dc2e78039048e2f7c20d8cb1026e315402989c30d6e1bb43778e030f220f9c27481710532341c37183cc82e30cb46a991191fea05c2123c0810785034e0408067125a034a079c2971a0d034e30080d318aa020403382df016e34cc0058bdf055203cc1758d87107a35dc09cc04701e103ce0698c55010233b40158d3304ce03cc7b540d3810203f403340818016047404080d317be04e46c182470522096c683413981a62f7c09c82cb185e34cc133800b023a185414a8df71a0e35dc33a8d7d0296106c17888d11b0e2c9c376424781a62f7c09c82cb1a66002c30082ab05d231540a584d91bee0ccc1ed40d382720b2c6178d330016047404e8293054237dc6838d831aee034c60c8c5505e204f433b40d3802232c409d814718aa034c6be4081827230bc699808117be0a4c1508d071b060ac40fccc55027632c2040c2430352091c0fc8139185e34cc133800b023a0bdc18b875f0de20c346a9808106f2360a040c3ed07220202186c267053e0a446c18d0707da234217bc139185e091c0fc800b023a0bdc6a9829f0522360c68383ed0f9d0bde121838b035104e6699811d0272090c18681a9125a2f7c17b838b1aa50bde133829f0522360c68385e900aa37f209cc139125a2f7a09cc3f51b06047417b8d77032e04e468342f787ee0fd4005811d1bee104c26c867705ee0f2c62a42f79b0634cc1338c191a0e0a44175831500520e9209cc3f51b0634cc17b813918aa19b41eb42f7805a0fd46c1841f07ee34cc133811d0cee0c5417b8c5487ef0fd4699800b023a096c68382911aa60f1c6588d6d028a0bd433b425b80de360c133825b0bd2065c3ea82ab1aee1d346fb8d1f0fa6104c1aa86070b7e36221facd3304ce002c08e861519ae0a548f28bdf1a0e35dc02a802d0cd219d46c38d7d0dc6106c3a243cd8cd2361a186c00b061a34cc133811d062e090c3af81a90de20f3430a82a1052a0a7c8f28bdf1a0e354c6bb8055005a259a1e6cd33023a099c18b875f0de20c3412181a901b6091c022800b1b060f445ef83ed0102069c1c883cc87db104c20f83fd1aed0f464a68cb0861b34cc133800b023a33b416f8067016e0f446c185c307da0c3401c802b006a35dc5ef8c77028602744a68de924b90fb61e88d8305be019c05b8d33001623ac07883cb17be0aa40238c5505d60f6e6bb83d7907a361a1e8c2df00ce33b469982670016047430886151d8a35dc2e78039061a23ac5ef83cb18aa19d46be841b062b0c5485689c2879734cc133800b023a0f2c18b875f0e7a0f446768067044a41d46bb8bdf0982360c30a91e487a30f2c699811d04ce0c5c3af86f107a2002c6358243185e06a41eb813b027e2f7c6be83791b06108404088d10722341c1488d5287af34cc08e8267062e1d7c3f381f900162b7c1a18d7707ae19d4336813d1b06361c5ef841f0fed0f5e6178d7d02a2119c1508b090832360a1e8c0fd05950f361cf8d528797002c1e582cb05be01146c843cb9a66099c005811d05e2361c1748d07128e2f7c475813b027a019c150833e81fb04dc658407980f21bb43798e030dfa1f5c3b090b901fa164c18a8d0707760b9c6b643b5805635f46c186770842170c59883b4878724b403343c19a0e1ff437143798cd20a7c14a8d871aa6341c1bc8ae487730ba468343b585d6341a1d2c603198231da1cbc00b03a90e3e34e8d8081570044055432b8a3a0caa1c6c95118890e260228cc885f70b7c03380b71b26082c5af82fa84a71c14129417b912605ea17dcdcd0b5e0af2143c28705f50e163b28ee2815f00ec05980ae86f723147184313862622ca1b8c29d13210dae28b8fd081db11ec02380ec86cb28c41e189de810708c404140ff853a366207ec0fd000a03fa1b0cc2d182e34c200fc361003d0d8e6588c9305a22ff21adcf931df637d21acc5af17a90cfe5fa8676867300fc67543338cda3332197c2e902950cae28d84e51b9d0c2602c86c315e50bee5e9902b17610be60e08e2485df02b407c42e585ca077454e42e595f6277a171c0992091096602285d704b10b861c5837a83f303840fc42dd80c227e2166c693125d09ae256826a82df02f4059816e85932ecc5e6833717c50aee116823105bd0a3e10e853f0115035e4a5895d0d7a245406b82bb129e3c0c55689b302c60ddc40b86cb1bca0a3a06bc95d122a035c1c382c91dde253a164c0d712ba1b9448a42bb9296257448a82bb043a2b3449342bb922a15d40ee8843056624fc8e986970f0239d480683af124e14c48f5819f082a325489742b381ce37a2147c511124d09ae2b980cb0a8a129c0b187a10b45) (ReplayFast.packedGroup 6 0x4002829d131a0342013c06d185e04f46be802f0056009c0348d071a6637cc12384130836117c6fb8d7680d301ac036806880d701b4617813d1afa00bc015864b005a31540568497024623e4683806b17be34cc40d858d01f501ae116803f052601aa036c13d1afa00bc01582d51a66346c0368c55025242ca036c02b05aa04f4325806d17be19dc015813d0542034a036c02b1a660b5468d813d1afa00bc098909b0622000c002875f0eb61bc43b6807d1a0e108460a8d8280d30ba416540519aa600bc1b490b91ada0bb462a403580561abc6c48cf7069e3ab2017c03518aa099c015802d1a6600bc0288d5301e62f7c0298125051a01a40368d8305aa24dc2eb801d1a360d1c63b8229016238c46a3802901f903ce015802f008a34cc133864b005a03cc40c8d0704ea360c032825c81e700ac017802d128a01446a981cb04ce00b4015802f008a43ac6998b871a3603cc6c18275132a341a079c0511aa6070c63b81cb04ce00b4015802f008a43ac8f98d89006a31545c385d719aa049c7188d4916c21d4c6bb841311fd0146699828b051209c46c1805117bd00be69980f317be00bc6a9828b04e2360c028c29b1a0d00be01580f317be00fc01a8c551a6630bc0908267005a03e40b78371233e0cb41a38c771a8e00bc00880d6805f0554115802f024201b40568e1b0df21c3c36f921100a2069c050416f805600d462a8d33185e04840798bdf01f200b42eb8d832132341c02f8bad196103e644a8c2f1a66099c0168d9910ba326c182825109d6253c0da821281e700d462a8d33185e0484165802b00a60a241468273004e354c6c18d070bae0b9c00e8c7704ce00d462a8c2f015a00ac0798347064903ce6b6802d00da351c11581550dba1bfc07c81f7048900d601a80f317bd03f6485875281e734cc133828d04e6360c6088d06806b099c015822d005a016c01f80a5006a02bc69980f31b0610fc0158267006a34cc11680af01e6360c03280d281e700b4133803f2302067402d80a50a822e1c13a8e431a0d034e015802d007e460411680af033a016c05285410c962e1c2eb8641086210ec2fa81790a4e486449589fb227218c434385b8806b00ac01a8d7d185e00b4133803f00b6029469982cb025e0ba468382751b0610ec6bb848d02e100d60168267005600fc02d80a5087e360c69982cb04ea0ee2015cced006a03cc01580d317be016c0338267170e20e46c1826f050a03f468340d384fe34ca015c0f3006a33b401682df00ce32c40b98d0705da35b40158bdf0076219445490751aee117c43084131f4e0da40e28d52805705cc683803502de019c69980f319da00b401586e301a61d1c09f8d930e7635dc63b85cd0b9e362411f832d066a351c5af832882e700d417482de81a7019c69980f319da1b8c71380d2827f11ec0238da081e700d409f8bdf02e6019c0d580f3006a04fc5ef817300ce07e46768d83007600b442d8fa708261d441ee41f9854606ae42d87f282e700d46a982df05d2341c1b48d9e827f34cc01a82df077204fc01a806719da09fc6be8131005600b46f9841b1aee054e0238cc8827f0b7c676827f1afa04c401a82e9078100d66768c5500ce34cc16f803517be00ac13f813d1afa125c03c881b0ebe1d6c39e87d70b16429a03ccd331afa315405b8079027e354c0a98d071262186415e41539a6635f462a8497024a192c01681531fe21d9a0a9d0f1126501e66be8497024a014c03c413f805a06ac6c98c76827b12a476b40d3898208946c183cf1aed00d66768d33006a017c683826900a242d43a3873b01a6019c01d82df016e00b42848d770ea2089201ac0d300ce00ec16f80b718aa34cc15d8ced005a008c0a986751b060a042f3813d014614240d38d7716be089439d875d061e00446588035037e31da09ec2810b8600b420984cd086a42f44b588531aed00d601a8b870e721cfc7018711216e05cc683833b01fb10f46a940d380ce0b7c6998c550c9600b46be8129092e03f47f880d281fb02dc1e840d392b2004448d40818826177a035c2a71265019666a82d480af09cc6f9402d9a66034c5ef80651aee01ac6be841b005a015c040811d01fa31540a5813d17be014c6bb8d7d083600b46c184470cee0a344e182f505d61bb46b68d1b15321bf40588315077603e209ec0530cd2361c24b825b13861bd43da84b481fb01ac069805701fa07e2035c0651aee034c5ef86751b0619b46998d87107a315409f8cb080d30a3413f8d8319aa33b2032c0d317be019409e80570102002c08e82b100d601a417782f719da0ed416f42f79bee3e4c1b58e1885df212409e42b1808e437413286770b3a13641fe406580ae020486b8675027a011c69986691b0e35f40698bdf00ae08bc040811d002a0144032850318aa053c24b825b0562354c1c08a8e856308841d0425b851209fc6a98ced17f20b5490f8d1a827b034c02b813d03f30cbc165413d801613646fb806681a7034c0a38cb081a7034c867805681a7015c175892d0595015e68380d317be24b40058d0701a62f7c02b8d77211a360c69982750bd2020408e8067193643dc0fc40579a0e096c6c180d317be34cc02b8c55026a04ec09e833f0595015e13a85c10bd2034c5ef811d00ae0db43a5874d0e061f4c30384191afa050c0a38c2f03320bba12dcd0701a6)))) (q (q (ReplayFast.packedGroup 6 0x19bc05140d1a33e003412b91f3068e44e43be40bb8fbe0aa401640a3898a028c801802f0016034405d820a81a337dc4c540bb898a028c801802f07aa262a051c4c50016028c01d86650176034483a8351165e140a068c4c503c602ee09a8141134d028e05d820b007e1994322810b098a002c06880d31ea2028c7d3840f0949034e00585770a6e034c64f854681a713146f485370aee001477f805b17de2eb41218a53228a308c0978d2281a3082c01f89fd0cca131400580d11bd215dc0e281b9037e0cc47158b471f9e11bc2b2845b15950346105803f13fa199405d86450216001431984c500163d44101824303521a9c068801100c2034c596838f1491034626289fd007e080c121800501a2087409d4203814a016c153413b812a0d9415f40d1807e269c02d80a504862b5c35383b68177034433285850b0602ec0539028817727f4262800b0bba00fc19c80ff072e192411e862507661c7470084a3193e103c10381df0175034606885dd041503462628665021600140058de903be0edc324862701be0d8407f80d10d5e353a085c4c50016042c332820b0bba080c3248d9901fe0e5c31283b30132427c2518d750276077c5bc819905a607b2101c20b0cca131416b8e9d22ea043411082028417029c06f41fb857612144fe41f989c201246fa41f7996a31fc1a08c588137026c01741eb8d021a241af41e1931606d6223802e803f169411685b70d46007a0d8ca1f00222bba04fc09f005d06b677d802e8357032c25383e10f4247020c4c57503ba2adc79f88c082e7090c15641718ce6262a08bd13b18be17dc2eb85b8822b190c3b340a994523c144dc402f805e289c08a8a6b01522bac10e8b0d161e02540b78abd161502a651380a90129045651381db161a36a458740a9936e289c0548b0b1eee2c32054c0a90b06161457589b7068a2c3a054c9b7144e2c341598f77161500be0088061147100b608a802d002200bc5488a93034e06c2017c02d002200bc54784c5031204540d38de904463cac08b8189022a069c0168011005e2a3c2628de904463cac054402f805a00440638a870312002c1668a8d125e04540d384ad005e2a2c2d5879b1522039c0544161a49e1e92017c02d0022058454884d500162a340c4892f095a114454981710afe00bc5c088ad23ed0586016801100162a340c4845102e22a4c16681150afe13740b088ad151105860b5872103d5045e0058116822b00b40088a93005a00440b88173005a00444cb821d022a2a2c0058a8d02e221a40638a8702de2a440cf821d0a7e058445d83af06ee07ea08ac02d0022265c29f817109aa2a4c0d5906b1bd2156c54881ad149a067c08a41ad82e23d2c01641ab805a00440b88a93132e08740b94189801600b40088171151a06ac0c4801115222a4c35d857f21f62aac0858a8f035a077454441b1938a3bba0d6c52d09ba15d400884610afa201c3db86b516ee229c1bb8a8b1096265a0d5c4db1bd206260b8802d00222a4c10f81739e9629320b8c02d00222a52016c02d13dd05be2bb80e720d504f66978bc7083634b2094c41f1859049e5ec846b1725048e01d803f00cd03f614b83a081f703ec26480de81f7085c06f80fd0bde03ec05a87671d6607a207ec2171b9a037c0bd820b01fa0e741cf81a9052e163c65e87670ce6210207ec0df042e3734105804302f60b0465e80fd016a377427c8ee281fb037c021899318ba09941cd8357031103ee16085d90bde192407cc5771c0103ce09b8c0681af0c9c132407d85a219d4698806709b237dc696807d01e6004406b8a3281e701f416886751a62019c26c8df71a5a2c2406bc41f178e051c1b1407d80ce117c234807d20c201aa066c2cb00ce002c06684db00d611a44728061162a28a47a58a01043e054466b833e819b002c00280cd11ca018410940d18952001400582cb2052376432483b31bee35d48bf8b7901a2034e00880ad00c226aa068c3e30d2a1032056c0110016018451f40ab833a05e40e9407d88d60b4469640798a1e0c6a035c06b1af901b668882c51a4501ae3978c2a80d330b41688d30803f08cc00f4051958231c201ac395073225f2017ca89002227b2016c01105b900ae015802d051a22fa016c02d04e619a4682402d8cd22f72015ccf5178e19a40d840278c3617b431c87dd0ca10006000802d01ae000401680aa800b02ac06b40018002361c33680048007011400140059a6635f40978c2f025231540988bdf001641d2001c2f105bd00060018001027a35f4017802b0c9600b433b8cd7052a33545ef8c9b185e47542718d76800704f4017802b0c96341c6998005004e00d45ef8947000635b41e38d53053e19da001c003000200ac01682ed07120b2a001c03517be341c013813d1afa00040178c55126223ec30f8003015a346c03c8c2e806b341c0028001005600fc66b829d1b0600d46a940279a66000409e8d7d005600b40978129035a30bc6648c54800b34cc09e8d7d000200bc015802d193635dc002812f025204c46178c5517be0784127913119aa16ec22f841307ca360a002c02b0002326c6bb813d1afa34cc017864b0cee376466b825517be009420d8df2800304f46be806d185e00040978d32800300040348d068003009c5ef806d185e00bc015802d1a660b2c188875f0eba1b8437b90b500a2) (q (ReplayFast.packedGroup 6 0x4c46b08118805300144a0802502a604f2013c00b00ae009401380490cee18540144049804a012416f802705d6219c03e9031005901f605b81388093009c02b8025008a012403e8f931936099c30a811f0cee0a44175857701e202e43018629230d03365e382c5178501f60f0903119a9015e26984d9004f009401380471bee095a013c02f004a000400584db027a0b3c16281bf00ae009c6358ce680af31ac5d94027804a106c635871a804b009c07c800103de044c012802f00ae07f403e8675025230a202bc025005e044c07c800103de01ac09e841b05a230a2012c11301f200040f780670596009c08e84130452052c0f082f10bae185412a82e9004a033460d8c3100ae304a089c027028a13640a280f900ce326c013814b0c2a044a0a2c0f900ce002c6fb40f9828a037c07c822b21fa08ac01781450cde0d8409381f5083e0842115c0f90453136401342278c1200ba108cb9305862f0a0fac211185103e6337814501be177400581e11f26326c11e80270296099c0a88649023e03e410382f315c6344a0a4c5590c46336a0a2c66f004e19cc0a2406982562ff2013c0050c76089c16582e9029200040fa88cb0cea009c13d8068844f001433988ca83eb232c0f781978ce600020bbc00102320b148a68bc2806704740f0876703661334000802f059e0b14019825c82ab04743b3411f8176047c005858709aa00bc6fb8ba5195e107c6554127978e08fc6984033806625145e14033928a346420f8d14804f047c33980010cda12a4165806702ee00cc0028149004e452c095858717f9009e002863b178e2f745f085bd0bd2186c093804d004e0d0c20990bd05da1f8c3e98bd70fae1d8c71f40278c3616f422f80270c720bb43748bd70ec61b440cb412797c2186c2f485bd178e089c5ec812702aa0f4c01387ed0dd21f443b186bf032f25bc1874033823a134c26c8df7005e08a41158197178e2e4c5ec81270066091a0cbc055215e34c40cb8d2c82ef05dc08f41ef978e0b445c941778ce6161c1b14155978e2f645c983e917c105265de8cf50256304a0a2c14b14aa044a08fc00b03c2047c01680bb0556085c7c982210b060e7c0a1c3550a09047e0f080051282232c005907682172f2460e811f188d030e0a683a7000901ee1b38d2080f30bb406f4039829200e203bc6c905d200e60f78004806f01e46034029823a00b40a18137028205141378001007200a44518cd500ca00dc334807b00ee030c5e38c4502aa343203bcbcf189a014c03b40c3872a0a245cd8313178501ee5f08d350512355201bc0371a5d01de6268d11246a355201bcbdb0512353a015d22d05fd00a601c802d0286050413781450052078464d81f901ca19dc6fb8f9300560dac29c85f8805300e402291f3005a050c0a0826f028a04dc08e85d70c823354032919f068e039401b8669065a0004016802900ee2f841228d3480ef0004061807700f5030e5cd8bc303ea2ef201bc347065a175c8cf82bb0002042c3348413005201dc01b8be11af2347430e80c2806f01ec5ec8b9b173e171c2328037096501ee30d807b018631440aac0532469030e2e384650f26116203dcd150a02310a03bce2b1f2500a66978c531a2e35fc5ed8d8118ea351430e88b30626171433d802902aa1d4c3ac8011058e1da438786e90f06165443b831f02ee369c88f8650807300b40a1814104e204dc13782df10ce0bac0a2826910de066443385f704de000401790e7242a00e413f807719d230fc03d8ce6807300045d98bdb02322f845f18bd90c36119401c80c3065a0b2417c8dde84d300b40a1814104e204dc13782df10ce21bc0cc82eb0bee0aec00081450c1e09a459c8119057216e41d0839d1c2a070491181c884d317dc26382e7016e00b413f8ce9187e2d74677850119ce011c1344271828604dc016814104de0b7c433886f033202dc17585f7098e0b9c000814516de34bc5e38c451a6a140469680470baa09a621b83a11b1a0e740e08015244609a4669426f8a1e19bc4374199833209bc1418bc684df0a2413e8bb283332f3c66e827f1a45050e0168c930286143c33782328287324c016826f174a050c0cc8677195e08cc13a87f1190d0666000826f174a050c656803b057600b43348cb304e201942d88cf101ca0b9c846844d195611940cc886c84e3000430d8143195a04d461d831b191a0394718908d0eb232ac374894284df324c016806f04fe0a341398c7f195e321c33a8c15029d09a600580f084cb067c112425d823221d420f8ce684b72484682425785be02dc0784251851609e467a424f9aa2348c13a8cf8848b09cc684423f883e34b2119cc7f050232ba0b8c66f02e108ae5f08d79083e3612114cbbd1a02107c6824225834622da10bcde906b5084e1d08243073d023e047802e8417101c01742038742271465041e38a7a00ba0dfcd151a2e106c20c8bc31a32335c33782de814f260400889b88147029c05140eb93e21a54075413b808e019a097c8251e4e05fc01140eb9fc63f941f089b902d628a2051c0eb01460b7a08bc21d20d5044e33b82f1059503ae07584c5014646e2075c0a3098a002c33080a7059603ac77f84070a7a3a7490c40eb814e198411680eb05fe042e14a811681d7002c05180a705961984262822d008a044c00c810d01d5034e0b6823a8147) (ReplayFast.packedGroup 6 0x175c8cf88630ea626646f88968827f0a6c657828b0502328414d805f05ea00dc117813f02c22d64659843d06f632b20b0cc7b16d2143c21e8676827f037c01f83c504ca0e8209ec701018d04e62fb85d7233e131c1d08999044104ae02081fc824f03ec6f440c78256049c00580a3027e06c409c81610aee14dc0308a19018e267c07381eb00de01cc038802d036604f40da41eb82c204ac0308a190272028c0d8800b027e14dc2bb812703d604f61ef813c83d7058429b8577024e338c74d4161825601840b041398256018409c8161824e286411f816b025613c40364139825601841048de9040e01b409c82e51b5104f60b09252809f30140c2880120da07ac02741278256002c093813f027a03e4123413d827a088c256822a848f091c1e28ae31ad1091e123813c824f018409e8a19014606c42028223001604fc093813915c63e82093c13d0446002c09f80cb024e0874063899f051e05bc0168b07047d091e10e8cac848b1ffc29380a5037d08fe510801115e1088e1048222847b04240a7422380f614fc1118127000a053c09580b300c228640638003133e03840838f270045088e03d822301360244104906b1bd215e4578813f03fa2c6c115c0a3036108a604280910451088e0428091024e01ec1118229833e0424112422380f6001c09c42218092026c0e7421f8c660b7a105c20b09490476641802302923efa052c11d0149028608e80a08237047408d421b823a17c20a8c11d044500160a88004829b0534002414f829e001204ec09d0009026e04d800481cb0394002421189a6001209bc1370009082626d8004828f051c002409381260012086c10d000904260848004840f087c0024087810e001209ac135000904160828004820f041c00241018202001206dc0db000903860708004828305040024085810a0012048c0910009040e08180048113160404441ab8ae606aa01bc03715c103762b580dc83ab075416b401d8bae0072052c4130149081620983f883ff104c1ff41fd88260fea017c44b005d07d6221802e83df111401741eb87e600ba0f0c433005d07661f5802e83af0fbc01741bf885a00ba0dbc42b005d06ce30a802e813b0274017419587e200ba0c6c60f005d062e218802e830f11040174177887600ba0bac43f005d054e21c802e811b02340174097812e00ba0a5c539005d0526205802e828b1024017413f95da004450e413d935a00444bd4139957e298a099c9bb0022260a098cc1f138104ae59a8af48253231c008887a824f1a9445a4119831a236208ac52f0af5005e15d8016822719d453e410b9e962c7207dc02f09ae001207cc4d5005d026604c800481e71aec03640eda10639aa06cc1a70da9034e08580d3024a04ac5f940d3972a04845ce40cd83ae02e60a5800480ff0814103820914ed01f644c8b1080db01f4036801100162c540518af708a21c2c596857f01723acc58f8af30612137403f40b980da0044596807d017226fc4698ae914be025403640b98442086c384407d80da001403e80b9019a08740b78094819b02e4002806d0022002c58a80a315ee00444df85770a6e2aa40ca924f0f4a494c1ef8846817301b4008800b162a028c57b870b165a2c7c26e84510afe0044579830900ff2a140ee8f8080fb01b4008800b162a032c0518af7165a2ba40ed84a70d5609ac39087a100de2c7c92a925309ba14b44df83df11ae14fc26a844508062a0a03dc221000901b651780611659015e6b88ce5066e350a014c2b90051010e15282e905be010c323818680872a6c15282f305d2010c0c0815b034a0dcc02b87010e19015e16f80b30c8e363a02ac60b0c22034c1074053849e094412d8d3080931504017403390de256c433402985be169c2d985af1592037c01980f3005100ce06c82ff0b5e16cc2d382df0c8603ec16f402985be037c2d785b30b4e045431f4027850e07fc56e8bcb176d009603382df004e046405b8025036d009e0378002804b05042d84003804a000c0138047090a0f5420084e10a7203c405a81490aee34f2013c027000605c4817802e804f000c013866f03c1009e00181b30049000e0198003004a012402a80530266049c014802e8007000c013802508f61d9a019c0250092015402981330006009c0028033027e11ec076838d024a05da02ac049004e00944a2818a80a7009402480450006009c3b38d61128a332423e80b900020094001847b019a009c002838d024a012422f805304b22fe40368cf50bae0aec02a81eb0d9e0bfa02ac34d00f5014e012803302e901260018027000a009416f80ed009219d4019404985be009402482eb1a6a000c01380ed1a5a334405b81190002364c1748c65188a014c02a812710ea21bc0ec899c80ab19d40014049804a000c01382df01da34b405b811910ce00a40178127083e107420b8d93005a0a9417d910706b233d42e9837716da2dc4354834b1a420dbc81d4029804a000c01384cd0ecd000e0138005000200944a080b30052358466482490232011c00181311a5a34d422c82e90f1e219c5b18cf4805300a42098025004e00144a080b3000234bc5ed871b060e0b146c98d1718ea0bc46bf82e91a060154371874b0e9a1bcc3e9807f133a353c5fc8d7a805300940138005128202cc01780291ac21c6a014c0270052001401289410166))) (q (q (ReplayFast.packedGroup 6 0x3ec0f1867d15920514048409380b21a7c346803b01f6009404281190042065404181e3005216e40a28227012300bc0378e3a804315dc0f1911500421a7c35080290b72051411381f4810f02740d98172810b01b4009808521023dea042c03b00b2020c2bb81e30495020e009803100f600444c781db00da36a4098405980da00c403d831d00b22a9c3e086eb01b10166018807b002600444c78f4b0261009601d81e3001600c403d8013000601b40a0809d01da15dc0c8802501be189c66d403b801600ec018807b0026004404180030e1601bc0a08147010a29b4053805903b6064c29985370aee20040c78163220e1d544284085819e12ac615408380da020c005803100f6004c00885850b060214213898f02621a6c06340858c0a0044075831c810700b4121800b0062020c0a08087012627f403380df056e021412180df055e019c3198096810b14dc2bb8723174621448834083805a090c0058085012214dc2bb87230152036c070808310a20d5c54d40a98aee13841218029001600ec24a801313fa037c06082b7010600240068c7d03d2461c2b340918c66090c04880df055e025e036801100260b94063800b056a00c403d86bd0d9a205c410877b0e5238e43df83ad1d2e0c640b1877d063a1a345bb80a8812310040b84085805a090c00580130022019c16f82bb018e0b9406280db01c20abc041806d0e3e1af480387210ef60eac1de81ec8107020c428910706ae30045d140838aee14dc3508491230a31f201dc03100f6004401d80a3137500ee051803a8087002c588403b8252004c0088a6f065a05940cd4031841200c401d814f1bd201b400180c5008a010c1bb839b063a07cc4d1816b0261010e12182ad00860f6201dc03100da002c04b80c51bd20c740f9816b018637a409580a3010900c6036800b1bd2004c01d800301060534083810301da14fc83580910ab6008c5698031068e2cda076c00300de016418e80cf0c6a1a5400081df186500ee002803b018702740224059802229b40538acf162500ee002806f029a03d4052800b1bd2004c01d80971bd2004402c8b13163212ac65640598022016404281af1f0d021600889b9163604ca02cca6f093629b201dc12b03fa038400240138026016406180850076038407682070576320c0848225029e021c1148202810b004c10380c3010903b601d82070202036c0a640c38026082202cc0130412004c061805900d9030e1038de900222334084814f04520c72045c207029a23dc06d80e119050166009820700b2042410a40598026081c11e8633075e15b4009820700b20216084814c80b3004c1038de90026081c09a81a300760b6c07080db0c8a016408c802280b3021c04283a101d900ee103800300da002c1048de9010601643198109029a085462e803b075e099418e856d14ce04c202cc08300da000c00081230c6a2c4c0d28695075e1c14472401b9906368c53b808f0239004e008800b002614fc10e816f00da031c00786bd011600e401685310c0a2b1c59083bf19e5004e00d80c31c5644540b1817d030a002c385806d0aee14dc008800f02262d0c42880f90b12031c02c8e9701a225b4395801302aa42ec05b88230486087c36641138e46178c01282df00ce03fe15b90ba8187002c03680110d1a030c4dc80d781960262061c06d0aee14dc0c480c680370c7403680c3018d003e00d800f217627f2068c9411196043c85d40138016086c0508ac501f2004c4a6896c81871a5426e85750016028c00881dd21a61af472e81331b6226e204cc71f018d025e04c80448073067c7f38049012e3c9c0e7817f21762d0c01c4097833e3f9c0248097011a42ec0d28225004601e46d68030806700cc0cc407d801601f2034cc9300d22e92058c1f702b6405a057c02f036a0aa40a58f92814b04340a6406585be121406f405d82921ffc0174045805a0076649801d016209cc643403781360e8200ecba504ce007405880450cde19a416580370fe60bfa01bc045003a099c01b866f126e0b7c09182cb057619a405882fd05fe435409a80af014a06740bc818703a236b41e2401d803a2e940588c8704e6324a00ec01d016233c201fc0b72175007600e8aba806305e40ce81d0803b011432a8cd7007e099c03285d7003a00c407f805d031605d4061805b076202f46d6821301a2026c2b28a050235017601f80d7037a01744ab40ff99ae072c10940d78bae17d44cc403196ae00c459d40b1808a0a6c64980f104ce02c4174813901ae04fa058cc9301e20114133803900ca2e941448ca101ae02c2078c04501fe044c14d80f0822701141338c1081ff011407f867105bd03fe133804505d217dc866811301e30dfc0a74045992608cc092826703620584022850f0bba03c401b82e901fe00e2078c26705ae02c2022c04502c206c413380f105aa02c2078c16105962ff46578c9305d60ba433b8c3b0242181407d404582c2324c1338307006e0bac1b180b70cee011410880f082c3058464940d7868e035c8f441b1824a0d1c133832481af16842ce80d682c3321c13a8cae824b0494649413f974a0a24650413985e604f2092cca1051632ba058c13d05e630ec09e82f5006e324c09f8ba500720494144828d04fe03840a780b1191e31ec09c8c8a816302c46508caf196631fc85f85f7079e) (ReplayFast.packedGroup 6 0x1940eb82b705d2006a043c00f00be0004043829903e2012c8438851056e0192043c00f00be0004014822f04c216e42728677010e0c8c00681e50eca2142043c001055a003c33b805f0692191c715820480fb097c117805f00ae1a2c0d485170a4a1484911835d12b6012c14b8677079200bc0f3885080ef003c00086890d02015c0d4835d05320a5c6958d6f17ae35ac6728d690842414a02fc5db2315003e00780f880bb011c85d80b508b9013627b84f903e100fe16f840101bd006603b80de802319cc033400f8002002c10480030c8a19c442880470082037c05d82e90c75000e03382df008e00fa000c5e3009a01c407c800f0006017c00890630032013400081a90e92021c005806d03521a5c85d80a71aca0a7453f401180be085c007800102a2160c2f1804d0022000c3a481f9045a13ec3b7895323063f5c6ce807103b2028c0d9805d00fe008c22e8567017e25b2038c00b10a1017e00186a70006003c03681a9073e014e34b80871aad000600181a9001e021c10b87490bc6013402982db05aa050409b80e510a206cc1338001023e0a445e78d111a461d5c62640538006003c1cf800300da06a40078087042e081c3a485e3009a099c69191451846002c428809d179e01f43b0831715c6455416940358292023c12f80ae802f149c01a8566801f002c2f1804d10a2000c3a4800f013e0a7c1488267023d003e00187490bc6013442881b300061d242f1804d001201b4428800f1b8e06a434b837d1aad003e04f81a9039a074c00b84a906fa4512001c00b1f26000c2bb814306ea090c01685e3009a21440a581f900a6423484e81b9001d014e0058f93000615dc0a18375048600b40c185e3009a21440a5822d03a602340558023056e014c13b81e10cd219bc17f80b30121014e86b80f9002d003e00780528007002c7c985e3009a21441218093005a000c04a85770286161c0538097015200c40388bcf00be33f413a8c908153161c121802d0616349a053c0a3013202b403084ad0335026601d84ad0091025e6b18177179e3244038830b006102560058f9301ce085a049c5e3009a090c0058f9310a2031c01680030296049c10380931d520b4c7278130812715dc06380311f560092048c2cb017a0332046c04d0bc600240d08eb903060d540e9405f80be028201ac6850c59000e0018034810f000c1704085800639da041c0030f5501f600180e280eb000c3f0406980061e32027c00310e101260018a2a8087000c524403b800628a2019c003145900c6001897c8057000c51840258006277a009c0c120b20b2a008c1e30a6e07fa004c0490a7607fa001c095001600240128155019200ac615806d000618d40cb4003801200ac051800300de01b401280c900260044536821901de0352015c02b004a12c425780308057002400180250192004c005815518360c1c0168bfd013e0542004c00b0011005e29181b9005d003e7218e15011a00ba004c00911ca004c0088725001301b40048025001e028c385803b0026004400b8a6f005615dc100849d24ae1a840b783df17761a34929867d14ea1e9c31980f3103e1b1a015c013004a01b4008801703da035a00bc0251e2e028c036801102150026300806d004a01a400480170a5a1a54015804311c900ae01280d700d9005e0518011041a2c62004c009031a089c019803b00b2009400781e309c215dc027849d159216e400b8bbb057242ec05986ad005501a60048227006600ec02c80f90146009400781e3002600445368a6f095a01a45618169009e080424e908d1592005c5ed90bb01661b4c0744069804a004c0088a6d019601b434a809880b306cc04f81728077002401d80250026004402c4033801200ec0128013002200cc02cc1511372028c4dd84ad01f232b2019c37700120e6c016806d01f200740dd81c50b0600cc02c814306ae374c0db8b3280b3028c012801300b23d2c4728f17033501660088a71134629d2019c52103c607040e281ef005e17cc24e8f932445002602c8025002600240c181510565002602c8e2b0d3e441c29b85770eaa002412180250026002c428800f180a04444008069159205443058cc68013009402c85770a6e004c016801d02a208040c1875500162144004824d100200ca02cc03b004a004c008807d131e29c4051800b14de29b4065879b115e01d40b18059005901f603e802d0c0a009403a806d01061a5421483930061020e00580a300222c4c3558b1880fb01b401d80250022028c005807d00b2058c0418b130a8a2c62041c53103b6396203ec00b014600444de80a7035604ca02cc24307360f6488182ad00ce0b7c05b82e280874734358403b804a004c0d381510076010c1d484b1195a01cc02c80110146039c58c4059804a004c00886ab01ce29c2021c03b01f2009400981a702a2028c0658011195a010c25681db14dd010e0d38de9063a36ec036403b804a004c0d38151002200ec0d68a6d0326076c0d680a301f201f46f48cad155e0454589403b804a004c008800b0062153c53640318022028c021402580760094041803106ee0e64043802c806300ec02c80850aee078c0188ea102c6004c4f480830a6a01b472280c68063016401d80fb004a021408c8021032a01b404180310d1a1a7c5dd8093048600b41cc80910c021b6406340918232)) (q (ReplayFast.packedGroup 6 0x40018009105239bc0058007009e001410e8117018e01b401c85691dbe06a2004c007002d00060058005001a000c003802b0076028c024800100da002401985771bd2045c03490c312c5002606e8d3a8007002c003802b0076001405180f3009211440018405001a12643258009000a001c018807300da003c70b80328007002c003803b000a01b42b88031009e00340078033000200840d485992026031a000c00b000a002400086650005003e003802b001e268a006c00b02aa0032003c06d000e004403a8ca8800f002c1d780c7000a028c003801100c202b4053819b0ae232b477980f90352037407380428023001406380a300c2160c0568585033643944f4821d0262003c4ea4007801600146498587014e34ba002c011000a004c0308007021227a2008c00b002600544728209014637a40a6806d0336010c06281670022011200ac0610009004600980fb013a053a002c013041237a40368033005600140188235018d0016005801300da08246f4803313e2028c0248005018a00ec0b381e3002206a40158083009e026c0a780b3002a430c7af825306ee01640424015820a04ba008c52d06fa40340634005801600ec0098011035208240518de9000a0534036804900661a9c03780f50936027404d8014802f00ac54280c68023004c00b8011048600b4009801c8023004c00880a50016004c00c8011029a03d4002806f00ce00ec0248de90066440c24d809d006d0066033867300da037c0098005029a00f41d8817d00661374063800b01ea00ec2b886bd02120434012804908a204b200bc00b06c62b840ea82408027031c03d82070026081c03d806105a6469409840158746014a009c03100564564012400f87020e1c018400d8016057c6a081d500d500260078001001a004c004804100a21f7a004c00f002619dc006826700be000400a85a9002e17f42fd801b0012009c42c83a103920062004c00d0026005400b826304ce003c02f801f02a600244ab401f801e004c02f800d04ce00542d48001002e006c2fd82630bfa16b4293802901be007c01180db0142071c07840298002334c00fc19d02ae057407e823a8037000427384e119a600fa00bc267001e00043ef884d00be0e741d081c5169205bc7034015801e004c006826700be000401480150fbe213400b83a10012070c0de801b09c2007c195401b8a4e09140df910110a204347f8401780be0e741d081c3244616e44fe901b03f641d200ac00f00be004c33b800d04ce191c70388510296005429090cd005d005600780130cee191c00a805f1c0e21440a58001005208bc2dc84e5001a149c0df886e802b003c02f8e0710a2052c0008029045e16e4272800d04ce149491440138016004c007805f0002089c337813b10a1004e0068267001e017c0008013001600a42dc8d490cde019c8be8199073a12741d040138cde0aea006c02d001e017c009800d0002005402380670c8e08140d9401583fe06ca006c02d001e017c0098015001a01c40d940158026006c00b82fd0dce0c0c00a84f709e60adc01a80230cde044200ac01b005a0004014800f002e0bf437383030026013415280151c56012c5a189d9020e37a40e08150802b000400d801705fa1b9c15b8e2b002a2e8c0ad81a900ea015a026c041212a0a8c1d8820f09f60152009c02d0036005c17e82b706061b9c007805f000200a433b832b01760b64020805b0c8e2a94428814b037e027c04e804d0aee1624051815100fe004c4748566809b0cac64c80a3023500d62708063138e17d46304017878a006c0078001005a005c03e803500ca03941768940806b005c03e8047000202ec007805f00b9005e007805f0002010404084e100ee42340268851006a27f406f8079029606fc10582b70182320c0118577002d01de2708041001e017c000802900ca07ec67f82b71906021c15180770bea44042dc8c990cfe1a1c0bd4087801e191c33b40818082003c02f8001005200fc84a81ff1c0e08c415b86770656054c0df808f090211cc6418023002f079400b407d801e000403380df05b20bb4066407789e613d40f8404d8082003c02f885120ea027407f82fe803700040078051009a006c1e2405d90a206ca028c0470082037c17480cc809b006c03a822f001e017c0008029005a098412f85b909ca01dc028805d056e0b640118677053201340ac84831c0e0cf45d181a880bb017c11785b900ca0c040598181217604dc09e816d064202c40d44051800200a411782610b72139412f800f00ce037c15b82e9019a0a5c026920f210e0e0c55c8384809b07c40b68051046d006e03a822f001e017c0008029005a09842dc801b05e60b9c01f80df00ca011c03e80db009a1a04043404d85e60b9c06f804700be0194428820b007e08bc13085b909ca0174040804c810f08bc13085b90d1205ec040c29701a101f60238851029608bc00790bb0115006e007805f000200a411782610b72024403e86830036011c02080928037097c1178001004602346ce8081003501f60488261001e017c0008029045e16e403b807d010e010414b908703e1021e000800f00be00a411782610b7201dc03e809104be021c00d808d008e024e06f82e901a602e2046c22f034a01fc0464091821e0adc180408d845e240408482e92176037a00dc22f0002) (ReplayFast.packedGroup 2 0x18e002c003803b000215c4036400180da002c003803b00562a144148e6f077e000c00080f91dbe09b401980e70351000e0058007000a028c04c4001800e000405180488003002c002800700761144000802501ee01b42b880c70056009486180890a1a141c28582388003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26624 : (runProg 6 (evenMask 217) (s26624,get4 s26624 0) p26624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h87 h88 h91 h93 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
  have good : Claims4 f s26624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),(R Z5094 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R Z6925 u16 16),Z1782,Z1782⟩,Z2628⟩,⟨⟨Z166,(R Z4168 u78 78),Z166,Z166⟩,⟨Z1002,(R Z5316 u93 93),Z1002,Z1002⟩,⟨Z1986,(R Z7299 u16 16),Z1986,Z1986⟩,(R u113 Z2924 113)⟩,⟨⟨Z328,(R Z4740 u93 93),Z328,Z328⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5737 u93 93) u127 127),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2204,(R (R Z7532 u30 30) u94 94),Z2204,Z2204⟩,Z3385⟩,⟨⟨Z500,(R Z4913 u78 78),Z500,Z500⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z6577 u30 30) u94 94),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7785 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u112 Z821 112),(R (R Z5142 u78 78) u93 93),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1856,(R Z6978 u88 88),Z1856,Z1856⟩,(R u113 Z2708 113)⟩,⟨⟨Z188,(R Z4307 u126 126),Z188,Z188⟩,⟨Z1031,(R (R Z5417 u126 126) u127 127),Z1031,Z1031⟩,⟨(R Z2044 u111 111),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2992⟩,⟨⟨Z356,Z4769,Z356,Z356⟩,⟨Z1290,(R (R Z5778 u96 96) u127 127),Z1290,Z1290⟩,⟨(R u107 Z2238 107),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3451⟩,⟨⟨(R u107 Z547 107),Z4960,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z6764 u16 16),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,(R u113 Z2508 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4005 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z5172 u78 78),Z908,Z908⟩,⟨Z1883,(R (R Z7086 u30 30) u94 94),Z1883,Z1883⟩,Z2770⟩,⟨⟨(R u65 Z239 65),(R (R Z4552 u93 93) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R Z5486 u126 126),Z1096,Z1096⟩,⟨(R u120 Z2081 120),(R Z7399 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u45 Z3119 45)⟩,⟨⟨Z390,Z4829,Z390,Z390⟩,⟨Z1327,Z6062,Z1327,Z1327⟩,⟨(R u107 Z2277 107),Z7695,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3495⟩,⟨⟨Z603,(R (R Z5020 u96 96) u127 127),Z603,Z603⟩,⟨Z1588,Z6801,Z1588,Z1588⟩,(R u49 Z2525 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z969 87),(R Z5246 u127 127),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1949,(R (R Z7193 u30 30) u94 94),Z1949,Z1949⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨Z285,(R Z4616 u126 126),Z285,Z285⟩,⟨(R Z1144 u88 88),(R Z5631 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7448,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3322⟩,⟨⟨Z455,Z4868,Z455,Z455⟩,⟨(R Z1358 u94 94),Z6330,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2324 109),Z7752,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3550⟩,⟨⟨(R u45 Z633 45),(R Z5064 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1742,(R (R Z6853 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2557 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z753,(R (R Z5116 u78 78) u93 93),Z753,Z753⟩,⟨(R u107 Z1818 107),(R Z6930 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2660 120)⟩,⟨⟨Z174,(R (R Z4188 u78 78) u127 127),Z174,Z174⟩,⟨Z1006,(R (R Z5363 u93 93) u96 96),Z1006,Z1006⟩,⟨Z1990,(R Z7312 u16 16),Z1990,Z1990⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z334 87),(R Z4749 u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1215,(R Z5753 u96 96),Z1215,Z1215⟩,⟨(R u43 Z2214 43),(R (R Z7536 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3393⟩,⟨⟨(R Z507 u78 78),(R (R Z4920 u78 78) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1425,(R (R Z6590 u30 30) u94 94),Z1425,Z1425⟩,⟨(R u112 (R Z2483 u111 111) 112),(R (R Z7792 u30 30) u94 94),(R u112 (R Z2483 u111 111) 112),(R u112 (R Z2483 u111 111) 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5149 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R (R Z7002 u30 30) u94 94),Z1863,Z1863⟩,(R u113 Z2718 113)⟩,⟨⟨Z192,Z4340,Z192,Z192⟩,⟨(R Z1038 u88 88),(R Z5455 u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2049,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2049,Z2049⟩,(R Z2996 u124 124)⟩,⟨⟨Z363,(R Z4782 u126 126),Z363,Z363⟩,⟨(R Z1305 u93 93),(R (R Z5816 u126 126) u127 127),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2242,(R Z7647 u88 88),Z2242,Z2242⟩,Z3456⟩,⟨⟨Z568,(R Z4989 u126 126),Z568,Z568⟩,⟨(R Z1489 u30 30),(R Z6773 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2512 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R (R Z5182 u78 78) u127 127),Z923,Z923⟩,⟨Z1887,(R Z7112 u88 88),Z1887,Z1887⟩,(R Z2785 u126 126)⟩,⟨⟨Z261,(R Z4564 u96 96),Z261,Z261⟩,⟨Z1102,(R (R Z5508 u126 126) u127 127),Z1102,Z1102⟩,⟨(R u120 Z2085 120),(R Z7411 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z400 u88 88),(R Z4837 u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1336,Z6110,Z1336,Z1336⟩,⟨(R u45 Z2307 45),(R (R Z7703 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3501⟩,⟨⟨Z610,(R Z5034 u126 126),Z610,Z610⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6821 u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2529 49),Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R (R Z5267 u93 93) u127 127),Z990,Z990⟩,⟨Z1959,(R (R Z7239 u30 30) u94 94),Z1959,Z1959⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R Z294 u78 78),(R Z4644 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1186 87),(R (R Z5652 u126 126) u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2155,(R (R Z7455 u30 30) u94 94),Z2155,Z2155⟩,Z3328⟩,⟨⟨Z471,(R Z4882 u127 127),Z471,Z471⟩,⟨(R u27 Z1365 27),(R (R Z6414 u30 30) u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,(R (R Z7770 u30 30) u94 94),Z2329,Z2329⟩,Z3557⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5072 u78 78) u127 127),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1756,Z6861,Z1756,Z1756⟩,(R u49 Z2579 49),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u111 111),(R Z5120 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1833,Z6942,Z1833,Z1833⟩,(R u120 Z2667 120)⟩,⟨⟨Z178,(R Z4216 u96 96),Z178,Z178⟩,⟨Z1017,(R Z5376 u96 96),Z1017,Z1017⟩,⟨Z1994,(R (R Z7333 u16 16) u88 88),Z1994,Z1994⟩,(R u60 Z2949 60)⟩,⟨⟨Z341,(R Z4755 u78 78),Z341,Z341⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5761 u96 96),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7588 u30 30) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3417⟩,⟨⟨Z512,(R Z4935 u126 126),Z512,Z512⟩,⟨(R u60 Z1429 60),(R Z6719 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2493 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5156 u78 78) u96 96) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R (R Z7006 u30 30) u94 94),Z1873,Z1873⟩,Z2731⟩,⟨⟨(R u1 Z206 1),(R Z4430 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1063 u23 23),(R Z5466 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2062,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2062,Z2062⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z372,Z4791,Z372,Z372⟩,⟨Z1310,(R Z5827 u127 127),Z1310,Z1310⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3463⟩,⟨⟨(R Z588 u16 16),(R Z5006 u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1573 27),Z6783,(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u113 Z2516 113),Z3690⟩⟩,⟨⟨⟨Z88,(R Z4052 u78 78),Z88,Z88⟩,⟨Z930,Z5214,Z930,Z930⟩,⟨(R u45 Z1892 45),(R (R Z7138 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z268,(R Z4568 u96 96),Z268,Z268⟩,⟨Z1111,(R (R Z5606 u93 93) u126 126),Z1111,Z1111⟩,⟨(R u112 Z2090 112),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3226⟩,⟨⟨(R Z405 u88 88),(R (R Z4857 u93 93) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1343,Z6178,Z1343,Z1343⟩,⟨(R u45 Z2311 45),(R (R Z7736 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3519⟩,⟨⟨Z614,(R Z5045 u126 126),Z614,Z614⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6840,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2549 113),Z3739⟩⟩,⟨⟨⟨Z158,(R (R Z4150 u78 78) u96 96),Z158,Z158⟩,⟨Z994,(R Z5271 u96 96),Z994,Z994⟩,⟨Z1968,(R (R Z7257 u30 30) u94 94),Z1968,Z1968⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z298 u78 78),(R Z4672 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1190 87),(R (R Z5711 u93 93) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R (R Z7459 u30 30) u94 94),Z2178,Z2178⟩,Z3353⟩,⟨⟨Z478,(R (R Z4903 u126 126) u127 127),Z478,Z478⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R (R Z6459 u30 30) u88 88) u94 94),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2337 45),(R (R Z7774 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3572⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5079 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1771,(R (R Z6892 u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2602 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z776 u111 111),(R (R (R Z5138 u78 78) u93 93) u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1849,Z6967,Z1849,Z1849⟩,Z2681⟩,⟨⟨Z184,(R Z4274 u96 96),Z184,Z184⟩,⟨Z1024,(R Z5389 u127 127),Z1024,Z1024⟩,⟨Z2017,(R (R Z7338 u16 16) u88 88),Z2017,Z2017⟩,(R u60 Z2960 60)⟩,⟨⟨(R u87 Z346 87),(R Z4760 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1254,(R Z5768 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R (R Z7600 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩,⟨⟨(R u43 Z530 43),Z4944,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1433 60),(R Z6736 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2502 49),Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,(R (R Z5164 u78 78) u127 127),Z904,Z904⟩,⟨Z1878,(R (R Z7056 u16 16) u88 88),Z1878,Z1878⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z227 65),(R Z4528 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1072 87),Z5473,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2076,(R Z7371 u16 16),Z2076,Z2076⟩,Z3105⟩,⟨⟨Z383,(R Z4811 u126 126),Z383,Z383⟩,⟨Z1317,(R (R Z5994 u30 30) u94 94),Z1317,Z1317⟩,⟨(R u107 Z2270 107),(R Z7665 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3488⟩,⟨⟨Z596,(R Z5013 u96 96),Z596,Z596⟩,⟨(R u27 Z1579 27),(R Z6794 u88 88),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2521 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,(R Z5236 u93 93),Z934,Z934⟩,⟨(R u109 Z1930 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2816 120)⟩,⟨⟨Z273,(R (R Z4586 u96 96) u127 127),Z273,Z273⟩,⟨Z1131,(R (R Z5615 u96 96) u126 126),Z1131,Z1131⟩,⟨(R u120 Z2094 120),(R (R Z7435 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z437 65),(R Z4861 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1353,Z1353⟩,⟨(R u109 Z2316 109),Z7741,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3525⟩,⟨⟨Z618,(R Z5058 u78 78),Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6849 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2553 113),Z3767⟩⟩,⟨⟨⟨Z162,(R Z4160 u78 78),Z162,Z162⟩,⟨Z998,(R Z5291 u127 127),Z998,Z998⟩,⟨Z1981,(R (R Z7263 u30 30) u94 94),Z1981,Z1981⟩,Z2893⟩,⟨⟨(R Z321 u23 23),(R Z4692 u127 127),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),(R (R Z5724 u93 93) u127 127),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2199,(R (R Z7522 u30 30) u94 94),Z2199,Z2199⟩,Z3375⟩,⟨⟨Z488,(R Z4908 u78 78),Z488,Z488⟩,⟨(R u27 Z1414 27),Z6550,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z7779 u30 30) u94 94),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3579⟩,⟨⟨Z736,(R (R Z5087 u78 78) u127 127),Z736,Z736⟩,⟨Z1778,(R Z6917 u16 16),Z1778,Z1778⟩,(R u113 Z2614 113),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z750,(R Z5096 u78 78),Z750,Z750⟩,⟨Z1784,(R Z6926 u16 16),Z1784,Z1784⟩,(R u60 Z2636 60)⟩,⟨⟨Z167,(R (R Z4182 u78 78) u126 126),Z167,Z167⟩,⟨Z1003,(R Z5317 u96 96),Z1003,Z1003⟩,⟨Z1987,(R Z7302 u16 16),Z1987,Z1987⟩,(R u113 Z2928 113)⟩,⟨⟨(R u87 Z329 87),(R Z4741 u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5741 u93 93) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2205,(R (R Z7533 u30 30) u94 94),Z2205,Z2205⟩,Z3388⟩,⟨⟨Z501,(R Z4914 u78 78),Z501,Z501⟩,⟨(R u27 Z1421 27),(R (R Z6578 u30 30) u94 94),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u128 (R u112 Z2477 112) 128),(R (R Z7787 u30 30) u94 94),(R u128 (R u112 Z2477 112) 128),(R u128 (R u112 Z2477 112) 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R Z5146 u78 78) u93 93) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1858,(R (R Z6992 u30 30) u94 94),Z1858,Z1858⟩,(R u113 Z2712 113)⟩,⟨⟨Z189,(R Z4330 u96 96),Z189,Z189⟩,⟨Z1035,(R Z5433 u96 96),Z1035,Z1035⟩,⟨(R Z2046 u111 111),(R Z7354 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z357,Z4771,Z357,Z357⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R (R Z5788 u96 96) u126 126) u127 127),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2239 107),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3452⟩,⟨⟨(R u107 Z551 107),(R Z4964 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z6767 u16 16) u88 88),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u113 Z2509 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R (R Z5176 u78 78) u126 126),Z920,Z920⟩,⟨Z1884,(R (R Z7098 u30 30) u94 94),Z1884,Z1884⟩,(R u120 Z2772 120)⟩,⟨⟨Z244,(R Z4556 u96 96),Z244,Z244⟩,⟨Z1098,(R Z5487 u127 127),Z1098,Z1098⟩,⟨Z2082,Z7401,Z2082,Z2082⟩,(R u45 Z3121 45)⟩,⟨⟨Z392,Z4830,Z392,Z392⟩,⟨(R Z1330 u30 30),(R (R Z6065 u30 30) u94 94),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z7697 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3496⟩,⟨⟨Z605,Z5023,Z605,Z605⟩,⟨(R u27 Z1591 27),(R (R Z6809 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u49 Z2526 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4116 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z981 87),(R (R Z5258 u93 93) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1953,Z7200,Z1953,Z1953⟩,(R u120 Z2867 120)⟩,⟨⟨Z286,(R Z4620 u127 127),Z286,Z286⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5637 u127 127),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7451,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3323⟩,⟨⟨Z459,Z4870,Z459,Z459⟩,⟨(R Z1359 u94 94),Z6362,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2325 109),Z7754,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3551⟩,⟨⟨(R u45 Z634 45),(R Z5065 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1752,(R (R Z6854 u30 30) u94 94),Z1752,Z1752⟩,(R u113 Z2558 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z755,(R (R Z5117 u78 78) u96 96),Z755,Z755⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2661 120)⟩,⟨⟨Z175,(R Z4212 u93 93),Z175,Z175⟩,⟨Z1007,(R Z5373 u96 96),Z1007,Z1007⟩,⟨Z1991,(R Z7322 u16 16),Z1991,Z1991⟩,Z2942⟩,⟨⟨Z335,(R Z4750 u127 127),Z335,Z335⟩,⟨Z1218,(R Z5755 u96 96),Z1218,Z1218⟩,⟨(R u43 Z2216 43),Z7544,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3394⟩,⟨⟨(R Z508 u78 78),Z4924,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1426 60),(R (R Z6594 u30 30) u94 94),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2490 49),Z7815,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5150 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R (R Z7003 u30 30) u94 94),Z1866,Z1866⟩,(R u113 Z2720 113)⟩,⟨⟨Z193,(R Z4361 u126 126),Z193,Z193⟩,⟨(R Z1040 u88 88),(R (R Z5462 u93 93) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2050,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2050,Z2050⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z365,(R Z4783 u127 127),Z365,Z365⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5821 u126 126),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2244 43),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3458⟩,⟨⟨Z579,(R Z4990 u127 127),Z579,Z579⟩,⟨(R Z1490 u30 30),(R Z6774 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2513 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R (R (R Z5192 u78 78) u126 126) u127 127),Z924,Z924⟩,⟨Z1888,(R (R Z7119 u30 30) u94 94),Z1888,Z1888⟩,Z2787⟩,⟨⟨Z262,(R Z4565 u96 96),Z262,Z262⟩,⟨Z1105,(R (R Z5598 u93 93) u96 96),Z1105,Z1105⟩,⟨(R u112 Z2086 112),(R (R Z7414 u30 30) u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z402 u88 88),(R (R Z4849 u93 93) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1337,Z6130,Z1337,Z1337⟩,⟨(R u45 Z2308 45),(R (R Z7733 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3505⟩,⟨⟨Z611,(R Z5035 u127 127),Z611,Z611⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6824 u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4138 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,(R Z5268 u96 96),Z991,Z991⟩,⟨Z1962,Z7246,Z1962,Z1962⟩,(R u120 Z2872 120)⟩,⟨⟨(R Z295 u78 78),(R Z4648 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1187 87),(R (R Z5708 u93 93) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2175,(R (R Z7456 u30 30) u94 94),Z2175,Z2175⟩,Z3339⟩,⟨⟨Z472,(R Z4887 u126 126),Z472,Z472⟩,⟨(R u27 Z1366 27),(R Z6454 u88 88),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2334 45),(R (R Z7771 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3559⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5075 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1768,Z6872,Z1768,Z1768⟩,(R u49 Z2587 49),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u111 111),(R Z5121 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1837,(R (R Z6950 u30 30) u94 94),Z1837,Z1837⟩,Z2670⟩,⟨⟨Z179,Z4228,Z179,Z179⟩,⟨Z1018,(R (R Z5380 u96 96) u126 126),Z1018,Z1018⟩,⟨Z1995,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1995,Z1995⟩,(R u60 Z2957 60)⟩,⟨⟨(R u87 Z342 87),(R (R Z4757 u78 78) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5762 u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2226 107),(R (R Z7597 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3420⟩,⟨⟨(R u43 Z519 43),(R Z4936 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,(R (R Z6722 u30 30) u94 94),Z1430,Z1430⟩,(R u49 Z2495 49),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3979 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R (R Z7007 u30 30) u94 94),Z1875,Z1875⟩,Z2734⟩,⟨⟨(R u65 Z221 65),Z4440,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),(R Z5467 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2072 u56 56),(R (R (R Z7367 u16 16) u30 30) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R Z375 u16 16),Z4792,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1311,(R (R Z5837 u126 126) u127 127),Z1311,Z1311⟩,⟨(R u43 Z2251 43),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3464⟩,⟨⟨Z589,(R (R Z5010 u93 93) u126 126),Z589,Z589⟩,⟨Z1575,(R (R Z6784 u30 30) u94 94),Z1575,Z1575⟩,(R u113 Z2517 113),Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4080 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,Z5215,Z931,Z931⟩,⟨(R u109 Z1918 109),(R (R Z7139 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z269,(R (R Z4581 u96 96) u126 126),Z269,Z269⟩,⟨Z1114,(R (R Z5607 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u120 Z2091 120),(R Z7429 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z406,(R (R Z4858 u93 93) u127 127),Z406,Z406⟩,⟨Z1347,(R (R Z6198 u30 30) u94 94),Z1347,Z1347⟩,⟨(R u45 Z2312 45),(R (R Z7737 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3521⟩,⟨⟨Z615,(R Z5046 u127 127),Z615,Z615⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6843,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2550 113),Z3756⟩⟩,⟨⟨⟨Z159,(R (R Z4152 u78 78) u96 96),Z159,Z159⟩,⟨Z995,(R (R Z5275 u96 96) u126 126),Z995,Z995⟩,⟨Z1975,(R (R Z7258 u30 30) u94 94),Z1975,Z1975⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R Z299 u78 78),(R Z4689 u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1191 87),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2195,(R Z7502 u88 88),Z2195,Z2195⟩,Z3357⟩,⟨⟨Z480,(R Z4904 u78 78),Z480,Z480⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z6498 u30 30) u94 94),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2338 45),(R (R Z7776 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3574⟩,⟨⟨(R Z696 u30 30),(R Z5080 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1772,Z6893,Z1772,Z1772⟩,(R u113 Z2603 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,(R (R Z5139 u78 78) u93 93),Z808,Z808⟩,⟨Z1850,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1850,Z1850⟩,(R u49 Z2682 49)⟩,⟨⟨Z185,(R Z4276 u96 96),Z185,Z185⟩,⟨Z1025,Z5391,Z1025,Z1025⟩,⟨Z2018,(R (R Z7339 u16 16) u88 88),Z2018,Z2018⟩,(R u60 Z2962 60)⟩,⟨⟨Z348,(R Z4761 u78 78),Z348,Z348⟩,⟨(R u27 Z1255 27),(R (R Z5772 u96 96) u126 126),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2232 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3436⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4946,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1453,(R (R Z6739 u30 30) u94 94),Z1453,Z1453⟩,(R u49 Z2505 49),Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,(R Z5165 u78 78),Z905,Z905⟩,⟨Z1879,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1879,Z1879⟩,(R Z2760 u56 56)⟩,⟨⟨(R u65 Z231 65),(R Z4529 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1084 87),Z5475,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u112 Z2077 112),(R Z7372 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R u45 Z3108 45)⟩,⟨⟨Z384,(R Z4812 u127 127),Z384,Z384⟩,⟨Z1321,(R Z6038 u16 16),Z1321,Z1321⟩,⟨(R u107 Z2272 107),(R Z7667 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3489⟩,⟨⟨Z597,(R Z5014 u96 96),Z597,Z597⟩,⟨Z1582,Z6796,Z1582,Z1582⟩,Z2522,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4089,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z5237 u96 96),Z936,Z936⟩,⟨(R u109 Z1931 109),(R Z7182 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z276,(R (R Z4588 u96 96) u127 127),Z276,Z276⟩,⟨Z1140,(R (R Z5616 u96 96) u127 127),Z1140,Z1140⟩,⟨(R u120 (R u112 Z2095 112) 120),Z7442,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,Z3317⟩,⟨⟨(R u65 Z440 65),(R Z4862 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u94 94),Z6294,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2317 109),Z7742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3545⟩,⟨⟨(R u45 Z622 45),(R Z5060 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6850 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2554 113),Z3769⟩⟩,⟨⟨⟨Z163,(R Z4161 u78 78),Z163,Z163⟩,⟨Z999,(R Z5301 u126 126),Z999,Z999⟩,⟨Z1982,(R Z7294 u16 16),Z1982,Z1982⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z323 u23 23),(R (R Z4732 u126 126) u127 127),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5730 u93 93) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2201,Z7523,Z2201,Z2201⟩,Z3378⟩,⟨⟨Z489,(R (R Z4910 u78 78) u93 93),Z489,Z489⟩,⟨(R u27 Z1416 27),Z6558,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2360 109),(R (R Z7782 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3589⟩,⟨⟨(R Z746 u16 16),(R Z5089 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(R (R Z6920 u16 16) u88 88),Z1779,Z1779⟩,(R u113 Z2616 113),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z751,(R (R Z5100 u78 78) u126 126),Z751,Z751⟩,⟨(R u43 Z1789 43),(R Z6927 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2648 60)⟩,⟨⟨Z172,(R (R Z4184 u78 78) u126 126),Z172,Z172⟩,⟨Z1004,(R Z5326 u127 127),Z1004,Z1004⟩,⟨Z1988,(R Z7303 u16 16),Z1988,Z1988⟩,(R u113 Z2930 113)⟩,⟨⟨Z331,Z4743,Z331,Z331⟩,⟨Z1212,(R (R Z5742 u93 93) u127 127),Z1212,Z1212⟩,⟨Z2206,(R (R Z7534 u30 30) u94 94),Z2206,Z2206⟩,Z3390⟩,⟨⟨Z505,(R Z4915 u78 78),Z505,Z505⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z6582 u30 30) u94 94),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u128 (R u112 Z2480 112) 128),(R (R Z7788 u30 30) u94 94),(R u128 (R u112 Z2480 112) 128),(R u128 (R u112 Z2480 112) 128)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5147 u78 78) u93 93) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,Z6993,Z1859,Z1859⟩,(R u113 Z2713 113)⟩,⟨⟨Z190,(R Z4332 u96 96),Z190,Z190⟩,⟨(R Z1036 u88 88),Z5434,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2047 u111 111),(R Z7356 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z359,(R Z4773 u93 93),Z359,Z359⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5794 u126 126),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2240 107),(R Z7644 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3454⟩,⟨⟨(R u107 Z556 107),(R Z4965 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1477,Z1477⟩,(R u113 Z2510 113),Z3674⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,(R (R Z5177 u78 78) u127 127),Z921,Z921⟩,⟨Z1885,(R (R (R Z7109 u30 30) u88 88) u94 94),Z1885,Z1885⟩,(R u120 Z2773 120)⟩,⟨⟨Z247,(R Z4560 u96 96),Z247,Z247⟩,⟨Z1099,(R Z5497 u126 126),Z1099,Z1099⟩,⟨(R u120 (R u112 Z2083 112) 120),(R (R Z7402 u30 30) u94 94),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,(R (R (R Z3153 u93 93) u126 126) u127 127)⟩,⟨⟨Z394,Z4831,Z394,Z394⟩,⟨(R Z1333 u30 30),(R (R Z6066 u30 30) u94 94),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2301 45),(R (R Z7699 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩,⟨⟨Z608,(R Z5027 u126 126),Z608,Z608⟩,⟨(R (R (R (R Z1621 u91 91) u93 93) u96 96) u127 127),(R Z6819 u88 88),(R (R (R (R Z1621 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1621 u91 91) u93 93) u96 96) u127 127)⟩,(R u49 Z2527 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4120 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u91 91),(R Z5262 u93 93),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1955,(R (R (R Z7229 u30 30) u88 88) u94 94),Z1955,Z1955⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z289,Z4626,Z289,Z289⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5641 u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7453 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3324⟩,⟨⟨Z460,(R Z4875 u127 127),Z460,Z460⟩,⟨(R u27 Z1361 27),(R (R Z6366 u30 30) u94 94),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2326 109),Z7757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3553⟩,⟨⟨(R u109 Z657 109),(R Z5067 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z6859,Z1754,Z1754⟩,Z2575,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z756,(R Z5118 u78 78),Z756,Z756⟩,⟨(R u107 Z1827 107),(R Z6934 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664⟩,⟨⟨Z176,(R Z4213 u96 96),Z176,Z176⟩,⟨Z1008,(R Z5374 u96 96),Z1008,Z1008⟩,⟨Z1992,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1992,Z1992⟩,Z2946⟩,⟨⟨(R u87 Z336 87),(R Z4751 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1222 u23 23),(R (R Z5759 u96 96) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2218 43),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3412⟩,⟨⟨(R Z510 u78 78),(R Z4926 u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1427,Z6713,Z1427,Z1427⟩,⟨(R u49 Z2491 49),Z7821,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5151 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R (R Z7004 u30 30) u94 94),Z1867,Z1867⟩,(R u113 Z2725 113)⟩,⟨⟨(R u1 Z195 1),(R Z4363 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),(R Z5464 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2053,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2053,Z2053⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z366,Z4786,Z366,Z366⟩,⟨Z1307,(R Z5822 u127 127),Z1307,Z1307⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3460⟩,⟨⟨(R Z586 u16 16),(R (R Z5002 u93 93) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1491 u30 30),Z6779,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2514 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z5198 u96 96),Z926,Z926⟩,⟨Z1889,(R (R Z7128 u30 30) u94 94),Z1889,Z1889⟩,Z2801⟩,⟨⟨Z263,(R Z4566 u96 96),Z263,Z263⟩,⟨Z1107,(R Z5600 u93 93),Z1107,Z1107⟩,⟨(R u120 Z2087 120),Z7419,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z403 u88 88),(R Z4851 u93 93),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R (R Z6134 u30 30) u94 94),Z1341,Z1341⟩,⟨(R u45 Z2309 45),(R (R Z7734 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3506⟩,⟨⟨Z612,(R Z5040 u126 126),Z612,Z612⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6830 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2531 49),Z3733⟩⟩,⟨⟨⟨Z139,(R (R Z4146 u78 78) u93 93),Z139,Z139⟩,⟨Z992,(R Z5269 u96 96),Z992,Z992⟩,⟨Z1964,(R (R Z7248 u30 30) u94 94),Z1964,Z1964⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z296,Z4652,Z296,Z296⟩,⟨(R u87 Z1188 87),(R (R Z5709 u93 93) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2176,(R (R Z7457 u30 30) u94 94),Z2176,Z2176⟩,Z3351⟩,⟨⟨Z475,(R Z4888 u127 127),Z475,Z475⟩,⟨(R u27 Z1371 27),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2335 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3566⟩,⟨⟨(R Z693 u16 16),(R (R Z5077 u78 78) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1769,(R Z6885 u16 16),Z1769,Z1769⟩,(R u49 Z2588 49),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u111 111),(R (R Z5125 u78 78) u126 126),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1840,(R Z6959 u88 88),Z1840,Z1840⟩,(R u120 Z2673 120)⟩,⟨⟨Z181,Z4232,Z181,Z181⟩,⟨Z1019,(R (R Z5381 u96 96) u127 127),Z1019,Z1019⟩,⟨Z1996,(R (R Z7335 u16 16) u88 88),Z1996,Z1996⟩,(R u60 Z2958 60)⟩,⟨⟨(R u87 Z343 87),(R (R Z4758 u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5766 u96 96) u126 126),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2228 107),(R (R Z7598 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4939,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u60 Z1431 60),Z6723,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2497 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R Z5159 u78 78),Z883,Z883⟩,⟨Z1876,Z7025,Z1876,Z1876⟩,Z2754⟩,⟨⟨(R u65 Z225 65),(R (R Z4514 u93 93) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1067,(R (R Z5471 u96 96) u126 126),Z1067,Z1067⟩,⟨(R (R Z2074 u48 48) u56 56),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z380,Z4793,Z380,Z380⟩,⟨Z1315,(R (R Z5852 u126 126) u127 127),Z1315,Z1315⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3465⟩,⟨⟨(R Z590 u16 16),(R (R Z5011 u93 93) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1576,Z6785,Z1576,Z1576⟩,(R u113 Z2518 113),Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4082 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,Z5216,Z932,Z932⟩,⟨(R u109 Z1924 109),(R (R Z7141 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z270,(R (R Z4582 u96 96) u126 126),Z270,Z270⟩,⟨Z1127,(R Z5609 u96 96),Z1127,Z1127⟩,⟨(R u120 (R u112 Z2092 112) 120),(R Z7430 u88 88),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4859 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z6202,Z1348,Z1348⟩,⟨(R u109 Z2314 109),(R (R Z7738 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3522⟩,⟨⟨Z616,(R (R Z5056 u126 126) u127 127),Z616,Z616⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6846,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2551 113),Z3763⟩⟩,⟨⟨⟨Z160,(R Z4156 u78 78),Z160,Z160⟩,⟨Z996,(R (R Z5276 u96 96) u127 127),Z996,Z996⟩,⟨Z1976,(R (R Z7259 u30 30) u94 94),Z1976,Z1976⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z300,(R Z4690 u127 127),Z300,Z300⟩,⟨(R u87 Z1192 87),(R (R (R Z5716 u93 93) u96 96) u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2196,(R (R (R Z7503 u30 30) u88 88) u94 94),Z2196,Z2196⟩,Z3359⟩,⟨⟨Z483,(R Z4905 u78 78),Z483,Z483⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z6534 u30 30) u94 94),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2339 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3575⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5082 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1774,Z6895,Z1774,Z1774⟩,(R u113 Z2604 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u112 Z810 112),(R (R Z5140 u78 78) u93 93),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1852,(R Z6974 u88 88),Z1852,Z1852⟩,(R u49 Z2688 49)⟩,⟨⟨Z186,Z4284,Z186,Z186⟩,⟨Z1029,(R Z5396 u127 127),Z1029,Z1029⟩,⟨Z2035,(R (R Z7341 u16 16) u88 88),Z2035,Z2035⟩,Z2965⟩,⟨⟨Z353,(R (R Z4766 u78 78) u126 126),Z353,Z353⟩,⟨(R u27 Z1267 27),(R (R Z5773 u96 96) u127 127),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2233 107),(R (R Z7602 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3437⟩,⟨⟨(R u107 Z542 107),(R Z4956 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),Z6740,(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,(R u113 Z2506 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R (R Z5170 u78 78) u126 126),Z906,Z906⟩,⟨Z1881,(R Z7062 u16 16),Z1881,Z1881⟩,(R u120 Z2763 120)⟩,⟨⟨(R u65 Z232 65),(R Z4532 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1093 u93 93),(R Z5479 u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u120 Z2078 120),(R Z7377 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u45 Z3115 45)⟩,⟨⟨Z386,(R Z4827 u93 93),Z386,Z386⟩,⟨Z1322,Z6046,Z1322,Z1322⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7676 u88 88),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3491⟩,⟨⟨Z599,(R Z5015 u96 96),Z599,Z599⟩,⟨(R u27 Z1584 27),(R (R Z6797 u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u49 Z2523 49),Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u23 23),Z5241,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,Z7191,Z1939,Z1939⟩,(R u120 Z2819 120)⟩,⟨⟨Z277,Z4592,Z277,Z277⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5624 u127 127),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7444 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3319⟩,⟨⟨(R u65 Z446 65),(R (R Z4866 u96 96) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u94 94),(R (R Z6314 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2322 109),Z7743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩,⟨⟨(R u45 Z628 45),(R (R Z5062 u78 78) u93 93),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6851 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2555 113),Z3771⟩⟩,⟨⟨⟨Z164,(R Z4164 u78 78),Z164,Z164⟩,⟨Z1000,(R Z5302 u127 127),Z1000,Z1000⟩,⟨Z1984,(R (R Z7295 u16 16) u88 88),Z1984,Z1984⟩,(R Z2916 u59 59)⟩,⟨⟨(R Z324 u23 23),(R Z4733 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5731 u93 93) u127 127),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2202,Z7525,Z2202,Z2202⟩,Z3382⟩,⟨⟨Z495,(R (R Z4911 u78 78) u96 96),Z495,Z495⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z6570 u30 30) u94 94),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7783 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3591⟩,⟨⟨(R Z747 u16 16),(R (R Z5091 u78 78) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1780,Z1780⟩,(R u113 Z2617 113),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,(R (R Z5101 u78 78) u127 127),Z752,Z752⟩,⟨(R u107 Z1815 107),(R Z6928 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2651 u56 56)⟩,⟨⟨Z173,(R (R Z4186 u78 78) u127 127),Z173,Z173⟩,⟨Z1005,(R Z5342 u96 96),Z1005,Z1005⟩,⟨Z1989,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1989,Z1989⟩,(R u113 Z2934 113)⟩,⟨⟨(R u87 Z332 87),Z4745,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,(R (R (R Z5752 u93 93) u126 126) u127 127),Z1213,Z1213⟩,⟨(R u43 Z2210 43),(R (R Z7535 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3392⟩,⟨⟨(R Z506 u78 78),(R (R Z4919 u78 78) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R Z6586 u30 30) u94 94),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u128 (R u112 Z2481 112) 128),(R (R Z7791 u30 30) u94 94),(R u128 (R u112 Z2481 112) 128),(R u128 (R u112 Z2481 112) 128)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5148 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,(R (R Z7001 u30 30) u94 94),Z1861,Z1861⟩,(R u113 Z2714 113)⟩,⟨⟨Z191,Z4336,Z191,Z191⟩,⟨(R Z1037 u88 88),(R (R Z5454 u93 93) u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2048 u111 111),(R Z7360 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z360,(R Z4774 u96 96),Z360,Z360⟩,⟨(R Z1304 u91 91),(R Z5795 u127 127),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7646 u88 88),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3455⟩,⟨⟨Z565,(R Z4981 u96 96),Z565,Z565⟩,⟨Z1484,(R Z6771 u16 16),Z1484,Z1484⟩,(R u113 Z2511 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R (R Z5181 u78 78) u126 126),Z922,Z922⟩,⟨Z1886,(R Z7110 u88 88),Z1886,Z1886⟩,(R u120 Z2776 120)⟩,⟨⟨Z258,(R Z4561 u96 96),Z258,Z258⟩,⟨Z1101,(R Z5498 u127 127),Z1101,Z1101⟩,⟨(R u112 Z2084 112),Z7406,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R Z3179 u64 64)⟩,⟨⟨Z397,(R Z4836 u126 126),Z397,Z397⟩,⟨Z1335,Z6077,Z1335,Z1335⟩,⟨(R u45 Z2306 45),(R (R Z7701 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3500⟩,⟨⟨Z609,(R Z5028 u127 127),Z609,Z609⟩,⟨Z1630,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1630,Z1630⟩,(R u49 Z2528 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4124 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R (R Z5266 u93 93) u126 126),Z989,Z989⟩,⟨Z1956,Z7238,Z1956,Z1956⟩,(R u120 Z2869 120)⟩,⟨⟨Z292,Z4628,Z292,Z292⟩,⟨(R u87 Z1185 87),(R Z5642 u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7454 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3325⟩,⟨⟨Z470,(R Z4881 u126 126),Z470,Z470⟩,⟨(R u27 Z1362 27),Z6382,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7769 u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3555⟩,⟨⟨(R u109 Z659 109),(R (R Z5071 u78 78) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z6860,Z1755,Z1755⟩,(R u49 Z2576 49),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R Z5119 u78 78),Z758,Z758⟩,⟨(R u107 Z1828 107),(R (R Z6937 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2666 120)⟩,⟨⟨Z177,(R Z4214 u96 96),Z177,Z177⟩,⟨Z1009,(R Z5375 u96 96),Z1009,Z1009⟩,⟨Z1993,(R Z7327 u16 16),Z1993,Z1993⟩,(R u60 Z2947 60)⟩,⟨⟨(R u87 Z340 87),(R Z4752 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5760 u96 96) u127 127),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2223 43),(R Z7574 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3415⟩,⟨⟨(R Z511 u78 78),(R Z4927 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1428 60),(R Z6715 u16 16),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u49 Z2492 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R (R Z7005 u30 30) u94 94),Z1870,Z1870⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z200 1),(R Z4367 u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z5465 u96 96),Z1042,Z1042⟩,⟨Z2056,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2056,Z2056⟩,(R u60 Z3067 60)⟩,⟨⟨Z369,(R Z4789 u96 96),Z369,Z369⟩,⟨Z1309,(R Z5826 u126 126),Z1309,Z1309⟩,⟨(R u43 Z2246 43),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3462⟩,⟨⟨(R Z587 u16 16),(R Z5004 u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R Z6781 u88 88),Z1572,Z1572⟩,(R u113 Z2515 113),Z3684⟩⟩,⟨⟨⟨Z87,(R Z4048 u127 127),Z87,Z87⟩,⟨Z927,(R Z5212 u96 96),Z927,Z927⟩,⟨Z1890,Z7131,Z1890,Z1890⟩,Z2804⟩,⟨⟨Z267,(R Z4567 u96 96),Z267,Z267⟩,⟨Z1108,(R Z5601 u93 93),Z1108,Z1108⟩,⟨(R u120 (R u112 Z2089 112) 120),(R Z7424 u88 88),(R u120 (R u112 Z2089 112) 120),(R u120 (R u112 Z2089 112) 120)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z404 u88 88),(R Z4853 u93 93),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1342,Z6174,Z1342,Z1342⟩,⟨(R u45 Z2310 45),(R (R Z7735 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3517⟩,⟨⟨Z613,(R Z5041 u127 127),Z613,Z613⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6839 u30 30) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2532 49),Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4148 u78 78) u93 93),Z141,Z141⟩,⟨Z993,(R Z5270 u96 96),Z993,Z993⟩,⟨Z1965,Z7255,Z1965,Z1965⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z297 u78 78),(R Z4668 u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z5710 u93 93) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2177,(R (R Z7458 u30 30) u94 94),Z2177,Z2177⟩,Z3352⟩,⟨⟨Z477,(R Z4893 u127 127),Z477,Z477⟩,⟨(R u27 Z1374 27),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2336 45),(R (R Z7773 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3570⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5078 u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1770,(R Z6889 u88 88),Z1770,Z1770⟩,(R u49 Z2591 49),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z775 u111 111),(R (R Z5126 u78 78) u127 127),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1841,(R (R Z6962 u30 30) u94 94),Z1841,Z1841⟩,(R Z2678 u124 124)⟩,⟨⟨Z182,(R Z4252 u127 127),Z182,Z182⟩,⟨Z1023,Z5384,Z1023,Z1023⟩,⟨Z2006,(R (R Z7337 u16 16) u88 88),Z2006,Z2006⟩,(R u60 Z2959 60)⟩,⟨⟨(R u87 Z345 87),(R Z4759 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1227 u56 56),(R (R Z5767 u96 96) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2229 107),(R (R Z7599 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3433⟩,⟨⟨(R u43 Z525 43),(R Z4942 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1432 60),(R Z6732 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2499 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3981,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R (R Z5163 u78 78) u126 126),Z894,Z894⟩,⟨Z1877,(R (R Z7044 u30 30) u94 94),Z1877,Z1877⟩,(R Z2756 u56 56)⟩,⟨⟨(R u65 Z226 65),(R (R Z4516 u93 93) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1071 87),(R (R Z5472 u96 96) u127 127),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z7370 u16 16),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨Z381,(R Z4803 u96 96),Z381,Z381⟩,⟨Z1316,(R (R Z5862 u126 126) u127 127),Z1316,Z1316⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3467⟩,⟨⟨(R Z591 u16 16),(R Z5012 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1578 27),Z6788,(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2519 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4084 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,(R Z5221 u127 127),Z933,Z933⟩,⟨(R u109 Z1925 109),(R (R Z7143 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z272,(R (R Z4584 u96 96) u126 126),Z272,Z272⟩,⟨Z1128,(R Z5611 u96 96),Z1128,Z1128⟩,⟨(R u112 Z2093 112),Z7434,(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4860 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z6246 u16 16) u88 88),Z1349,Z1349⟩,⟨(R u109 Z2315 109),(R (R Z7739 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3524⟩,⟨⟨Z617,(R Z5057 u78 78),Z617,Z617⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6848 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2552 113),Z3765⟩⟩,⟨⟨⟨Z161,(R Z4159 u78 78),Z161,Z161⟩,⟨Z997,(R Z5284 u127 127),Z997,Z997⟩,⟨Z1979,(R (R Z7261 u30 30) u94 94),Z1979,Z1979⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z309,(R Z4691 u127 127),Z309,Z309⟩,⟨(R u87 Z1193 87),(R (R Z5723 u93 93) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2198,(R Z7507 u88 88),Z2198,Z2198⟩,Z3373⟩,⟨⟨Z484,(R Z4906 u78 78),Z484,Z484⟩,⟨Z1413,Z6546,Z1413,Z1413⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z7778 u30 30) u94 94),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3578⟩,⟨⟨Z724,(R (R Z5086 u78 78) u126 126),Z724,Z724⟩,⟨Z1775,(R (R Z6908 u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2605 113),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u112 Z812 112),(R (R Z5141 u78 78) u93 93),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1853,(R Z6976 u88 88),Z1853,Z1853⟩,(R u49 Z2694 49)⟩,⟨⟨Z187,Z4291,Z187,Z187⟩,⟨Z1030,(R Z5407 u127 127),Z1030,Z1030⟩,⟨(R Z2043 u111 111),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2982⟩,⟨⟨Z354,(R (R Z4767 u78 78) u127 127),Z354,Z354⟩,⟨Z1279,(R (R Z5777 u96 96) u126 126),Z1279,Z1279⟩,⟨(R u107 Z2234 107),(R (R Z7603 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3439⟩,⟨⟨(R u107 Z545 107),Z4957,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R Z6755 u30 30) u94 94),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,(R u113 Z2507 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R (R Z5171 u78 78) u127 127),Z907,Z907⟩,⟨Z1882,(R (R Z7073 u30 30) u94 94),Z1882,Z1882⟩,(R u120 Z2764 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4548 u93 93) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5480 u127 127),Z1095,Z1095⟩,⟨(R u112 Z2080 112),(R Z7386 u16 16),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u45 Z3117 45)⟩,⟨⟨Z388,(R Z4828 u96 96),Z388,Z388⟩,⟨Z1323,Z6058,Z1323,Z1323⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z7688 u30 30) u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3493⟩,⟨⟨Z602,(R (R Z5019 u96 96) u126 126),Z602,Z602⟩,⟨(R u27 Z1585 27),Z6798,(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u49 Z2524 49),Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z968 87),(R Z5245 u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1943,Z7192,Z1943,Z1943⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨Z283,Z4600,Z283,Z283⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5630 u126 126),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7445,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3321⟩,⟨⟨(R u65 Z449 65),(R (R Z4867 u96 96) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1356 u94 94),Z6318,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2323 109),Z7744,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩,⟨⟨(R u45 Z631 45),(R (R Z5063 u78 78) u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1731,(R (R Z6852 u30 30) u94 94),Z1731,Z1731⟩,(R u113 Z2556 113),Z3773⟩⟩,⟨⟨⟨Z165,(R Z4166 u78 78),Z165,Z165⟩,⟨Z1001,(R (R Z5312 u126 126) u127 127),Z1001,Z1001⟩,⟨Z1985,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1985,Z1985⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z325 u23 23),Z4734,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5736 u93 93) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2203,Z7526,Z2203,Z2203⟩,Z3384⟩,⟨⟨Z499,(R Z4912 u78 78),Z499,Z499⟩,⟨(R u27 Z1419 27),(R (R Z6574 u30 30) u94 94),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7784 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3593⟩,⟨⟨(R Z748 u16 16),(R (R Z5092 u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(R Z6924 u16 16),Z1781,Z1781⟩,Z2626,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26624 ok26624)
