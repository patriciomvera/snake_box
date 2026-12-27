import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s32769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300894926897196) (lf 57349) (lf 57349)) (node (lf 16174686353) (lf 7896026211044618059816) (lf 16174686353) (lf 16174686353)) (node (lf 14430134423) (lf 7748299121773691174926) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 1126035154961088548) (lf 3383707) (lf 3383707))) (node (node (lf 13624270987) (lf 927851485340483656) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 7896044232040197341236) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 7231799298206673846292) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 945863679390810154) (lf 3359035) (lf 3359035))) (node (node (lf 100615985504407) (lf 9150359758868735950864) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548465) (lf 134148203511841) (lf 1548465) (lf 1548465)) (node (lf 111225898279994892218925104) (lf 9076743921558627172372) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3309941) (lf 909835983359918150) (lf 3309941) (lf 3309941))) (node (node (lf 3154436103) (lf 9150296715071022415900) (lf 3154436103) (lf 3154436103)) (node (lf 130305886871749) (lf 882780298319003656) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827377979451) (lf 9076897045045469675542) (lf 69827377979451) (lf 69827377979451)) (lf 918823944382414872))) (node (node (node (lf 303109) (lf 819750800632234030) (lf 303109) (lf 303109)) (node (lf 134702591025301) (lf 9371909852132142661672) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040009) (lf 78072305188878) (lf 2040009) (lf 2040009)) (node (lf 3293461) (lf 129749620244518) (lf 3293461) (lf 3293461))) (node (node (lf 81605370723237347941498886) (lf 963883580894396494) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094009373) (lf 7896044233139708969014) (lf 4094009373) (lf 4094009373)) (node (lf 8121032777) (lf 1107966880112738324) (lf 8121032777) (lf 8121032777)) (node (lf 3457353) (lf 1107996566926999594) (lf 3457353) (lf 3457353))) (node (node (lf 10268893321) (lf 6420178589958019465240) (lf 10268893321) (lf 10268893321)) (node (lf 7822338331541218279556) (lf 6979731489) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1675407239156768820) (lf 82470351699990) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3375485) (lf 1107996566927245386) (lf 3375485) (lf 3375485))) (node (node (lf 11812544648) (lf 7527091322972686172188) (lf 11812544648) (lf 11812544648)) (node (lf 7583965263) (lf 1062924286098194440) (lf 7583965263) (lf 7583965263)) (node (lf 9298289549712696230074) (lf 108856349114404) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918823944650850332))) (node (node (node (lf 4764917767) (lf 918833290969448500) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 9371756731943835041836) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 909805195020812302) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 1098987168514752550) (lf 3359007) (lf 3359007))) (node (node (lf 82209907429036952849072136) (lf 1135026963804553306) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341807) (lf 9371846811632964010042) (lf 4228341807) (lf 4228341807)) (node (lf 62129722466349) (lf 945837291111530516) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342675) (lf 909835981346619442) (lf 3342675) (lf 3342675))) (node (node (lf 119857371906186) (lf 7822194189957278826520) (lf 119857371906186) (lf 119857371906186)) (node (lf 44535120453701) (lf 639585917232857096) (lf 44535120453701) (lf 44535120453701)) (node (lf 69827109511255) (lf 891795194289405974) (lf 69827109511255) (lf 69827109511255)) (lf 734172510832263184)) (node (node (lf 12617908397) (lf 7379454321087469649950) (lf 12617908397) (lf 12617908397)) (node (lf 1089990970954113218) (lf 1062924286098292744) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105000128700) (lf 137447141163044) (lf 139105000128700) (lf 139105000128700)) (lf 918823944785068062))) (node (node (node (lf 92919001391241) (lf 963870386754863158) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 7896125292435443646508) (lf 8120639541) (lf 8120639541)) (node (lf 8523604047) (lf 8707754993589701623822) (lf 8523604047) (lf 8523604047)) (node (lf 3162411) (lf 137447141605414) (lf 3162411) (lf 3162411))) (node (node (lf 117110136348821) (lf 6198817656675055681552) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226783) (lf 882786895388745748) (lf 12819226783) (lf 12819226783)) (node (lf 17114734827) (lf 882786897804951572) (lf 17114734827) (lf 17114734827)) (node (lf 3514795) (lf 1126035154961088562) (lf 3514795) (lf 3514795))) (node (node (lf 104464276177038) (lf 7896044216647034552344) (lf 104464276177038) (lf 104464276177038)) (node (lf 1486237360156401674) (lf 9002677715489687502856) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1144050661371822294) (lf 9076680872263355498518) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1144003925214478352)) (node (node (lf 3288719401) (lf 9297996769550045495326) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319253) (lf 909801898499457032) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056889) (lf 111057654333476) (lf 1056889) (lf 1056889)) (lf 837761900606865448)))) (node (node (node (node (lf 1138821) (lf 900827139401121836) (lf 1138821) (lf 1138821)) (node (lf 168229171789875) (lf 7896107275837910876200) (lf 168229171789875) (lf 168229171789875)) (node (lf 135804116164807) (lf 675618011847245838) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244301) (lf 111055640805414) (lf 3244301) (lf 3244301))) (node (node (lf 5167751185) (lf 1080973872671359048) (lf 5167751185) (lf 5167751185)) (node (lf 11585104751533025091626) (lf 9371846808334429126708) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16443547845) (lf 9002686729286012026900) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 1126007667169984554) (lf 3408193) (lf 3408193))) (node (node (lf 117658348617879) (lf 6346382606463792283672) (lf 117658348617879) (lf 117658348617879)) (node (lf 1630403) (lf 8657387558) (lf 1630403) (lf 1630403)) (node (lf 16846332147) (lf 1107966880113295380) (lf 16846332147) (lf 16846332147)) (node (lf 3408249) (lf 9076743949046417866822) (lf 3408249) (lf 3408249))) (node (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756131049668) (lf 74773770305544) (lf 129756131049668) (lf 129756131049668)) (node (lf 1702429936701104186) (lf 3355754532) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 981874339165716504))) (node (node (node (lf 4630814725) (lf 927837191689322542) (lf 4630814725) (lf 4630814725)) (node (lf 134152768102548) (lf 7600842279266732589100) (lf 134152768102548) (lf 134152768102548)) (node (lf 1794139) (lf 78068681326606) (lf 1794139) (lf 1794139)) (node (lf 3375385) (lf 891820483057057830) (lf 3375385) (lf 3375385))) (node (node (lf 96217938927759) (lf 963886879429279828) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107373) (lf 7896107283534492270646) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642281) (lf 882786895388786708) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 1108000964973576234) (lf 3244363) (lf 3244363))) (node (node (lf 12416393365) (lf 7526983234382605828120) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 1098986069003108385) (lf 1630279) (lf 1630279)) (node (lf 139104664576213) (lf 82466190966806) (lf 139104664576213) (lf 139104664576213)) (node (lf 3473789) (lf 1098993765584797778) (lf 3473789) (lf 3473789))) (node (node (lf 32438613270539) (lf 7822257242551085383708) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583965257) (lf 74770146476040) (lf 7583965257) (lf 7583965257)) (node (lf 68727732084797) (lf 129749620178980) (lf 68727732084797) (lf 68727732084797)) (lf 1116982328255512604))) (node (node (node (lf 40133315338247) (lf 954870335466537012) (lf 40133315338247) (lf 40133315338247)) (node (lf 135802505322647) (lf 8043600165833586163756) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820749) (lf 1107963581577904142) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 111057654333478) (lf 3522847) (lf 3522847))) (node (node (lf 11812348040) (lf 1135043456478969976) (lf 11812348040) (lf 11812348040)) (node (lf 4228309023) (lf 8043744288718243676218) (lf 4228309023) (lf 4228309023)) (node (lf 1639378441399271468) (lf 1107966880112787476) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408215) (lf 1107994367903711282) (lf 3408215) (lf 3408215))) (node (node (lf 10478164998020239958036) (lf 7379508360984463310872) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 44535120437257) (lf 8707502788712033533960) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800663) (lf 1098960780235456534) (lf 8523800663) (lf 8523800663)) (lf 878294295977984016)) (node (node (lf 1433647) (lf 9297915704756752678942) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243728991) (lf 107759119400996) (lf 69827243728991) (lf 69827243728991)) (lf 981874339568369694))) (node (node (node (lf 900803498022609028) (lf 1135007172595253302) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416639157) (lf 8043735273822407524396) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 9002956941965119864846) (lf 778333) (lf 778333)) (node (lf 3326251) (lf 1108019656671526950) (lf 3326251) (lf 3326251))) (node (node (lf 954862087250813060) (lf 7822131135164449013776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 516129) (lf 1107966880112713748) (lf 516129) (lf 516129)) (node (lf 17114685647) (lf 9224254823753788719124) (lf 17114685647) (lf 17114685647)) (node (lf 3244397) (lf 8707755023276515573828) (lf 3244397) (lf 3244397))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 270353) (lf 270353)) (node (lf 8634058123378647646346) (lf 675614713715015688) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 8707754997987748134934) (lf 2039929) (lf 2039929)) (lf 878288798956634136)) (node (node (lf 7583703085) (lf 7822194198753371848744) (lf 7583703085) (lf 7583703085)) (node (lf 134704470204565) (lf 945830695518486536) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227907) (lf 1126010965704917028) (lf 3227907) (lf 3227907)) (lf 918841537642201128)))) (node (node (node (node (lf 1597579) (lf 954857689941966892) (lf 1597579) (lf 1597579)) (node (lf 33538661834789) (lf 7822338313941447966760) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108003719927611542) (lf 7305586271203111387150) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293455) (lf 134148203560998) (lf 3293455) (lf 3293455))) (node (node (lf 9887797121271134765060) (lf 927853684363739212) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 1548349) (lf 7896161325630509187124) (lf 1548349) (lf 1548349)) (node (lf 860199) (lf 81367216193556) (lf 860199) (lf 860199)) (node (lf 3522881) (lf 1062958370958917674) (lf 3522881) (lf 3522881))) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 108856349081633) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846315731) (lf 9076897043945958047764) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 1126008766681907270) (lf 3506553) (lf 3506553))) (node (node (lf 57727112241161) (lf 9371720694350722990108) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322848423588720590862) (lf 1125974681820889096) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204713140443) (lf 115454224154660) (lf 140204713140443) (lf 140204713140443)) (lf 1144003925751349272))) (node (node (node (lf 1006706695) (lf 1080959579020197934) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796951) (lf 7527082324569524437036) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961290) (lf 945833992576614414) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 1062957271447273510) (lf 3490073) (lf 3490073))) (node (node (lf 783713206245908618) (lf 1135023665269669972) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058205) (lf 7822338321638029361206) (lf 12685058205) (lf 12685058205)) (node (lf 16846266603) (lf 1062930883167961108) (lf 16846266603) (lf 16846266603)) (node (lf 3440975) (lf 137447141605418) (lf 3440975) (lf 3440975))) (node (node (lf 12550660253) (lf 6420223625954293252120) (lf 12550660253) (lf 12550660253)) (node (lf 4899528711) (lf 115455700910113) (lf 4899528711) (lf 4899528711)) (node (lf 136905641074869) (lf 909809593067290646) (lf 136905641074869) (lf 136905641074869)) (node (lf 3383707) (lf 1099008059235991656) (lf 3383707) (lf 3383707))) (node (node (lf 1342104577880973322) (lf 7822338307344378200092) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 50033618231379) (lf 945830694041763848) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672121417788) (lf 107756703334436) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 774708756708950046))) (node (node (node (lf 40134926016521) (lf 1116991674574110772) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252682399894) (lf 9371783753541599313964) (lf 135252682399894) (lf 135252682399894)) (node (lf 8389369885) (lf 78072305303566) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 115455700910118) (lf 3309861) (lf 3309861))) (node (node (lf 29138736029701) (lf 5829855753602429288464) (lf 29138736029701) (lf 29138736029701)) (node (lf 8523341855) (lf 7896161336625625464904) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091565) (lf 945837291111596052) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490139) (lf 1108000964973576242) (lf 3490139) (lf 3490139))) (node (node (lf 10551816850933027094542) (lf 9371756720948718764056) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 110514274869385) (lf 5534689829625983565832) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204444672243) (lf 945838390623223830) (lf 140204444672243) (lf 140204444672243)) (lf 819744752043212816)) (node (node (lf 25841409253391) (lf 6641611579735509680158) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544200348022960848916) (lf 9076680864566774104072) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093889002893308837950) (lf 909835981346619428) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 1135014319085289502))) (node (node (node (lf 1138699) (lf 954865386523361338) (lf 1138699) (lf 1138699)) (node (lf 12416622761) (lf 9371927868729675431980) (lf 12416622761) (lf 12416622761)) (node (lf 663585) (lf 1107963581578412046) (lf 663585) (lf 663585)) (node (lf 3277107) (lf 111055640870954) (lf 3277107) (lf 3277107))) (node (node (lf 47830836387863) (lf 6420223621556246741008) (lf 47830836387863) (lf 47830836387863)) (node (lf 466977) (lf 8657354788) (lf 466977) (lf 466977)) (node (lf 139654084772014) (lf 9002902902068126203924) (lf 139654084772014) (lf 139654084772014)) (node (lf 3375473) (lf 909834883848290372) (lf 3375473) (lf 3375473))) (node (node (lf 1315079681179164676) (lf 9371900836136794882072) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 59928820162635) (lf 7748308125674411048968) (lf 59928820162635) (lf 59928820162635)) (node (lf 13872528070710259417144) (lf 909809595080851478) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 783715955561054232)) (node (node (lf 11879702697) (lf 7527055300772736909352) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003847) (lf 1107960283043528712) (lf 65426781003847) (lf 65426781003847)) (node (lf 3318163) (lf 129749620686884) (lf 3318163) (lf 3318163)) (lf 963862690173468712)))) (node (node (node (node (lf 1409359877) (lf 1116987276527599660) (lf 1409359877) (lf 1409359877)) (node (lf 33538661720085) (lf 7896161319033439420456) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761433) (lf 9224047654872394416142) (lf 1761433) (lf 1761433)) (node (lf 3522833) (lf 108856349179942) (lf 3522833) (lf 3522833))) (node (node (lf 43432789811215) (lf 1080976071694614604) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 9371927873127721943092) (lf 8389107771) (lf 8389107771)) (node (lf 1612353544764571686) (lf 945837291111481364) (lf 1612353544764571686) (lf 1612353544764571686)) (node (lf 3260741) (lf 945866977925742634) (lf 3260741) (lf 3260741))) (node (node (lf 10330428900450345582600) (lf 8855139800492854706200) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1459212463857246212) (lf 8657895462) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68727597867061) (lf 82466727821334) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244411) (lf 9224480031222948347974) (lf 3244411) (lf 3244411))) (node (node (lf 89464347826477860678582280) (lf 7896017197248293535772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165199) (lf 891787497707978760) (lf 13893165199) (lf 13893165199)) (node (lf 139105067032763) (lf 135247849373732) (lf 139105067032763) (lf 139105067032763)) (lf 774708756574732316))) (node (node (node (lf 1543626759) (lf 819754099167117364) (lf 1543626759) (lf 1543626759)) (node (lf 65425170161715) (lf 8043591158634331406380) (lf 65425170161715) (lf 65425170161715)) (node (lf 14698569931) (lf 1107963581577871374) (lf 14698569931) (lf 14698569931)) (node (lf 3440925) (lf 909835981346619430) (lf 3440925) (lf 3440925))) (node (node (lf 1187857) (lf 1117010366271782998) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 8043744286519220420662) (lf 16980091037) (lf 16980091037)) (node (lf 16846250187) (lf 81367216242708) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 945863679390810162) (lf 3162451) (lf 3162451))) (node (node (lf 14698373277) (lf 9371702677753190219800) (lf 14698373277) (lf 14698373277)) (node (lf 113263121064130) (lf 5534662808028219293704) (lf 113263121064130) (lf 113263121064130)) (node (lf 9298276040563618513076) (lf 1098960780235423766) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3506559) (lf 1126035154961088616) (lf 3506559) (lf 3506559))) (node (node (lf 59926403964965) (lf 8043735265026314502172) (lf 59926403964965) (lf 59926403964965)) (node (lf 185823505596499) (lf 1125974681820938248) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067180221) (lf 6979731492) (lf 139105067180221) (lf 139105067180221)) (lf 819744752982736926))) (node (node (node (lf 84122371432581) (lf 900819991971561526) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825655833) (lf 8855337969871575646252) (lf 3825655833) (lf 3825655833)) (node (lf 6376087583) (lf 882783599270068238) (lf 6376087583) (lf 6376087583)) (node (lf 3408169) (lf 1126015363751493670) (lf 3408169) (lf 3408169))) (node (node (lf 10182981059645553156100) (lf 6641512492847125954576) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 17114325179) (lf 74769206878216) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368016167116) (lf 1107966880112853012) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408225) (lf 137447141605426) (lf 3408225) (lf 3408225))) (node (node (lf 86441664369572614550765582) (lf 7896026202248525037592) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663051) (lf 7231790284410349322248) (lf 1663051) (lf 1663051)) (node (lf 136905775308983) (lf 7305793441184017317910) (lf 136905775308983) (lf 136905775308983)) (lf 927831143100301328)) (node (node (lf 12819226767) (lf 7600869293167915466782) (lf 12819226767) (lf 12819226767)) (node (lf 16443416787) (lf 8707754990291166740488) (lf 16443416787) (lf 16443416787)) (node (lf 17114783935) (lf 1098987168514752548) (lf 17114783935) (lf 17114783935)) (lf 783718705078321192))) (node (node (node (lf 2885804043) (lf 1135009371618508858) (lf 2885804043) (lf 2885804043)) (node (lf 16711622825) (lf 7822239241346715402292) (lf 16711622825) (lf 16711622825)) (node (lf 1876163) (lf 675621310382129172) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 135247849472042) (lf 3424565) (lf 3424565))) (node (node (lf 47832447049751) (lf 7379472327789397770256) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 108856349065249) (lf 1564861) (lf 1564861)) (node (lf 13577380161132188991568) (lf 9076707892761608142868) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3506545) (lf 1098986069003403332) (lf 3506545) (lf 3506545))) (node (node (lf 3154452519) (lf 7379409283991684235292) (lf 3154452519) (lf 3154452519)) (node (lf 59929625469003) (lf 9224047651573859532808) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712114361) (lf 1062931982680129558) (lf 16712114361) (lf 16712114361)) (lf 837759151089598488)) (node (node (lf 11879686289) (lf 8043591156435308150824) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 666610812726706190) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 1099008059235991588) (lf 3449251) (lf 3449251)) (lf 1134999476013858856))))) (node (node (node (node (node (lf 90117) (lf 819749701120606252) (lf 90117) (lf 90117)) (node (lf 8855234388183685070992) (lf 7379535391378320605224) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577650887) (lf 666610817155891214) (lf 16577650887) (lf 16577650887)) (node (lf 3211529) (lf 3355787302) (lf 3211529) (lf 3211529))) (node (node (lf 1663115) (lf 954873083104755784) (lf 1663115) (lf 1663115)) (node (lf 34638576115755) (lf 9371783757939645825076) (lf 34638576115755) (lf 34638576115755)) (node (lf 1089999767986520226) (lf 7305586274501646270484) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3391803) (lf 107759119401002) (lf 3391803) (lf 3391803))) (node (node (lf 118209782161559) (lf 7527091316375616405520) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515697) (lf 135247849357345) (lf 1515697) (lf 1515697)) (node (lf 16175177905) (lf 9224317874148572020756) (lf 16175177905) (lf 16175177905)) (node (lf 3342709) (lf 9076707920249398837318) (lf 3342709) (lf 3342709))) (node (node (lf 3691307015) (lf 9371657643955939688476) (lf 3691307015) (lf 3691307015)) (node (lf 129756131049668) (lf 891787497707962376) (lf 129756131049668) (lf 129756131049668)) (node (lf 68727731871803) (lf 9224470997635414523926) (lf 68727731871803) (lf 68727731871803)) (lf 927831143637172248))) (node (node (node (lf 565253) (lf 837765199141748782) (lf 565253) (lf 565253)) (node (lf 134702859460757) (lf 9371927866530652176424) (lf 134702859460757) (lf 134702859460757)) (node (lf 1646745) (lf 1098956382188896270) (lf 1646745) (lf 1646745)) (node (lf 3326229) (lf 134148203626534) (lf 3326229) (lf 3326229))) (node (node (lf 81605370723245044522893318) (lf 1117005968225271886) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 8121032745) (lf 1125981278890655764) (lf 8121032745) (lf 8121032745)) (node (lf 3490121) (lf 115455700910122) (lf 3490121) (lf 3490121))) (node (node (lf 12416393367) (lf 6641539518842936737816) (lf 12416393367) (lf 12416393367)) (node (lf 8412634141899923931268) (lf 135247849472033) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1675405039931916340) (lf 1098960780235407382) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3391869) (lf 9076861044835752968266) (lf 3391869) (lf 3391869))) (node (node (lf 12349415560) (lf 7822239228152575868956) (lf 12349415560) (lf 12349415560)) (node (lf 5436465169) (lf 1098953083654029320) (lf 5436465169) (lf 5436465169)) (node (lf 9372076526007534436538) (lf 111055640805412) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 927831143905607708))) (node (node (node (lf 4765048839) (lf 918841538447507508) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 7379517379178834346028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869901) (lf 945833992576647182) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 1107994367903711270) (lf 3408159) (lf 3408159))) (node (node (lf 9731948680) (lf 1144034163059310682) (lf 9731948680) (lf 9731948680)) (node (lf 4228341791) (lf 7896125300132025040954) (lf 4228341791) (lf 4228341791)) (node (lf 68726792233005) (lf 81370840121364) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391829) (lf 108858631045170) (lf 3391829) (lf 3391829))) (node (node (lf 119859250954378) (lf 7895981166252251250712) (lf 119859250954378) (lf 119859250954378)) (node (lf 57729259987013) (lf 7305550239107557474312) (lf 57729259987013) (lf 57729259987013)) (node (lf 69827109511223) (lf 909809593067323414) (lf 69827109511223) (lf 69827109511223)) (lf 734173610343907344)) (node (node (lf 129754989985965) (lf 7600815249972386922526) (lf 129754989985965) (lf 129754989985965)) (node (lf 1744981) (lf 1098953083654127624) (lf 1744981) (lf 1744981)) (node (lf 139105000063164) (lf 891820483057057828) (lf 139105000063164) (lf 139105000063164)) (lf 927831144039825438))) (node (node (node (lf 110511187435657) (lf 981884785264377910) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541145) (lf 8043699245025388494892) (lf 3825541145) (lf 3825541145)) (node (lf 6375989279) (lf 9076689875064563744782) (lf 6375989279) (lf 6375989279)) (node (lf 3244331) (lf 1099008059235991590) (lf 3244331) (lf 3244331))) (node (node (lf 810733705035423876) (lf 6346391609265000529936) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 17114325167) (lf 945837291111456788) (lf 17114325167) (lf 17114325167)) (node (lf 17114734799) (lf 8707745989688981749780) (lf 17114734799) (lf 17114734799)) (node (lf 3539297) (lf 7453376426261984362564) (lf 3539297) (lf 3539297))) (node (node (lf 270367) (lf 9371783742546483036184) (lf 270367) (lf 270367)) (node (lf 1486237360290619402) (lf 9224038644374604775432) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1144050661371822262) (lf 7453376400973216923670) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 734172511369134104)) (node (node (lf 3288719377) (lf 7896107270340352737310) (lf 3288719377) (lf 3288719377)) (node (lf 16443416773) (lf 9002920909869565952008) (lf 16443416773) (lf 16443416773)) (node (lf 1056881) (lf 1062960569982205988) (lf 1056881) (lf 1056881)) (lf 900812295390167080)))) (node (node (node (node (lf 1335429) (lf 918828892922937388) (lf 1335429) (lf 1335429)) (node (lf 168229171806259) (lf 8043681228427855724584) (lf 168229171806259) (lf 168229171806259)) (node (lf 118211661586583) (lf 675618011981463566) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 115454224187430) (lf 3293453) (lf 3293453))) (node (node (lf 5167751197) (lf 1117002669690388552) (lf 5167751197) (lf 5167751197)) (node (lf 16845873339) (lf 7822338320538517733428) (lf 16845873339) (lf 16845873339)) (node (lf 134156258156740) (lf 9076473705580984451092) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440961) (lf 909835981346619434) (lf 3440961) (lf 3440961))) (node (node (lf 117659959230615) (lf 6420169582758764707864) (lf 117659959230615) (lf 117659959230615)) (node (lf 1663171) (lf 3355754529) (lf 1663171) (lf 1663171)) (node (lf 16443662547) (lf 1125981278891212820) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 1062958370959196230) (lf 3424633) (lf 3424633))) (node (node (lf 31338833174565) (lf 7527046286976412385308) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839371460) (lf 1062924286098178056) (lf 15839371460) (lf 15839371460)) (node (lf 1702428837122097210) (lf 107756703236132) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1080953530968047640))) (node (node (node (lf 10000343173) (lf 954858789453594670) (lf 10000343173) (lf 10000343173)) (node (lf 134153036538004) (lf 6715425585324827770924) (lf 134153036538004) (lf 134153036538004)) (node (lf 51133398278219) (lf 882783596853903374) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408153) (lf 909834881834975270) (lf 3408153) (lf 3408153))) (node (node (lf 113810124972175) (lf 981901277938794580) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107357) (lf 8043681236124437119030) (lf 12685107357) (lf 12685107357)) (node (lf 62129453998121) (lf 891794094777745428) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260747) (lf 129749620686890) (lf 3260747) (lf 3260747))) (node (node (lf 12416393353) (lf 7600770210677578252312) (lf 12416393353) (lf 12416393353)) (node (lf 47834058006599) (lf 1107993268392067105) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104933028069) (lf 82466727837718) (lf 139104933028069) (lf 139104933028069)) (node (lf 3506557) (lf 1108000964973756498) (lf 3506557) (lf 3506557))) (node (node (lf 10994520702001000833034) (lf 9371783744745506291740) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436416017) (lf 882780298319052808) (lf 5436416017) (lf 5436416017)) (node (lf 68727329366077) (lf 134148203560996) (lf 68727329366077) (lf 68727329366077)) (lf 1144003926019784732))) (node (node (node (lf 40134925950983) (lf 963869287243235380) (lf 40134925950983) (lf 40134925950983)) (node (lf 104465954168982) (lf 9371765739143089799212) (lf 104465954168982) (lf 104465954168982)) (node (lf 8389369941) (lf 1125977980355821582) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 1062960569982205990) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 1144050655733727352) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 139104396091627) (lf 1125981278890704916) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424599) (lf 111057654333490) (lf 3424599) (lf 3424599))) (node (node (lf 12684861589) (lf 7527082313574408159256) (lf 12684861589) (lf 12684861589)) (node (lf 57729259970569) (lf 9002650693891923230728) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800631) (lf 1107967979624415254) (lf 8523800631) (lf 8523800631)) (lf 774708755769425936)) (node (node (lf 26941189349415) (lf 6420241643651337650206) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 7453367386077380771848) (lf 64327135158293) (lf 64327135158293)) (node (lf 14093889002893577470014) (lf 1062957271447273508) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 1080953531370700830))) (node (node (node (lf 900812294115631236) (lf 1144014371850010678) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639145) (lf 9371900847131911159852) (lf 12416639145) (lf 12416639145)) (node (lf 778273) (lf 9076743918260092289038) (lf 778273) (lf 778273)) (node (lf 3359023) (lf 1126034055449444390) (lf 3359023) (lf 3359023))) (node (node (lf 954862087519248516) (lf 7895918111459421437968) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499769) (lf 82465788272662) (lf 499769) (lf 499769)) (node (lf 17114685615) (lf 7453376399873705295892) (lf 17114685615) (lf 17114685615)) (node (lf 3309933) (lf 9076689904751377694788) (lf 3309933) (lf 3309933))) (node (node (lf 29140078370853) (lf 8043681219631762702360) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 675614714251886600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528440393833) (lf 9076689879462610255894) (lf 66528440393833) (lf 66528440393833)) (lf 756694357796782104)) (node (node (lf 7583703081) (lf 7895981175048344272936) (lf 7583703081) (lf 7583703081)) (node (lf 1098995421161226388) (lf 9076743914961557405704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 115455700910116) (lf 3252619) (lf 3252619)) (lf 927833893154439208)))) (node (node (node (node (lf 106663500660868) (lf 954870334929666092) (lf 106663500660868) (lf 106663500660868)) (node (lf 29140480991253) (lf 7896125290236420390952) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761493) (lf 7748308128972945932302) (lf 1761493) (lf 1761493)) (node (lf 3440913) (lf 135247849406502) (lf 3440913) (lf 3440913))) (node (node (lf 1171471) (lf 954875282128011340) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 9371900851529957670964) (lf 4094124085) (lf 4094124085)) (node (lf 974919) (lf 882786895388770324) (lf 974919) (lf 974919)) (node (lf 3547567) (lf 1098987168514752554) (lf 3547567) (lf 3547567))) (node (node (lf 10330320810210796666888) (lf 7526974227183351070744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1459212463857270853) (lf 108860308766758) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1126035163149394130) (lf 9224470996535902896148) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3539321) (lf 9224434995226674561094) (lf 3539321) (lf 3539321))) (node (node (lf 57727112224777) (lf 7379508363183486566428) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 74769609572360) (lf 13893198023) (lf 13893198023)) (node (lf 140204713140411) (lf 6979633188) (lf 140204713140411) (lf 140204713140411)) (lf 734173611149213724))) (node (node (node (lf 1543577607) (lf 1116988376039227438) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508531) (lf 7600869300864496861228) (lf 65424767508531) (lf 65424767508531)) (node (lf 12765696389844770185298) (lf 78072305205262) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3522841) (lf 1098986069003108390) (lf 3522841) (lf 3522841))) (node (node (lf 927828394321764490) (lf 1144030864524427348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16980091061) (lf 7896125297933001785398) (lf 16980091061) (lf 16980091061)) (node (lf 15906726091) (lf 1098959680723795988) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 1108019656671526954) (lf 3457359) (lf 3457359))) (node (node (lf 14698143901) (lf 6715371531134182948888) (lf 14698143901) (lf 14698143901)) (node (lf 5839118407) (lf 1098993765584617505) (lf 5839118407) (lf 5839118407)) (node (lf 139104664461525) (lf 945838390623125526) (lf 139104664461525) (lf 139104664461525)) (node (lf 3408255) (lf 1108015258624950376) (lf 3408255) (lf 3408255))) (node (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 74773770354696) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 114852675792886373586534460) (lf 108856349179940) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 878296495940796446))) (node (node (node (lf 40134926082057) (lf 1135006073083625524) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515577) (lf 7822320301741961707564) (lf 1515577) (lf 1515577)) (node (lf 6376087639) (lf 1098956382189010958) (lf 6376087639) (lf 6376087639)) (node (lf 3326245) (lf 1062964968028782630) (lf 3326245) (lf 3326245))) (node (node (lf 46732801155093) (lf 6198790635077291409424) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325111) (lf 7896161338824648720460) (lf 12819325111) (lf 12819325111)) (node (lf 132507057627309) (lf 81370840186900) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 129749620686898) (lf 3318163) (lf 3318163))) (node (node (lf 10551960966121102950414) (lf 6863008534118911098904) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 13490512009) (lf 666607514057605128) (lf 13490512009) (lf 13490512009)) (node (lf 136905775538391) (lf 82470351814678) (lf 136905775538391) (lf 136905775538391)) (lf 900809545336029200)) (node (node (lf 34637770743823) (lf 6715425577628246376478) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308438262509879316) (lf 9224254817156718952456) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114816759) (lf 945864778902454308) (lf 17114816759) (lf 17114816759)) (lf 1144003926154002462))) (node (node (node (lf 122891) (lf 963872585778118714) (lf 122891) (lf 122891)) (node (lf 12416622745) (lf 6863008549512073887796) (lf 12416622745) (lf 12416622745)) (node (lf 12987084340327048937504) (lf 1125977980356329486) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3309875) (lf 115454224252970) (lf 3309875) (lf 3309875))) (node (node (lf 30238247673863) (lf 7600815242275805528080) (lf 30238247673863) (lf 30238247673863)) (node (lf 1056825) (lf 3355738145) (lf 1056825) (lf 1056825)) (node (lf 131957100495022) (lf 9076689878363098628116) (lf 131957100495022) (lf 131957100495022)) (node (lf 3441009) (lf 945863680867319876) (lf 3441009) (lf 3441009))) (node (node (lf 1315079681447600132) (lf 9372062965723380514840) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 51132458688581) (lf 675614717875765256) (lf 51132458688581) (lf 51132458688581)) (node (lf 13872528070710125199416) (lf 945838392099880982) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 878297595049787416)) (node (node (lf 11879702673) (lf 7379508369780556333096) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 1125974681821446152) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 134148204068900) (lf 3326211) (lf 3326211)) (lf 981877088682983464)))) (node (node (node (node (lf 2483101701) (lf 1135001675037114412) (lf 2483101701) (lf 2483101701)) (node (lf 64324987297813) (lf 8043735271623384268840) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745097) (lf 78067876003854) (lf 1745097) (lf 1745097)) (node (lf 3178773) (lf 111055640870950) (lf 3178773) (lf 3178773))) (node (node (lf 43433863553039) (lf 1117004868713644108) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 7379535399074901999670) (lf 4094074925) (lf 4094074925)) (node (lf 8121098345) (lf 81370840072212) (lf 8121098345) (lf 8121098345)) (node (lf 3293509) (lf 111057654333482) (lf 3293509) (lf 3293509))) (node (node (lf 84122774184073) (lf 9371648634557661675544) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377247941) (lf 134148203528225) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528305913909) (lf 891795194289356822) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277179) (lf 945866979402203210) (lf 3277179) (lf 3277179))) (node (node (lf 89464347826477860678565896) (lf 9371756723147742019612) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813011087502) (lf 909801896485896200) (lf 113813011087502) (lf 113813011087502)) (node (lf 140204578660539) (lf 137447141064740) (lf 140204578660539) (lf 140204578660539)) (lf 810737553593761820))) (node (node (node (lf 2617368583) (lf 837768497676632116) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 8855247897879028072492) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846119123) (lf 1125977980355788814) (lf 16846119123) (lf 16846119123)) (node (lf 3473693) (lf 945864778902454310) (lf 3473693) (lf 3473693))) (node (node (lf 1140973577) (lf 1135024764781297750) (lf 1140973577) (lf 1140973577)) (node (lf 9298010295745849426076) (lf 9371909859828724056118) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 882786895388819476) (lf 1941613) (lf 1941613)) (node (lf 3227987) (lf 107759119401010) (lf 3227987) (lf 3227987))) (node (node (lf 12550660235) (lf 6641602569237720039448) (lf 12550660235) (lf 12550660235)) (node (lf 117661167575234) (lf 639585916293333000) (lf 117661167575234) (lf 117661167575234)) (node (lf 9150688575524852891828) (lf 1107967979624382486) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3539327) (lf 9224471044914414518380) (lf 3539327) (lf 3539327))) (node (node (lf 7315234859) (lf 9371900838335818137628) (lf 7315234859) (lf 7315234859)) (node (lf 981902380739748034) (lf 882780298319118344) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664527037) (lf 129749620244516) (lf 139104664527037) (lf 139104664527037)) (lf 837759151492251678))) (node (node (node (lf 92918464454789) (lf 918834390481076278) (lf 92918464454789) (lf 92918464454789)) (node (lf 8120639543) (lf 9150485875051465343020) (lf 8120639543) (lf 8120639543)) (node (lf 6376054863) (lf 9076680867865308987406) (lf 6376054863) (lf 6376054863)) (node (lf 3424553) (lf 129749620686886) (lf 3424553) (lf 3424553))) (node (node (lf 99516339658901) (lf 6862873421732043227152) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292335) (lf 1107960283781840904) (lf 12819292335) (lf 12819292335)) (node (lf 9298240007368016167084) (lf 7305793440084505690132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440993) (lf 1099008059235991602) (lf 3440993) (lf 3440993))) (node (node (lf 10671546511) (lf 8043600154838469885976) (lf 10671546511) (lf 10671546511)) (node (lf 50033081294923) (lf 7305577260705321746440) (lf 50033081294923) (lf 50033081294923)) (node (lf 140204310421719) (lf 7748515298953851863062) (lf 140204310421719) (lf 140204310421719)) (lf 954852740864573456)) (node (node (lf 104465417232526) (lf 7896017198347805163550) (lf 104465417232526) (lf 104465417232526)) (node (lf 14295916693) (lf 9002902895471056437256) (lf 14295916693) (lf 14295916693)) (node (lf 140204511772862) (lf 1107994367903711268) (lf 140204511772862) (lf 140204511772862)) (lf 878297596123529256))) (node (node (node (lf 5033287691) (lf 1144016570873266234) (lf 5033287691) (lf 5033287691)) (node (lf 16711622809) (lf 7896026217641687826484) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 675621310516346900) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 137447141163050) (lf 3359031) (lf 3359031))) (node (node (lf 10256632915856673923078) (lf 7895981161854204739600) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564857) (lf 115454224138273) (lf 1564857) (lf 1564857)) (node (lf 13577380161132188991536) (lf 945837292588253204) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3539313) (lf 1107993268392362052) (lf 3539313) (lf 3539313))) (node (node (lf 3691323431) (lf 7600770212876601507868) (lf 3691323431) (lf 3691323431)) (node (lf 7315497035) (lf 74769341120520) (lf 7315497035) (lf 7315497035)) (node (lf 136905708437688) (lf 1098960780235964438) (lf 136905708437688) (lf 136905708437688)) (lf 878304192119652376)) (node (node (lf 16174686381) (lf 9371756729744811786280) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248573974) (lf 666610812995141646) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 1126029657402867748) (lf 3482023) (lf 3482023)) (lf 1144006675268616232))))) (node (node (node (node (node (lf 90119) (lf 837764099630121004) (lf 90119) (lf 90119)) (node (lf 32439284441139) (lf 7600959370658021179432) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430036119) (lf 9002677718788222386190) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 107756703268902) (lf 3326217) (lf 3326217))) (node (node (lf 3020136465) (lf 963880282359513160) (lf 3020136465) (lf 3020136465)) (node (lf 67623924949035) (lf 7822320306140008218676) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 7453160227091591118868) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1098986069003108394) (lf 3350935) (lf 3350935))) (node (node (lf 118209782210711) (lf 5829873772398985314328) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466222612656) (lf 137447141048353) (lf 104466222612656) (lf 104466222612656)) (node (lf 16175169712) (lf 1062930883168501780) (lf 16175169712) (lf 16175169712)) (node (lf 3252619) (lf 9224281872839343685702) (lf 3252619) (lf 3252619))) (node (node (lf 10846928735012546469894) (lf 6641602571436743295004) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13758972100) (lf 909801896485879816) (lf 13758972100) (lf 13758972100)) (node (lf 69827243499579) (lf 9224480004834669281302) (lf 69827243499579) (lf 69827243499579)) (lf 954852741401444376))) (node (node (node (lf 2483200005) (lf 900815593925050414) (lf 2483200005) (lf 2483200005)) (node (lf 103366442524820) (lf 9372062974519473537064) (lf 103366442524820) (lf 103366442524820)) (node (lf 2039961) (lf 1107963581577854990) (lf 2039961) (lf 2039961)) (node (lf 3277079) (lf 135247849472038) (lf 3277079) (lf 3277079))) (node (node (lf 87420906365067) (lf 1135020366734786638) (lf 87420906365067) (lf 87420906365067)) (node (lf 8389107741) (lf 7527172402059630149686) (lf 8389107741) (lf 8389107741)) (node (lf 7047028777) (lf 81366679339028) (lf 7047028777) (lf 7047028777)) (node (lf 3539273) (lf 1062964968028782634) (lf 3539273) (lf 3539273))) (node (node (lf 101715094446217) (lf 6862900447727854010392) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 945863679390810145) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1675407238955171892) (lf 1107967979624366102) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3416479) (lf 9076897073632771997770) (lf 3416479) (lf 3416479))) (node (node (lf 32438747504683) (lf 9371765730346996776988) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448841) (lf 1107960283042988040) (lf 5436448841) (lf 5436448841)) (node (lf 2072701) (lf 115454224187428) (lf 2072701) (lf 2072701)) (lf 954852741669879836))) (node (node (node (lf 1122313) (lf 927840490224205876) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 7527091331768779194412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 78072305238030) (lf 8389369947) (lf 8389369947)) (node (lf 3440927) (lf 1126008766681628710) (lf 3440927) (lf 3440927))) (node (node (lf 11812348046) (lf 1117024659922944112) (lf 11812348046) (lf 11812348046)) (node (lf 8523341883) (lf 9371864826031473524794) (lf 8523341883) (lf 8523341883)) (node (lf 1639378441600868396) (lf 1062930883167993876) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3424597) (lf 1062958370958917682) (lf 3424597) (lf 3424597))) (node (node (lf 119859250970762) (lf 6715425574329711493144) (lf 119859250970762) (lf 119859250970762)) (node (lf 40136939708425) (lf 7748272096877392019464) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 945838390623158294) (lf 8121147447) (lf 8121147447)) (lf 878288798419763216)) (node (node (lf 15839133869) (lf 7895963155152276619294) (lf 15839133869) (lf 15839133869)) (node (lf 51132995625029) (lf 1107960283043086344) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104597409980) (lf 909834881834975268) (lf 139104597409980) (lf 139104597409980)) (lf 954852741804097566))) (node (node (node (lf 110512261177481) (lf 1080963977066709046) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639529) (lf 9371864818334892130348) (lf 8120639529) (lf 8120639529)) (node (lf 8523603999) (lf 9224263827654508593166) (lf 8523603999) (lf 8523603999)) (node (lf 3260715) (lf 1108015258624950310) (lf 3260715) (lf 3260715))) (node (node (lf 954848893111279748) (lf 6641539514444890226704) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 17114325151) (lf 1098959680723755028) (lf 17114325151) (lf 17114325151)) (node (lf 17114734767) (lf 9002893894868871446548) (lf 17114734767) (lf 17114734767)) (node (lf 3359079) (lf 7748524331441874059332) (lf 3359079) (lf 3359079))) (node (node (lf 270365) (lf 7527172385566955733016) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 675614713312362504) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117028513516011702) (lf 7748524306153106620438) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 878287699444989976)) (node (node (lf 7583703087) (lf 6641602578033813061672) (lf 7583703087) (lf 7583703087)) (node (lf 14295802005) (lf 9076707886164538376200) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 1098989367538040868) (lf 3162371) (lf 3162371)) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 918841537910636588) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 675618012249899022) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326221) (lf 6979665958) (lf 3326221) (lf 3326221))) (node (node (lf 9887652997286160580612) (lf 1135017068199903304) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 16845889723) (lf 7896125296833490157620) (lf 16845889723) (lf 16845889723)) (node (lf 974953) (lf 81366410887188) (lf 974953) (lf 974953)) (node (lf 3473729) (lf 945864778902454314) (lf 3473729) (lf 3473729))) (node (node (lf 117659959279767) (lf 6641530511643681980440) (lf 117659959279767) (lf 117659959279767)) (node (lf 1728707) (lf 8657453094) (lf 1728707) (lf 1728707)) (node (lf 16846348531) (lf 9003074038853966594068) (lf 16846348531) (lf 16846348531)) (node (lf 3449251) (lf 1098987168515031110) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1098953083654012936) (lf 1695823) (lf 1695823)) (node (lf 1702429936633724986) (lf 108856349081636) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1116982327987077144))) (node (node (node (lf 13221568645) (lf 963865988708352046) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 6862999537914772619308) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 891790796242862094) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424537) (lf 945863679390810150) (lf 3424537) (lf 3424537))) (node (node (lf 113811198713999) (lf 1080980469741125716) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091067) (lf 9371846809433940754486) (lf 16980091067) (lf 16980091067)) (node (lf 66527500509225) (lf 945837291111497748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 134148204068906) (lf 3293515) (lf 3293515))) (node (node (lf 828746454143238280) (lf 7822131139562495524888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 43435608825863) (lf 108858631045153) (lf 43435608825863) (lf 43435608825863)) (node (lf 139104933028053) (lf 882787994900414486) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539325) (lf 9076897078030818508882) (lf 3539325) (lf 3539325))) (node (node (lf 1342097980676988938) (lf 7822320292945868685340) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7583965201) (lf 891787497708011528) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792889672658419804) (lf 135247849406500) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 756694358199435294))) (node (node (node (lf 22541666230281) (lf 981883685752750132) (lf 22541666230281) (lf 22541666230281)) (node (lf 135252682408119) (lf 7379535393577343860780) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241820701) (lf 882783596854001678) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 1098989367538040870) (lf 3227941) (lf 3227941))) (node (node (lf 29139004497941) (lf 1144052854756982908) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 9371927876426256826426) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091621) (lf 882786895388885012) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359067) (lf 115455700910130) (lf 3359067) (lf 3359067))) (node (node (lf 12617752724) (lf 7822230218754297856024) (lf 12617752724) (lf 12617752724)) (node (lf 12101532530700077023240) (lf 9076437670186895654920) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826975031351) (lf 1125982378402332694) (lf 69826975031351) (lf 69826975031351)) (lf 783715955024183312)) (node (node (lf 26941189349391) (lf 6641602572536254922782) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327672045637) (lf 7748515291257270468616) (lf 64327672045637) (lf 64327672045637)) (node (lf 115457138711704186634616894) (lf 1098986069003108388) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1116982328389730334))) (node (node (node (lf 900812294652502148) (lf 900822190994817082) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416639129) (lf 8043744281021662281772) (lf 12416639129) (lf 12416639129)) (node (lf 761937) (lf 1062927584633618446) (lf 761937) (lf 761937)) (node (lf 3162419) (lf 1126035154961088550) (lf 3162419) (lf 3162419))) (node (node (lf 1237015) (lf 8043492064049366286352) (lf 1237015) (lf 1237015)) (node (lf 499745) (lf 82470351675414) (lf 499745) (lf 499745)) (node (lf 17114456239) (lf 891794097059708948) (lf 17114456239) (lf 17114456239)) (node (lf 3342701) (lf 9224263857341322543172) (lf 3342701) (lf 3342701))) (node (node (lf 1315079681447624741) (lf 7822338305145354944536) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 13872528070710259515496) (lf 9224263832052555104278) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 774708756306296856)) (node (node (lf 7583703057) (lf 8855211866882985787432) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1062924286098735112) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 1098993765584617508) (lf 3260675) (lf 3260675)) (lf 954855490918711336)))) (node (node (node (node (lf 1089541) (lf 963864889196724268) (lf 1089541) (lf 1089541)) (node (lf 64324987412517) (lf 8043699242826365239336) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761481) (lf 675618016410648590) (lf 1761481) (lf 1761481)) (node (lf 3457297) (lf 137447141097510) (lf 3457297) (lf 3457297))) (node (node (lf 25839664226311) (lf 963882481382768716) (lf 25839664226311) (lf 25839664226311)) (node (lf 4094124077) (lf 8043744285419708792884) (lf 4094124077) (lf 4094124077)) (node (lf 974887) (lf 891794094777729044) (lf 974887) (lf 974887)) (node (lf 3178821) (lf 1107994367903711274) (lf 3178821) (lf 3178821))) (node (node (lf 10330428900450345598996) (lf 7822122132363240767512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1459208065542299652) (lf 115454224154657) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2007157) (lf 82465922514966) (lf 2007157) (lf 2007157)) (node (lf 3187075) (lf 9076897071433748742214) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128457) (lf 7527082315773431414812) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 74770146443272) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067229403) (lf 129749620146212) (lf 139105067229403) (lf 139105067229403)) (lf 878288799225069596))) (node (node (node (lf 2617319431) (lf 1135002774548742190) (lf 2617319431) (lf 2617319431)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844770185290) (lf 1062927584633077774) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3375389) (lf 1107993268392067110) (lf 3375389) (lf 3375389))) (node (node (lf 927837190414786698) (lf 981902377450422358) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 2056427) (lf 1107966880112754708) (lf 2056427) (lf 2056427)) (node (lf 3490127) (lf 1126035154961088554) (lf 3490127) (lf 3490127))) (node (node (lf 12550643851) (lf 7600815246673852039192) (lf 12550643851) (lf 12550643851)) (node (lf 5839052807) (lf 1108019656671526945) (lf 5839052807) (lf 5839052807)) (node (lf 139104664330421) (lf 82470351716374) (lf 139104664330421) (lf 139104664330421)) (node (lf 3441023) (lf 1126029657402867816) (lf 3441023) (lf 3441023))) (node (node (lf 26941055131685) (lf 9371864809538799108124) (lf 26941055131685) (lf 26941055131685)) (node (lf 185823237144659) (lf 1098953083654062088) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067245805) (lf 111055640870948) (lf 139105067245805) (lf 139105067245805)) (lf 783715955963707422))) (node (node (node (lf 79791760605864921497911300) (lf 1144013272338382900) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825655861) (lf 7896107278036934131756) (lf 3825655861) (lf 3825655861)) (node (lf 6376087631) (lf 7305793436785970806798) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 1098993765584617510) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 6346364587667236257808) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325103) (lf 8043735291414593568844) (lf 12819325103) (lf 12819325103)) (node (lf 139104127590605) (lf 1062930883168059412) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342687) (lf 134148204068914) (lf 3342687) (lf 3342687))) (node (node (lf 10551960982613844549654) (lf 7527091320773662916632) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 13490495625) (lf 666607514191822856) (lf 13490495625) (lf 13490495625)) (node (lf 136905775538359) (lf 1098960780235522070) (lf 136905775538359) (lf 136905775538359)) (lf 900827137522073616)) (node (node (lf 11142112670088899641358) (lf 6862999530218191224862) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12544308438262509764628) (lf 7748524298456525225992) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140204578889919) (lf 108858631045156) (lf 140204578889919) (lf 140204578889919)) (lf 774711505823563816))) (node (node (node (lf 352267) (lf 981886984287633466) (lf 352267) (lf 352267)) (node (lf 16711622837) (lf 7379517383576880857140) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 9076897040647423164430) (lf 1925349) (lf 1925349)) (node (lf 3326259) (lf 6979731498) (lf 3326259) (lf 3326259))) (node (node (lf 47832447000599) (lf 6641602564839673528336) (lf 47832447000599) (lf 47832447000599)) (node (lf 401441) (lf 8657453092) (lf 401441) (lf 401441)) (node (lf 139653681889454) (lf 909808495569223700) (lf 139653681889454) (lf 139653681889454)) (node (lf 3457393) (lf 9076743947946906239044) (lf 3457393) (lf 3457393))) (node (node (lf 30239724216359) (lf 6198817663272125448220) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 9002686722688942260232) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130805) (lf 9002956946363166375958) (lf 16712130805) (lf 16712130805)) (lf 810737553325326360)) (node (node (lf 16174686383) (lf 7527082322370501181480) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003799) (lf 9076897037348888281096) (lf 65426781003799) (lf 65426781003799)) (node (lf 3350935) (lf 135247849914404) (lf 3350935) (lf 3350935)) (lf 1080956280485314600)))) (node (node (node (node (lf 4630585349) (lf 1144008874291871788) (lf 4630585349) (lf 4630585349)) (node (lf 93089501971846011145191444) (lf 9371900844932887904296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2040021) (lf 891790796242845710) (lf 2040021) (lf 2040021)) (node (lf 3227925) (lf 115454224252966) (lf 3227925) (lf 3227925))) (node (node (lf 43433863536647) (lf 1135019267223158860) (lf 43433863536647) (lf 43433863536647)) (node (lf 4094074909) (lf 7527109351664846848054) (lf 4094074909) (lf 4094074909)) (node (lf 7584161865) (lf 1062930883167944724) (lf 7584161865) (lf 7584161865)) (node (lf 3342661) (lf 1062960569982205994) (lf 3342661) (lf 3342661))) (node (node (lf 10268893333) (lf 6198817661073102192664) (lf 10268893333) (lf 10268893333)) (node (lf 117111747289221) (lf 6979665953) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727329169461) (lf 909809593067274262) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309947) (lf 1062960569982451786) (lf 3309947) (lf 3309947))) (node (node (lf 101166882300040) (lf 6863008536317934354460) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465229) (lf 945830694041731080) (lf 5436465229) (lf 5436465229)) (node (lf 9372081034555501134042) (lf 3355787300) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 819744752848519196))) (node (node (node (lf 4764852231) (lf 900818892459933748) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258023) (lf 9150395803058917769260) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119115) (lf 78068681359374) (lf 16846119115) (lf 16846119115)) (node (lf 3490077) (lf 108858631045158) (lf 3490077) (lf 3490077))) (node (node (lf 3288473609) (lf 1144031964036055126) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 9371927874227233570870) (lf 1564735) (lf 1564735)) (node (lf 68727060930637) (lf 891794094777778196) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277139) (lf 1098986069003108402) (lf 3277139) (lf 3277139))) (node (node (lf 14698373279) (lf 6715389545532692463640) (lf 14698373279) (lf 14698373279)) (node (lf 117661570228418) (lf 639585916427550728) (lf 117661570228418) (lf 117661570228418)) (node (lf 9298262528114529304756) (lf 1125982378402299926) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 734170311808974864) (lf 9224480056511715786868) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 4094009381) (lf 6420223629252828135454) (lf 4094009381) (lf 4094009381)) (node (lf 1089988771796639938) (lf 891787497708077064) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139105000128748) (lf 134148203626532) (lf 139105000128748) (lf 139105000128748)) (lf 878304192522305566))) (node (node (node (lf 110510650499205) (lf 927841589735833654) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825639465) (lf 9371846803936382615596) (lf 3825639465) (lf 3825639465)) (node (lf 8523604055) (lf 7748524301755060109326) (lf 8523604055) (lf 8523604055)) (node (lf 3457321) (lf 134148204068902) (lf 3457321) (lf 3457321))) (node (node (lf 117110136316053) (lf 7379382255796850196496) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292319) (lf 81366276644884) (lf 12819292319) (lf 12819292319)) (node (lf 8855504637150434525356) (lf 7453367392674450538516) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473761) (lf 1108019656671526962) (lf 3473761) (lf 3473761))) (node (node (lf 12819095703) (lf 9371765728147973521432) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060747) (lf 7748299118475156291592) (lf 50032947060747) (lf 50032947060747)) (node (lf 140204310421687) (lf 882787997316579350) (lf 140204310421687) (lf 140204310421687)) (lf 963859940119330832)) (node (node (lf 1450033) (lf 7379517371482252951582) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 9076689871766028861448) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056895) (lf 1126008766681628708) (lf 1056895) (lf 1056895)) (lf 810740302842593320))) (node (node (node (lf 5033517067) (lf 918844286085726280) (lf 5033517067) (lf 5033517067)) (node (lf 9150418326558640242840) (lf 9371765743541136310324) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1925283) (lf 675621310784782356) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 891820483057057834) (lf 3424567) (lf 3424567))) (node (node (lf 10256777044238889312262) (lf 8043555114444149587984) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564849) (lf 6979616801) (lf 1564849) (lf 1564849)) (node (lf 13577380161132188794928) (lf 8707809040083765051412) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3178869) (lf 1126007667170279492) (lf 3178869) (lf 3178869))) (node (node (lf 2751782919) (lf 7895918118056491204636) (lf 2751782919) (lf 2751782919)) (node (lf 5436448837) (lf 74769609555976) (lf 5436448837) (lf 5436448837)) (node (lf 2056315) (lf 1107967979624923158) (lf 2056315) (lf 2056315)) (lf 900809545872900120)) (node (node (lf 11879653521) (lf 6863008542915004121128) (lf 11879653521) (lf 11879653521)) (node (lf 14430134471) (lf 666610813532012558) (lf 14430134471) (lf 14430134471)) (node (lf 3514795) (lf 1108019656671526948) (lf 3514795) (lf 3514795)) (lf 783720904101576748))))) (node (node (node (node (node (lf 141837671120900) (lf 900814494413422636) (lf 141837671120900) (lf 141837671120900)) (node (lf 168228903354419) (lf 7822320299542938452008) (lf 168228903354419) (lf 168228903354419)) (node (lf 16577650839) (lf 9076464695083194810382) (lf 16577650839) (lf 16577650839)) (node (lf 3178765) (lf 108856349114406) (lf 3178765) (lf 3178765))) (node (node (lf 5167620113) (lf 981894680869027912) (lf 5167620113) (lf 5167620113)) (node (lf 11585104751533025091634) (lf 7896107282434980642868) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15906676933) (lf 7748308132271480815636) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1107993268392067114) (lf 3375425) (lf 3375425))) (node (node (lf 100066162573463) (lf 6198808653873847435288) (lf 100066162573463) (lf 100066162573463)) (node (lf 1614019) (lf 2818883617) (lf 1614019) (lf 1614019)) (node (lf 16577896691) (lf 1098959680724336660) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 945864780378947654) (lf 3375481) (lf 3375481))) (node (node (lf 1384489) (lf 6715389547731715719196) (lf 1384489) (lf 1384489)) (node (lf 15839371466) (lf 945830694041714696) (lf 15839371466) (lf 15839371466)) (node (lf 1702429936701104218) (lf 2818883620) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 963859940656201752))) (node (node (node (lf 4630683653) (lf 918829992434565166) (lf 4630683653) (lf 4630683653)) (node (lf 134153036562613) (lf 6641611587432091074604) (lf 134153036562613) (lf 134153036562613)) (node (lf 1117010369560772760) (lf 78068144455694) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3326231) (lf 137447141163046) (lf 3326231) (lf 3326231))) (node (node (lf 113809185431691) (lf 1144027565989544014) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107381) (lf 7822320307239519846454) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642313) (lf 81367216209940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162443) (lf 1098993765584617514) (lf 3162443) (lf 3162443))) (node (node (lf 10268876937) (lf 7379409281792660979736) (lf 10268876937) (lf 10268876937)) (node (lf 8412670172895966150788) (lf 945863682545041476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104933028083) (lf 1125982378402283542) (lf 139104933028083) (lf 139104933028083)) (node (lf 3441021) (lf 1062964968028962898) (lf 3441021) (lf 3441021))) (node (node (lf 25841543503883) (lf 7379535384781250838556) (lf 25841543503883) (lf 25841543503883)) (node (lf 5436448785) (lf 1125974681820905480) (lf 5436448785) (lf 5436448785)) (node (lf 68727732084845) (lf 6979665956) (lf 68727732084845) (lf 68727732084845)) (lf 963859940924637212))) (node (node (node (lf 22541129293831) (lf 954862087988478004) (lf 22541129293831) (lf 22541129293831)) (node (lf 135802102669463) (lf 7822239236948668891180) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 1098956382188945422) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 945866977925742630) (lf 3490079) (lf 3490079))) (node (node (lf 96766755192968) (lf 1135039058432458864) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228309039) (lf 9371900854828492554298) (lf 4228309039) (lf 4228309039)) (node (lf 1639371844329504812) (lf 1098959680723828756) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3359063) (lf 1098987168514752562) (lf 3359063) (lf 3359063))) (node (node (lf 1286173) (lf 6862999526919656341528) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 639585920856735752) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528440148023) (lf 82470351749142) (lf 66528440148023) (lf 66528440148023)) (lf 756694357259911184)) (node (node (lf 15839232173) (lf 8043537107742221467678) (lf 15839232173) (lf 15839232173)) (node (lf 64327135158341) (lf 1125974681821003784) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089087) (lf 945863679390810148) (lf 2089087) (lf 2089087)) (lf 963859941058854942))) (node (node (node (lf 756688309946753156) (lf 1116992774085738550) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639513) (lf 7896161321232462676012) (lf 8120639513) (lf 8120639513)) (node (lf 105785658223678075989245982) (lf 909805197034340366) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 1126029657402867750) (lf 3309867) (lf 3309867))) (node (node (lf 954862087519273109) (lf 6862900443329807499280) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9371806279240076607646) (lf 1098959681596850196) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16174932143) (lf 9076680871163843870740) (lf 16174932143) (lf 16174932143)) (node (lf 3178861) (lf 891820485338775620) (lf 3178861) (lf 3178861))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 8634004080183119200394) (lf 675614713446580232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144050111280234678) (lf 891795196571336726) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 734173610880778264)) (node (node (lf 3288703017) (lf 7527046293573482151976) (lf 3288703017) (lf 3288703017)) (node (lf 16443416725) (lf 9224281838754483224584) (lf 16443416725) (lf 16443416725)) (node (lf 3195139) (lf 1107996566926999588) (lf 3195139) (lf 3195139)) (lf 918826693899681832)))) (node (node (node (node (lf 1335435) (lf 927836092177694764) (lf 1335435) (lf 1335435)) (node (lf 31339638579237) (lf 7600977385056530694184) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 675618012786769934) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 129749620178982) (lf 3244303) (lf 3244303))) (node (node (lf 9887797121270329458692) (lf 1144024267454660680) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 137451705696443) (lf 9371864822732938641460) (lf 137451705696443) (lf 137451705696443)) (node (lf 860231) (lf 81366679322644) (lf 860231) (lf 860231)) (node (lf 3506497) (lf 108858631045162) (lf 3506497) (lf 3506497))) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 107756703236129) (lf 1613893) (lf 1613893)) (node (lf 16577880275) (lf 9076861015148939018260) (lf 16577880275) (lf 16577880275)) (node (lf 3473785) (lf 1107994367903989830) (lf 3473785) (lf 3473785))) (node (node (lf 57727112241189) (lf 7895981168451274506268) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 1107960283042971656) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204713140467) (lf 111055640772644) (lf 140204713140467) (lf 140204713140467)) (lf 1134996726496591896))) (node (node (node (lf 13221666949) (lf 981880387217866798) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 7379508371979579588652) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 909805195020779534) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473689) (lf 107759119400998) (lf 3473689) (lf 3473689))) (node (node (lf 113811198828687) (lf 1117009266760155220) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 7600977392753112088630) (lf 12685058221) (lf 12685058221)) (node (lf 1941739) (lf 81370840088596) (lf 1941739) (lf 1941739)) (node (lf 3342667) (lf 135247849914410) (lf 3342667) (lf 3342667))) (node (node (lf 10671595659) (lf 7895918115857467949080) (lf 10671595659) (lf 10671595659)) (node (lf 5839069255) (lf 1107994367903711265) (lf 5839069255) (lf 5839069255)) (node (lf 139104933028021) (lf 891795194289373206) (lf 139104933028021) (lf 139104933028021)) (node (lf 3359103) (lf 9224480037820018114642) (lf 3359103) (lf 3359103))) (node (node (lf 1342104577746755594) (lf 9371846795140289593372) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1728595) (lf 909801896485928968) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 137447141097508) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878294296917508126))) (node (node (node (lf 40133852274697) (lf 1080962877555081268) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252279746710) (lf 7527109346167288709164) (lf 135252279746710) (lf 135252279746710)) (node (lf 6241755165) (lf 891790796242960398) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 1107996566926999590) (lf 3260709) (lf 3260709))) (node (node (lf 46731190542357) (lf 5756068777307456864272) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 8855365006862502707272) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091597) (lf 891794094777843732) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391835) (lf 1098993765584617522) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 7896017195049270280216) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 9224011622776840503304) (lf 13490512069) (lf 13490512069)) (node (lf 7986667575) (lf 891795194289471510) (lf 7986667575) (lf 7986667575)) (lf 810737552788455440)) (node (node (lf 34637770743847) (lf 7600833264370896437278) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135043605) (lf 882780300735184904) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093889002893577273406) (lf 1107993268392067108) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 1134996726899245086))) (node (node (node (lf 900812294652559497) (lf 927843788759089210) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622839) (lf 9371909854331165917228) (lf 16711622839) (lf 16711622839)) (node (lf 761889) (lf 1098956382189453326) (lf 761889) (lf 761889)) (node (lf 3227955) (lf 108856349179946) (lf 3227955) (lf 3227955))) (node (node (lf 30238650343447) (lf 9297870661063897497616) (lf 30238650343447) (lf 30238650343447)) (node (lf 466993) (lf 2550431777) (lf 466993) (lf 466993)) (node (lf 139654084772046) (lf 8707754996888236507156) (lf 139654084772046) (lf 139654084772046)) (node (lf 3285391) (lf 7748542345840383574084) (lf 3285391) (lf 3285391))) (node (node (lf 1315075283132653572) (lf 9371864807339775852568) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 13872528070710259515448) (lf 7748542320551616135190) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878296495538143256)) (node (node (lf 11879702701) (lf 7379481348182792060968) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907539) (lf 1098953083654569992) (lf 65427317907539) (lf 65427317907539)) (node (lf 3293443) (lf 1108000964973576228) (lf 3293443) (lf 3293443)) (lf 954870334661230632)))) (node (node (node (node (lf 73733) (lf 1080958479508570156) (lf 73733) (lf 73733)) (node (lf 64324987412501) (lf 9371864816135868874792) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040023) (lf 9076473702282449567758) (lf 2040023) (lf 2040023)) (node (lf 3490065) (lf 107756703334438) (lf 3490065) (lf 3490065))) (node (node (lf 25840603766799) (lf 981896879892283468) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 9371909858729212428340) (lf 4094124061) (lf 4094124061)) (node (lf 581671) (lf 909808493555646484) (lf 581671) (lf 581671)) (node (lf 3227973) (lf 1126008766681628714) (lf 3227973) (lf 3227973))) (node (node (lf 10330428900450345598984) (lf 7895909108658213191704) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459212463588810756) (lf 6979633185) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 68727597867093) (lf 82466190950422) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 9224471024023693590598) (lf 3219847) (lf 3219847))) (node (node (lf 89462576903014139050622984) (lf 7822230220953321111580) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13893197967) (lf 882780298319020040) (lf 13893197967) (lf 13893197967)) (node (lf 139105067229371) (lf 134148203528228) (lf 139105067229371) (lf 139105067229371)) (lf 756694358065217564))) (node (node (node (lf 4764803079) (lf 1144009973803499566) (lf 4764803079) (lf 4764803079)) (node (lf 34638307680295) (lf 7896017206044386557996) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003407855819) (lf 1098956382188912654) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 1126007667169984550) (lf 3391773) (lf 3391773))) (node (node (lf 927837191354310794) (lf 1080981569252753494) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16980091053) (lf 9371900852629469298742) (lf 16980091053) (lf 16980091053)) (node (lf 1925323) (lf 1125981278890672148) (lf 1925323) (lf 1925323)) (node (lf 3539279) (lf 891820483057057842) (lf 3539279) (lf 3539279))) (node (node (lf 14698127499) (lf 7895963151853741735960) (lf 14698127499) (lf 14698127499)) (node (lf 963883583378350274) (lf 1108019657409740916) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 9298276040563618513108) (lf 1062931982679588886) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3473791) (lf 1108019656671527016) (lf 3473791) (lf 3473791))) (node (node (lf 3020251173) (lf 7896161312436369653788) (lf 3020251173) (lf 3020251173)) (node (lf 185823505580115) (lf 1107960283043020808) (lf 185823505580115) (lf 185823505580115)) (node (lf 139105067245757) (lf 115454224252964) (lf 139105067245757) (lf 139105067245757)) (lf 810737553727979550))) (node (node (node (lf 79791760605869319544422404) (lf 837769597188259894) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825655849) (lf 8043681230626878980140) (lf 3825655849) (lf 3825655849)) (node (lf 8523604059) (lf 7748515294555805351950) (lf 8523604059) (lf 8523604059)) (node (lf 3309863) (lf 1108000964973576230) (lf 3309863) (lf 3309863))) (node (node (lf 10182981059645284720644) (lf 6420151563962208682000) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819325087) (lf 9371900864724097204300) (lf 12819325087) (lf 12819325087)) (node (lf 139104127393965) (lf 1098959680723894292) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375457) (lf 135247849914418) (lf 3375457) (lf 3375457))) (node (node (lf 10551960982613844549646) (lf 7822239225953552613400) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 110514207752328) (lf 666607514997129224) (lf 110514207752328) (lf 110514207752328)) (node (lf 140204444672183) (lf 1107967979624480790) (lf 140204444672183) (lf 140204444672183)) (lf 918823943845543952)) (node (node (lf 11879702671) (lf 7379508364282998194206) (lf 11879702671) (lf 11879702671)) (node (lf 14295916741) (lf 891787499989942280) (lf 14295916741) (lf 14295916741)) (node (lf 17114816703) (lf 1062958370958917668) (lf 17114816703) (lf 17114816703)) (lf 878296496611885096))) (node (node (node (lf 614411) (lf 1116994973108994106) (lf 614411) (lf 614411)) (node (lf 12416524441) (lf 7527091336166825705524) (lf 12416524441) (lf 12416524441)) (node (lf 1990885) (lf 9224470993237368012814) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 134148203626538) (lf 3391797) (lf 3391797))) (node (node (lf 30238650327047) (lf 6862963493724590800912) (lf 30238650327047) (lf 30238650327047)) (node (lf 96718788214909369626001440) (lf 107756703219745) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1974385) (lf 9002920916466635718676) (lf 1974385) (lf 1974385)) (node (lf 3482023) (lf 1062957271447568452) (lf 3482023) (lf 3482023))) (node (node (lf 25841275035655) (lf 6346391615862070296604) (lf 25841275035655) (lf 25841275035655)) (node (lf 5167996997) (lf 9076473698983914684424) (lf 5167996997) (lf 5167996997)) (node (lf 16712130745) (lf 9076743922658138800150) (lf 16712130745) (lf 16712130745)) (lf 819744752580083736)) (node (node (lf 11879686313) (lf 7822230227550390878248) (lf 11879686313) (lf 11879686313)) (node (lf 65426780905495) (lf 9224470989938833129480) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 137447141605412) (lf 3416479) (lf 3416479)) (lf 1116985077504344104)))) (node (node (node (node (lf 172037) (lf 810743601377476654) (lf 172037) (lf 172037)) (node (lf 93091568025198314593337364) (lf 8043744278822639026216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745049) (lf 945833992576598030) (lf 1745049) (lf 1745049)) (node (lf 3277077) (lf 6979731494) (lf 3277077) (lf 3277077))) (node (node (lf 43433863667727) (lf 1144026466477916236) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 7822257256844736544822) (lf 8389107765) (lf 8389107765)) (node (lf 7584161833) (lf 1098959680723779604) (lf 7584161833) (lf 7584161833)) (node (lf 3424585) (lf 1098989367538040874) (lf 3424585) (lf 3424585))) (node (node (lf 101715094462601) (lf 6346391613663047041048) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172896167502018) (lf 8657895466) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1675407239156768852) (lf 945838390623109142) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3342715) (lf 1098989367538286666) (lf 3342715) (lf 3342715))) (node (node (lf 12349472937) (lf 7379517370382741323804) (lf 12349472937) (lf 12349472937)) (node (lf 5436465225) (lf 74773770321928) (lf 5436465225) (lf 5436465225)) (node (lf 9372081034555501134010) (lf 107756703268900) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 900809546141335580))) (node (node (node (lf 2617434119) (lf 900827139937992756) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 9297969755648862617644) (lf 65424633258007) (lf 65424633258007)) (node (lf 137453652033738) (lf 891790796242894862) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522845) (lf 1062958370958917670) (lf 3522845) (lf 3522845))) (node (node (lf 5435957257) (lf 1117012565295038554) (lf 5435957257) (lf 5435957257)) (node (lf 4228341815) (lf 7896107285733515526202) (lf 4228341815) (lf 4228341815)) (node (lf 68727060930605) (lf 909808493555695636) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293523) (lf 1107993268392067122) (lf 3293523) (lf 3293523))) (node (node (lf 102265185861770) (lf 7379472332187444281368) (lf 102265185861770) (lf 102265185861770)) (node (lf 1646665) (lf 639585916695986184) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 82466727870486) (lf 2023543) (lf 2023543)) (lf 878285499884830736)) (node (node (lf 7315234853) (lf 6862945487022662680606) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970819895490) (lf 74773770420232) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1139548161054703804) (lf 135247849472036) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 900809546275553310))) (node (node (node (lf 92919001325701) (lf 954863187500105782) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825639449) (lf 7822338316140471222316) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 891790798524825614) (lf 6376054815) (lf 6376054815)) (node (lf 3522857) (lf 135247849914406) (lf 3522857) (lf 3522857))) (node (node (lf 117108525670533) (lf 5829873768000938803216) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325175) (lf 81366410862612) (lf 17114325175) (lf 17114325175)) (node (lf 9298226494919463764140) (lf 7748515297854340235284) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490145) (lf 1126034055449444402) (lf 3490145) (lf 3490145))) (node (node (lf 12819095695) (lf 7822257240352062128152) (lf 12819095695) (lf 12819095695)) (node (lf 1486230763086635018) (lf 666607518621007880) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140204310192311) (lf 9002893895968383074326) (lf 140204310192311) (lf 140204310192311)) (lf 1116982327450206224)) (node (node (lf 3288719405) (lf 7527091324072197799966) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 9224263824355973709832) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056893) (lf 945866977925742628) (lf 1056893) (lf 1056893)) (lf 819747502097350696))) (node (node (node (lf 1171595) (lf 918844288233209928) (lf 1171595) (lf 1171595)) (node (lf 1531963) (lf 7379535397975390371892) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 675621311321653268) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 909834881834975274) (lf 3522871) (lf 3522871))) (node (node (lf 10256777044239291965446) (lf 8855211853688846254096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548473) (lf 129749620129825) (lf 1548473) (lf 1548473)) (node (lf 13577380161131920359472) (lf 9002956945263654748180) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3277173) (lf 9224480030123436720196) (lf 3277173) (lf 3277173))) (node (node (lf 3691372583) (lf 8855148809891132719132) (lf 3691372583) (lf 3691372583)) (node (lf 7315497029) (lf 74770146426888) (lf 7315497029) (lf 7315497029)) (node (lf 69827377979483) (lf 1125982378402840598) (lf 69827377979483) (lf 69827377979483)) (lf 900827138058944536)) (node (node (lf 16174686377) (lf 7379517376979811090472) (lf 16174686377) (lf 16174686377)) (node (lf 16577650899) (lf 7305577264003856629774) (lf 16577650899) (lf 16577650899)) (node (lf 3547567) (lf 1126034055449444388) (lf 3547567) (lf 3547567)) (lf 810742501865848876))))))
set_option maxRecDepth 524288 in
private def p32769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ca1f7cb19162e06e403e81cd07de17bc36986510cce06bc140820505ee17a432ec68b0cb71c3432d45ef8bde2c6a2f4c17302da006c0cc43ef83721aa435687050da617a432686670d7e06bc140820505ee05b4346865d03310de60e48493091a38f425a83ef06f230cc03f8399016a13cc100850486f30c24348842d085201f40dc905105060a0413f81cd0d7a0c2458c8b17163617bc369837896370c2435f8b9f06f60d7c1c6809d0672001c1a880291c5d1afe00d8031000d0de633986eb040e083c10a821306f2131c7fd835e8d7b12d458d469187721af435f86ef0da61aac3398f55040e0db41ba8215042638bc72e904d195d0fbe03e81b920a20a0c25a830916322c5c1f683ef067a0e341cc8c33039a1a44214904ea0a3082c33881aea09f0e340dc807d04fe0a0458d8fad86f60d7a58dcb190d521ab438286d30cde1bac103820f042a084c72e83790a12132456fc5a50b411a461b186a90d5a1c14369866f0d761bac10383b70422083c10a821305ee1a44349872d06f2132422585ae86f30de456f44f789ee0e342794adf86da0dc41ba8adf161f0bdc2398fad0d212b7e5878b1b15be413624483e920151a1e34382f6a0970bdc34986909f3b082c0d886719f3a19c2824c15b0165411e1cc833ca08b056c7f2504387323d5e03f8f56a0831bc4335c7310cd517b62f680068c231b4c308503f88720daa38dc6ef0e3510c621885cd0da21b8439c4f838b1a3e0c1dc4f9b82b604327abc15b016d183e03e8f9a8a67028c0038f570c1d14a62948533090540f615a814ca077178c0f584ab0a0140e6158814ca06f07e40624125824a03a281ac201018d40ce15c85c289ff178c27f50318a6a1702817c2a50b6140b63208628a053121c1914fd5895e13d2344c29f0bbe077c2618fd50d1240a20a4c165052e0522815c0f1022940a62ef844b0a3a16ca813c2150436333a352c50b061a0f841df461588e6185408a4325805e004a190c321064a121c1c346198c321a4c35250258df2185e3708616a047059c1338115202215ca2fec451054a17f2810c72b0c7b1b8431e501f8a0e120a80ec35100d91a2639186888c93122424145ff8bfe19222fbc1650bed406e0b28267019e17da80cc1c109b53fc615284510b5e3fc42b7501782ca052232ec6f70cb9405617b81170d1618b6386862c9f9f1a2c17b467f9f9e0bda122c713048a17fc33f467b8e6219ea809c2670ade0464808c7110c631b84318500f8102004a806c4af09dd3fae23986158c5a1c3436d45fb8bf618522fec5b30e5617f431e81488c831cc432046c59fd61b12805c02f064d40261da8f65040d401e0158012a00b10bc7f3500381c214da800cffd06293ffe18c8ffd9fda05c27fdc3a11f0d18de18a8fed02dd18ae31b87250c551bd62fd86f49ff31c3c350c6f70d41197e2ff865e9fef007418a45f7823218ac2fb863702913fd60f683ad0a013fce15284510ae616cc7f8c7090e471c943914fef80520c6434e865302e53fb6328869b8da61a6a7f5c70d0e4d18ce2ff86329fd301ec1af4fe7850a3d9a7f2c07f02893f8e1dc8fe1800e1af437785ec9fbf056c0a04fdd88160cf27edc07f00253d0e10d8f429fb310bc1db4fd7894a0c5a7eac2c704aa0bda7e9c5e104b60b1c2a38fd185ee15c47e7c5f90d1504d609a80129f6311cc7d883d48e5f1774220858508e61cbc2e64fcd88e63e2c397c6770dad04de09b80128c0318043978f8a9f7709842f08fba9f971cbc39887209f770a4c2c28fba9f930b6c1254fc786060bec0ed4fc5860e3ee41b2841b064d3f0e2868f929f831a2417b4fbf86ca0e1a7dec30706493eee2e68fab9f560bda7dcc34f07353ede11d8cb49f6b14342b049738bba17844b94fb3850a082a7d6c5ff0dc528962ee85e114491c2e1658fac8bf317e438543d18882114c1e8421d857e08721e8c3b108e60f447d8c6d90d871c9436146df8bfa1b7c2394faf9bb60fcc6f74fad84aa153417b8f8b1f571a1c33bc7310e5d08761498255040a0bdc10e86770e4a1a227d4c4b109bd3e9e0fb82af038119e638686789f4b14342414fa3855e089a7d0c2af03ee0c127cfc30900253e7637786649f370d7c7a7cf4f035d3e6624384829f2f0edc1b08f959eea1aea2e8c5dd08ba1742340c7310d013e4e25a84829f23174c2b3433786120cda7c7c5d3096a13ba7c6c5dd08c217427c5c5dd0ba13e2639286369f0f178c27f82f70dea1bdc3464f858bbe178c2624f838d761c6638287188d8f1cc4363433d86120cf27c0c3b70be31afc29285f10e011b9e38a86e68c4b1bbc3124f7f9eb20d8a7bec5e9000d3dee03e83631e9e06c2334c07903a206c22fac5f50cd13de63338f77800e17c42f74f758e0a1aa2331c02902e517ae331816f0bd61932329c5f50ca53dce32586609ee31a5435c4f45800e3d140b9461b8e2a186a7b7c23d07e23d9a7b6c2091eca0eda7b5c6d30d7d3da637786bc9ecf0ee41058f658d7e1b4c3394f63847a082a7b0c66d0c971c543254f5f842a0822303c7150c0d3d7637786709eb70d847acc0070d523d5e38285e89eab01f41b04f53805205ba7a8cf4b06293d3e3338f4d8da61ab27a5c6a70d2b1c5434a4f4982e23d1e0038f458c961c542f24f43804a05ca7a0c7050cc5195638b86549e7f0ea40f584ab09fd) (ReplayFast.packedGroup 6 0x1836048860d0d5d43a614c85af21cf1c8c7e050e586ea0c641b083c320e1438e7bc81aea1c3026c06050df807242e286ec40b21b710ec84e50d9861a3f6a86bc07f02851a8e35182f6a1ab00c485c50d38a1214d42d050d1847a081a867c3c7196542661e3831386261a5c7ba835f071a426419e40ff829e03fa82ac03520a943367d585ce9fef0d2c7fb50cb9eea0d82864c4f3040202d2853c495214d431e0a3809086270c4c19f833b21330fb484c50c58376023a861c3b521830cfc1f6833aa17f00745bd50bd86320f0c1df50bb86ea0c6285ccf7d212e3dd47c250b7841642d67ae85eca16742cc00e8019192542ce5c0802716a542c67a3816ea15f168c2ce82ad0b89420615985c4a0e310a41df4fb9887614441df4b158c9a3d040d74671835e19c4104425186a20cea127c25105f6093a588c42906da3d520b6c49502d913de0e88b3a82db05b4382434988520efc1e18233a0d20c620b6c16d00fa06e47dc83750052124c24a848d162a2c4c58884b509ee41c4326869702e605bc18c83490cce19847a686e706be0d84263839f08aa110411983ee869309741ba81b900fa06bc0d68293058242040f086a704720d7c1b0834908aa11045874b1580fa00a41ba90ab162a06e401484b520e20cfc856c3fd06752c560dc807d035a06bc0148375162a12d484090710d4e3e12855c6670d363d3418a8f859f0a0d7a854c23d16d53ee624a8fb9214f124c2468e3ca14300946544fb9a1423ee2852c415067142861fe90a0a147123471750a182da12542468e509f730d647dc509f87ba0ef284ec51107813ee624a848d067a0cec71783991f71426e110853aa1330ed435d86b91eea1a541af8f850625425e8348314a12b00cc00c85eca1270d8c7ca83b6a12300645c6508f896a1922846c3cb0769422e7ca8362a113184433350879fc20ed2842c315011e420e306869ca1030b04014864b0d2a1b9c0b9816f062a131c149825d03c20ea47c3507f84ce2c3a809c18d2025410682081d4a0fb00dc5b3507b80363fd283cc64705ed41de3418fc0a0e30dd48385075823641ce015806ca0e30c5427b8696a0df3d2c1af506d8052006c5cb506b842a081a834c695000d419e126906584da04220b6c4bb092a05b2831c1b902e541860e881ac8e2b1c542e7505f8ad6148a82ec111003200cc07e905b8c4a17b282cc0311eed415e7bb8673040d415600c85f2a0a7056c058504d85164132827c217040d41361468304a0871094074503f8572053281dc709205f1c8c2d7502b8d5219b27fbc3751fed40a605d808ea04706e480d501d87e20fd468d501b8326404e00d816ea0170d8c1f6838d06793fee19c86bb071a3dd41b14ff580663dda7f9cf6b0ca13fc630586669f930e6419c44f780fa3d047ba86ad035a0d7c26381c909ed3eee10980250e5d3e861e5821720113e1619f838d06713cfe0d686611637192c38b4adf806202ec00b8f7d0c12023a398c2150e5f081c392cf6102e51c5e010816e8c930c1c28486488e2b1b7c39c470d83760dec264416d82da1c162468d928dff0ed437bcf7106311a4628e82088c1f13d4214838d06c505b60b6848d1c3d0e86010817282db05b41bcc48d1cb508ce37a869082db01f42be81b906f208fc11981ad0cce19847b5864b0dce3e14249854f091a0ed41dc8e3d162e34d4220842d02da081410a82130422397465786f70c1e132426385af07421bf636f872a82db05b40b981870052009400d8e2f195e2e7c08d86d2846708cc1bcc1b900fa15f41bc9051035a09fc33386610cca3d343738f5d040e123410a82131cba32bc25a85090dee0d84264842915bd1bde1b683751c5e1bbe1f484890bd11ba6162872e8dcb0b147dd4321860e0c82371c5df1fe11b862ef8ff28dbb178480946db84d63f2236cc44d203517f60b285fc8daf020c81f41258056049236ac5e120451b4e016901c8da3059c81546cf8bbe40ba349c2711f4115ce2f085728ae317842b8456d8bc215b22e6c5dd0b99173e2ee85ce8b9717742e5456f8bc215ba27dc5e309f513e62f184f88a03178c280411982ce0462089c167022504560b38114822f059c08b45af8bbe16ba2d9c5df0b6516b62ef85ac8b63177c2d844fd8bc613f231fc6930c7d1ad637086d08d471b8435a46858dc21a8a323c6e10c8d17ce34285f28ceb1a1433a46278d0a189a311c6850c451836342860c8c0b1a1430246218da61882305c6d30c151ace37b86b28d971c34365469f8e1a1a7a33ec70d0cf91b3639286ce8d071c9434144998e62126235fc7310d991af637786fe8c3f1bbc30f46ad8e0a1ba2304c7050c11180e38b86028d531c5437e44998dca1262239c6e308e51a4636e84728d1f1b6c239468d8db211ca2f2c6d708e5119e36a846685ef1a3c17b40078bca001a2f9c5f3000d179e2f380068863177c22b857f088a10c20a9c16302a505560b1815482af058c0ab415182c60542060c169018105660b181588d170ea481d465d860e40a20a4c447029117be2f18ff48bd30c1c8054323860e0c8a1b3c30b06cd0c9e1838326877b0c341de43bb861a0eea1f7c5e31e7d0c7e183831e86770c2419d433986120ce21dfc30d077d0f0618683c086d70c2c1b5436986160da211cc1990cba0bda119c233047e08e40e48493091a38f469a83ef2086)) (q (ReplayFast.packedGroup 6 0x3dac861d0c3062d48ce24a9232a4db102c19d526ba4861ae2934c18f031a2d1a933c22705620392932c34b03263ff2931c2a7044d490e0149242a42705cc26486ad0c9931a6634921318593d967b283b4a4c30d147fe525f892e317285ad0b5041149761a29096a4370b4c1824c01a436300292cc47724b1496e1a9833aa4b30ff492bd19b077949562e9859c94f70cac60849d394f6274c0788944a4a72a044ea80f1128d493e92789db01de253a928c50309dd493e07c80f5124549361708160a49707cc0635245a48a30141098c52a4930cc47bb524782e2448e891864e8e2717fc3895245842a086c5fe52438c961a543548171062e12b4291502ba0561492920c5d30ac53f5e014864b0d2a3f5c888523f891e31ba91ec2bf047148ee8088118a473009c91bc6c10d3a0ed41978316a46b48d424a848d186548d661c9233892231c2918c401077910de21b91bea45f30bc633c49118cd48b6325866d1ebd48ae60d8491184148a61ae83b6a44f05ec103512d842a44b2912c49118a1488e142922183723dcc392521f845a3e42623c215188d31a624b920c980330041e78c68a43b07d40ed516586ce0dac1b6842922ca445290dc3c70792301290bc429242d48661c9917ea42f0db41b45215892e484e2488c5ea4234834616520f9fc20eda906c48f186541fe0b3907e8e171774385501582ce40527e8c1671fa1421603b9084814701e4051422b80ea08aa374c4570dd11b9622b86e4a3c3059c8f04fc185263f02862c07521891b760b386dca3b300848ec5029802e40a28aec25f22b917f62ef85fca41714bc8ff51a988a246a28e8c4b323a1068e244802f07d23ef20d0c1a3060606828cec03d23393e462868f90a2c714348b146d7861a1b5a367c4510d9d482617285daa40f0b940b0518985b24622902c01d06960c5a901c2fd0606092a900c4a70ae147fe15985c0a3fb07bc0ed4597855a165c2e051fb83ca13fa8fcc1f123ef0b6c0ed51f586060c0411251f384ce15c28f8c40f067547be0118232a02b099c80a51ed899a120a27ec3ad09f947ae25790fa8be308542f883b4a3d3174c2d14f71872e3dc227ec1ed09f9479e0278a4ca3cb3de487a4f959f2a0d827e8c2671fa143fe87f9016a29311948a4503ba07615ca33dc67b0485478e34786cb07f147862f08267224e15c28efc339067a0cfc1f69198a3bb476c64f83c91b99476e1e383cb192547660db816ea0c301e4830497982ca05a40b188df00c625e2046c16502d201d404651d79646085458151d58a2e15ba8e9c1f9019147461c083688e4b06e439281aea39f06bc7b9cf7302e547361578224a1f7141c87d51cb856e07bc0e040a3814606c28e4c4b10a1216d42d04f4f80ea06ec1bd8f4ea38f0f0c07551c5838a202a7efc0091fbd470e25c90aea3830d3c7de51bf8a2242748dec413077d46ee1e483b687770f6c20083ba9ee312dc1b54717837e1c5a1d9c3c71ee20eca8dcc3c922d146de001918c9f4308ec7d051b5831a18da392c0030e4a08228d9c50509e546c61098208a35f405c0aa86410c6946b608a862d1f9d46ae23282d102ad46a615285ae838f01fc0ad9118838b071418081c6a10b0ddc84251a7882a01b28d2c1ed075a13fa8d1c097059a05628d0c36f06e61a3a8cfc2670add467601d80311731466e20d8413067546661da8f719ee20c5a818c2b320613e9625c8fa4a32f12dc1cb8366a32b0fcc1da51938a3235528c8c1f3015a03128c7c343062946361e39168a317141427851898b36176a8c3c2df0bb54616277918389ea46060fa8504a2ff0ce420a833ca2fb0ddc18a517b84da092a8bcc34b062945de05d8054a2eb3b0c1a28ebaa2e7158c20b85668c0b181434e51718222015a8b7c42f06c63e567ca83b8a2db1a5c7ba8fe8a2d70b74082816081730e3405c80b4a2d3459418c516780f217ca8b2cf71076d458e2e98560a2c313bc05684f0a2bf103428783bca2bb033408a4fc1857e09547e0515b85be157c2ed50f3870243ca8acc2b709ae170a8abc2010191455620a84230215454e015814ca2a3103c19e4ff18c560452115c1bb218a3fc487a422984560bfc114514f9ed61c027fec0291ffa0c5a8a6c1bb21e9452e3fc87f5097e1f528a4c2d10b9d451e1e386fea28b19dc2e75143887605028a0c1390b3d44fe23e847f227b167409e859ea277099c2b8913989fe44de37a870ea26b051c30d80d8a22f0d8c1c69117067944ce38c8f41035e130c2c5513183ca0eb4897c4ff204a0302896c23b040d412603f9048a257102c1e046198c320d32888c025222144a60148314a24f17e43475125867e0c5a891cf5d040d448603e8f4f9e9e3d5288fcf8b223b1ce43238154814301e405050898d5a131a308c6110ca1028e84480a2a23710e41e05119829a04fa88bc3ed077144560148318a22709fc7bd5111843605c2887cf4d1ea918de0148636a21b3dc41da510b80523d4287dc48509053d2e18a8f4b21f544262578482a20f1a5418b51059ef206c2881c0291ffd0ece1e383b2a203017406450ff8dea18ea87ec42f077143ee03e835ea1f30d9421f50f78afe1b8a814c07320512b7e0398adea1670c3c01490b2963706dc58d50f580ea06b2828c075050a4142879c4b306cd43c616d90ef84da0932876c1f3019143ae01a803f16dd) (ReplayFast.packedGroup 6 0x195c80981a50309023604693c1047606340198ff523be194432b9013030a06947474b1380f2179c99b865503a206140b59060811b020c0468b13243236329a2c27f029e0512589c08d16260c2c009847f08fa486460e8da100f2477c24a827f050a376c9a28ddc811b2c4c90c93c3185a381c01c807301194f0e747803f00ea0232589d17f16264f0603a8e8e962745fc9e08e8f1baa0236003864b1efa3d0430481b72586476404690f5035e083c10881e102f20b045898238a78300fc71e53bf83a23e729decb99277712445eb53b99c26123470653b79c9e3c862488f20a76b16d42ce51778696064c8bb53b39c7a123472153b189223aba9d7c4911e714eb62488f0ea75736542428d96a75300ac5cc53a7892231129d2c4911d594e8e7a39012a7430c248035337807e4cda90bc6c10d3a485a974c6c10d3a4ba2807c30b201d3ea62da8fa8a73f00ec608539d8926123c75752ff9d2a1234747519980524662950c4b925fd48ee25c92a09ecb48ec2b942898d020a227b1c3f11eca3d8a9cdc4130ac94e6603b8e8a81f7058c0b380faa72f0dfc72d5121837210bc1ba9120a72b123c730539389223c42940c4b7203d1bde1cb86f68a9f153c2a4928104154e4628393479eba1c6c10493470b154e3e24b8cf2a71b16d426c538b878e424a9c4c1fd018d4a06940858ca70f00e49c2c07b1eed4e0e2468e56a70312447955227a44e4a7a9bfc26b04994df62488df4a6f701b4034937983fa067a804c23f07ea4022382c7051b311bde1e4802706ce0dac1b684290ded4dde2da853ca6eb00ec8b346f78dee46ea9b9c48d1c910de61bc8e6481fb00cc08880fca6e34ccc7054fd7879e00e47eb4ff5803a3fd29b7c37721714cb62488da6a3bf00fc9965093a126477a861c3c721854db61bb8312a01710bc7f1c5f31fc61abc805536b86ee06dc89050b780fa0a1485b5369850a3dea9b3c36d0b4a137a9b2c07d06c53de601d828500f23de2883c33f220d4d461e49351212710bc1c69092a6c719fc2b753619a5208fc7095123a2464a7a830c07920c14d7e319873aa6bb0a145c8535b8062459a9acc56709d20cf29abd327195d4d5603e807b184d4d4e6cc85071b2d17fe2ff873aa6a3009c1e491dea5eb008c97a5171804e0d2c0c892050c0a45c29a7c4911d354d3624a8f2aa697158416f824aa2e300cc8b8534980f642e29a3c5a5041a14f29a2c43d23d14d0e2468d6aa683085c6ec466d8cda1aa482f533f87920c4a99ec40f208d418601d9060a67711dc20785649ef33de43345339804e0f2486153378476415a99ac4911bc14cce2488ea2a6631244669532f84823362996c23b216d4cae2488db8a65312446f5531f803a4c7a993c48d19694c9672e848d1cd14c8e70f9321891a389298fc34b0066425a7fcc5711ff20d3298ec4911e354c6e0dc81aca633124474753179e0e124471d5315879e3302989ceab090a3ab2988cc35090a30da987cc6d090a31ba837d06f22514c361ba8f84a6173c2c2428f0ca613124478353078732309a982cc8d0922326a981c4911ba948a6001869b1ed648a418c530185fa070a865d0cb063103ce06b80f3040d4bfe21e8368a5df0f249774fd79fae001a97ec4911ce94bee2488ec2a5f3124476552f789223c02830cf7720c14bd61bf807304654bce01f8232a5e3422418c52eb86ea4baa858c03f21614bbe1cc91dea5db0fb482352eb80fa0c4a86fc07b21bd485e90b8318a1871b0434e90c2a5cf4b9c6ea52e9a22a485e90b83b6a5cf12446c652e58072459a971c40306754b860df8adea4b7100c92d517f872a45fa96fc3cb076d4b7601383cf046542c60c790b0a28f0fcc8a34d4d9a9a3e446a552db891e34d294bc48f1cb53cc694b8489090e3cc296ccdf1090a37ca96bd1f32022045a96ace5b090a3972969c5f923e53c9e79384851e514b4668284851a0d4b3e78e84851e3d4b362478e48a597182c32852c980ee08ca19ac3c706694b1e0dd81aea4870f3c9215083a1060242962ced3090a3b52961c02100ea06dc7a252c1890a3cd295fc1e104714af6010801f19253b6e10d8edaa4730f2419a85f324710cd619a833123314aee0118d9ea573031403352ab87924aaa95bc3c9078e3432395c3c9078e341a35ac6b50e554ad601e8232a56701cc2f94f619ec20822958ccb1090a32ca8cac3cb23291bee1f781990cbf197c37d518f86fe463a957c2150426331a956c1bf1c1d4aae1e38cc6a55301cc7bb4dcd99ca00946e652a7892e123c72e52a58052009c64652a38052009c64f52a1887a0daa94fc025042605c294ec269044949e600d9278a50b00dc942529b84263d1294cc667035d41863339060a52f3be42428ef6a52b125c2478e2ea52700941099222a0c700941099062a523123c70f528f878e08ca886d10d22294a362039162a517043c06b528986862e22943cdb903223622942c04116d518de1a581930c6d3ffe01483c904263ffa941c21701ad4a0633a871ea4ff194c888527d892e49ee2478d92a113422434b52798066408e7a39022a4ef07cc182405799e62f741e48029032600cc088834b240a181402b518388ea174c8c18f8ea4eb16942ce516986d60d9c214836d22d13f860208fe12329432e8658696a4e704b4211806aa4e319447c2c69b1e9a3e14894526f8d36))) (q (q (ReplayFast.packedGroup 6 0x2c1de83fd082a469c70393c91c1916261b4926b0a2a380c23f80cb0b120ef41fe83ff0802106420a8e07049e4d840d1877710b2219c702826706860d147b245898b0e0374214926b1b0e002c705858907da106420a83b903461ae4702864b005205c40c391a727ad1626705926b08f6002c23f862104420da406e85890ac2159416f824b023a039409981088b134f7c08e858886d349ac23f84170aea23041de83688c43410c29d4587a4d6380c6c3800b041a084c65288c307ce410a250c07706ee0d821b4d3df1c15037693593c10b0e128470a8d871c06084c9e0800f08fa03741b48e0924d6188413f90d323922104707837507c63812310c6990c4219cc6c391b11c051a666c380251c06084c9e083c301b24f547b0926b2782361c7018213004a037434c853502e6361c23d847d03664f2a34cc4a11c2a361c70182132206003c23e80dd06d23824935847f08f614e442085b506f6383a250cd87004a380c10993c10786128430f8f5d01b24f5410444a19b0e4f04935800f08fa03741b48e09094210bc70583dd1c0a380c01283c30c9e1a6494f8317094a3832250d3c1078649ac7018d8709423294109802510ea38141ee8e0b076e3db435c9135221921d69e7926b2782361c70184a1194a084c4268535004a037444b83c3001e11f41b48e0908f60dd470784df03660abc8e6817305f61944147862110ea03649eac14722194f3e93593c11b0e380c2508ca5042621341e1847d21a609fc7b683d91c15128688188bf27820f0c9358d8707d20f847028e0b00520edc35c8695062e128470653c1801e11f406e83691c12002c23d83271c0a0ddc6c3800b01ba11ec1938e05005211fc881926b0a76083429b85a5077e382c007847d06d2382444b842f1c2a16d4707929d837e484a881c421082e4f0206ed10308fe0f0470580dd27be0db49358e0d11824a74085915502420cec9e48e06a53b230c9358e0308fe11ec11682070ce61a6c94e85370a7609a41598225049a047416e8108a53b49ac6c383c307c64f8a460c579084a1626085810909370b7412640dd88fe440c93580dd0aea158206ec8c108fe440c9358515001e15d42b282df1186174c06e884b279e22e4159824b044a0a3c2e1814501da040406584cf0f0e22dc24d86d481bb440c23f926b0aea159470188c1045a230c10385d31c2a171c2c4910d01ba40ca461d26b1c06361c23f847b041a084c29d858787ce329206ec0dd0ce619bc34d87190b0e11fc88183c11c160db46c3800f076210bc88a88c31c111626881847f24d615d42b2822d0b8e0374701820b0cde1c642e985891c29230e8e88e049183037423f91030782382c935847b117623041d888b1118621e42ba83e70a721594153929c918711fc881926b08f64f8488640dda20649ac23f847b001e11f42d280dd04fe4f542d08e15221a1604461814524124f862ba93dd8a7214dc2b282b104d2038411240dd88fe440c1e08e0b01ba21cc43a83b110e2466c98a40dd8b4a4f7470a93e10b4a4f7470a847f08fa167416c910324d611ec9f280dd049a09a4137853881bb49ac23f847b0216109429c8537054e09cc06e8224a7cb16949ee8e1508fe11f492a53e3a22a38129f0c47f08fa167488183c11c16174c9efcd291c06384c127936127bd4f7623f91030782382c701800f0afa4f740a082ab051e0b641698567021a384c9b08d2927bf0fd443053dd8afa11fc935847b05ae0a3c15393d98a7a107429c5307851e0b5c0a0510d801e4f62881c3ed06da49ac7018d87082a440c7059307042632940d18e0506da4432983ce0306da10548818e0b07da49ac6c3800b08f6003c9838e0503463ef465283c3004a0ed435c86c10c364f6e33a80d90412051c9ecc27f02854c1e1b684152206382c1f6910d9b0e44341e19306a20749ac7018d8708fe002c1df86a507860f746528e05004e084c88a91030d3a061c31180d7021e01b49ebcb93032638329e6c5b5070d49ae935841527994f5613f847f08fa16942c185a11c294f4e1e39198a7a311fc1ed83bca79b380c6c38e11042a11fc9e683bd1c164f441148ca50796211a9e8d3cd24d6002c9e8842301d14f469e6847f077a382c9e8822704d209d413993cf0216159469483f51c254f46005926b0562108c07253cf9c0611fc134827504e62184085856526c14f3620d926aa797137c956526ba4d638329e4cd8703422e4c1a381930fc54f1e41e88450656212a935d26b091e381a9e2c2b3044d4f0e2098fbca4d738447018d87001611ec19d83ed07fa382c9358e052693466c7de526b842a0f1c93583b4a60f20d4703930708f6002c7de8e0524320ddc704530788f6002c7de8e050672361c01493b923e234a4983803924324d2470453c186764c567038835891e3832418c8310ffa12fc41a52e9878e4c52951c1b720c1195e1428f6c811b008c248808c872b0e5491d408d892e023490c8dd4811b02349e084b7254601d432b52a38012486411d92a325d12c4e11d803f16254f0690c8e8ea5d32f5c0158ceca547084c1e482070cea4ba2046c49701191c2e22e870aa31f008c8c75085804642127d2c30b1f4937369518dcca57b008c95e509f8a16427a950c083254148ee041923a811b48640468dd49feb09fc0a2408da432023232bc18d047600cc7fa91df0ca2) (ReplayFast.packedGroup 6 0x17347e585ae814b014425686190181017e1ad84430d1a1b3421a405b80b609b402f82dd0cbd017e0b2805f02c6016c0b488df00c225d409a879312f21e54881847108d6029435880fb033614fc0d48103014d06a63c9879501260e4405341a786560e420cdc16302ca017c09a910302d2237c3c987950336029e053897a83370294358873500be05940b1805b02d2237c0308975026a25e4049847105e20ba4235804503361c3c2b889811f160e444c185570205066e350834d03360cac7c5897d0abe260a052c16302ca017c022805b026a440c4bc816911be01844ba847105e217e434f81a712f602940cd89830a7e155c4c084ad0ae1069e0b281630f261e540b488df014f029c00940a58d3e17e402f816502c6016c0b488df00c225d409a8979012611c417882e908d601140cd853f1f161cdc3598391065625f405285590ae226020cdc103069a03ee25680fa82070cac4be8103049d04d602d805f160e05940b48163008a04d446f897900c222644ba897f095603140fc89770336196c37983ee83370bd417881b7033504ee0fa91f6826b1d1402d40fb884a2602052c4ad082e260202dc05f014a05940b38169119e016c81b890880b7059c0b2805f0ec61d940b18905160e029402d801302d2233c06281f31216069409d890e80b705940b38169119e011402d805d1132241c4888919206e24240dd81b705d902960b2816700be058c482815b02ca059c02f8163120a0b74125816502ce017c134890d026a2424135890702d605a44678163120a02a44858b07034e02943b18765045a03ec0094135826a04de17f876e826b017c0b2816702c6241416e824a80bf1da402f82dd160e059c09b826905620c1409881a903f204bc09a81370562454a0d4c1a90ed2017c158816702d22c1c09882dd04d20c143d78b1d0ef506a615882690056089209bc05f05ba06a409b815b049504de3b98769160e059c0b4813706020aac8fb80c50ef504de02f81a90ee61da416e8b0702ce04c4182812f22a604d609a813703e61ebe0f8806683531dcc3b4805f160e08b418182ff04d606a48a992b8835304c40ad81a9015202940b391530b6704d409bc1370b66004a0d4c16702d2236446988d511b6019c0b581a901f700545778aeb007e03ea3bdc8d711aa069446d47738ed2017c16e82b50ede2c7415a91528edf0c0c0e0476980be1d1616e872784da197e080824a8b671db40d28770826f1dbc0d28772826b1de43bd801280bf2c1c02f816302ce16cc35a891f0cbe1da43b38135160e017c0b181670b661ad448f865f02d223443b48767018a04dc7f246b5856a070232fc16302ce05a4468805b123a0174493802b005a0024572915305560ac44928145124606940b5892115ba4644495865f125a104c497833706562be232fc16302ce0c441e4892915f610e41c245b382d2058c0b3805f11a22c1c18081f903e6247c49081a5124a454c0b1816700be1da43b3813485db0bd417884ab0d16197c0cd405f824e017a0cbc2d3049505de16d927680bf40fc02f805902ee058c0a68301056a1ecc03f80c482ef09b489a805f00c6018402c841904da2c1c0b18045029a0aac0bb89d713b627540d289d12322276419b874482ef06ec0b182ab02ee1f3c3e889c913c204dc0b58add15fe2bcc10b8285160247245824177855606ec23782f505e20bb40b1822d0d6a1eec3de89bf026e05ac56e8aff15e6007c10b8075160216cc8e48727160a196c7d981971f3a19cc0bb8f768d6b0aac17c81bb08de0bb417481a50d6a16c43908681050e1ebc0b58add15fe2c1410b84b11602093424285090a72155c2cf47af82c627044de89c523220cdc4e18745865606dc57c46b582c60a142c18af302d61eb43d78137138d017e20c8b0702d2058c475814d056a0aac15c82b111c6239c20f816302d2239447787450e8611bc17688e90a3a017c09b88ed0b062ca435a85ae80bf058c0b488e511de23a428e802d00be06ec57288e102d62b7457f8b010792121457d850b0a792ca6237846b0b0610ce1d88432964b0ad457bc1f903812b960db8af68f671ec43d9801295c71eec3de801295c32b845928ae3079e2cca570cae515c20f2c5944ae5878e0f245724aed965a2bb41f98b30a26b0ac4112461d8c121872886c03b2551416e34e803b25652c7615a830503ee07e403340fba0b603ea583cb0709222c72881c16702ca05a40b1890500b2237a166c2cd02ad434e134921aa19f005c83049d3a49e274a852d01d07e6376a7b2cfaf1a492c265848e2d1c660f2c6544b099612433c6564b09879e0f2472a48c3a14a1042370c5190dc12276149825d0d0d226610080c4912f142c1df487585b607d418245878a12108429b43698222006406b4317896a495206ec0dd06d20f0c2c3842924d62c1c5848e031b0e0f8c70283e707b2466c0148ca51c16381c1db8f6d0d721b0430d864b0d2a19d406b80d902e605c418b820704b20a5c0f38343068a48f234cc537056608922c4c4151f7912fe44e91c5097e22621b4d26b08fe11ec1b485370b1214ec159822504d209cc34c8e0b10ea159408593de90eb1a64705847f08f649ac1b4853b0b1214dc159822504e209cc652800b082a469c7de8b931c0a38341a583c911051a6623f847b24d60da429d85890a6e0acc112827104e6)) (q (ReplayFast.packedGroup 6 0x8f45f8526181ba0a145d35255a4aa1f7c3f187e1040a45d45dd8bbd06862efa8bad175068e0d2c75b525d96fe36cc1a38db8a4ab4954402885710da05ac0298b7f171e08f45bd5255a4aa486c0298205100e05ac9435255a47a05ac4018205249f2e540c78bbea47b2df49ae8b7ea43b08ec11e8c8aa4371f7c029885896672ccc41e51e9a3ba2d4402993bc96a31f7c07a87f0966721643f18885110603d48cb80d316a22cca8f3d1e906561fac8f3880ea3d31fc440a91e780a605ac5b251d5882247948ee91d4a3cb479443080ef0f8d479607880f50f7147766ac8d6706962dba8eac4110ed21f8c44291971a3606345b74b51831a2d428e2c20518fd1e8e3cf87a706561e8a8dcc0d3019a1e928dbc0ad1f8d465e6978d3b07e234ca851d0a31c6946463b581750ee1454e14b82a1053a28b2891c1070821286650c84491425445e1418465222d3e5e1358f96a22f0a142ffc1550bfe1732881c45f08ca22f2878c51b04c215ba82ac0db0449410e16990eea043124476b4fed801e0512686cd0d1ad53f2e24b8ec89f5b003c16a892a9f5311f427a4f99a43a13ba76dc47f1db533269d880dc976f2edc6d68e791992084c06e824f1a9608ec0888839025a1dda7cbc2df04993dc62098fb89eb3218419588589e8707c40ed4edb883610541de4e85821243c40864dbb892e35aa686c4971a75341e69d8ce3892235f266ac1b700424792669c3b1164e0f4265dc0d501a61d8a649c8c91162146c429469988fe11ec11482730d312e366488c8d192631e40468c9896af002c09380e4966732346498b5319360d2c0c887e296630d5c5948b3117022e0c1a18b2c96632ca40c88d8b06962cb644584a911112ca63fa87f7094e1f8a58ec1f703392c56156828e960b085c6dd4b018376327257fc0850e9d2bae8ee8dc71bda0f3c64c4ae5a042405a56ec0292175296e9748e81079632ea52cd2ab1d0928a60fb89ef855207024f6c4d30389278e02281a0939f273c109821b1da9273e4e78d0693c3034c08c49dd8602276e17f819e93b30adc26881fb0385275e67192b719f927564ea82131db5275666a82151a1927460079306939f085466949cb88fe002c23d853d01d632ca4e4c18d031e2eca418c1d11061271e4e18142938b140c27949c3801e0a9c98349c1801e04fa4dfc89f0f82209c8d58093012e03143ab49bd831e40ea4c1c2f70c7a405a43cc87910ee145c43849819022022c449497f810a021c405497d8052484a4bdc47d09e525e623d847d038a13644bbc1fb038125d60c687e09203115402fc39d00bd23de6448cb30476335a43fc47f001611ec8cd881111ee105c20a8419080a100c40c8339100e1db41278399100621fc8d3806903fa067c17d827102c204943ff853b0f62146c06980ef191123de8cd833b08420d4c211881903421f5447e8901094623da480c33b08461db4210881904ce0d4c19e919b102209a447f80ed02120b74126853f12021d2c02681170c621c448ea919f103614549e249018156030a47fc47f2696093a47ec1a10faa1db440c881108fe002c23d87ff0a7603a428d80d3125223ee64f81931a0d23de211876d0842206440a847f22aa1594401854701ea35f243fc1a10faa12b4029869f973e2fc411e8bbe8c670994254857085e7031c17980ab015a272a179c9cf015228a2174c16707da0ba406680cf147228d45178a3b08a610742f184730d1e28f431985f90d3e099c253920110fe045c1fb834c85d30bcc02282e9019223ea174c04502ce114c17484730c7e03240a491e711ed0ba602285e314b2014c02789ed05d223fa179c16711fa114c480847305e617da480c63f0c66052408c825f145923f651c825f0bed23e60f680c090ff059c02280c910fe23e447d844708a623f42f0868d1f12405c0668a2f009e23d247eca5b009e240247dca57009e23f247cc8fb14b20eb447c48fb809e0ea447f487f94aa013c47d412d84e604b23d7c02f07be21fa008c0110f5d24c60ad8108925f10bc9b5492b82820aac147492992522dfc5c6821716a524a64948bc304362d5a494c21504262d82493cbef171208545df49258a1a12d48f449238a160f7443f45eb8bd606ba43fc589077921f643e887f090524868db83c72195247e8db83c71f2d247624b8da0923310bc7ca490f81023dc2486c48d1cd9242e1a8926c92134b2c81448e791ce10fa483c5810dc5241620490da91e30e3c7f448ef885e46e2476c1b715bd23ae1bb823291d312147d448e78102465a472c075036e2c548ec48e386ee3d52470cf591ea9237e83d929891b706dc0d648d7807a3dda469c4b1060e3e62468c4852211233e066896682a340b40a847d180ee3eb202ac60300a91ef64f788f1009e24c23d9c02902e11ebe0078f928f2b084c891465d8702197218ec31d077d1dee00d818d1e911dce1e392608edf06dc10987fe8ed31da455480f113b91da607a80ef13c5180e30185e68ecb4154357474580160034241473780623d1c80d46b19e860f3c7f691148d4300d49d143178a1a0c5a32fc03724b9196e08e83e701c918667b58f4d222d0916122857088d71074821439186ee432a17ac41705e310741de42ed8832107c1de42e983fa03220d4d1eb0a09066e17d82f9044904d62b285da8207164c2ed40fb8b264822053c45d0b02) (ReplayFast.packedGroup 6 0x2614156829106020be42748a37083224ec4d9855b0b2228e422a82f28ab7176c29f870889d30adc1598a2f147a129c1d482b9130a05943ff880105220be41f6845308b6117c2138a39146627342c892090a7e13a42768a2723f607943798fd30bf228ac2b6855d0202145424181610b7a0ef426a88e6899b0adc15984e11482018c517833714760ea417c8413083a133420f8a37147a164449d84a70bb614fc89d91e103ca116c51384ed1465138615b82b3066e28ec0318a2f0ab6107451e84a709c1156e15b82b300c628bc19b8a3b07521b4415c89850522185451e84a70ab612ec2dc88f508ba28dc20c893b1366039c68585c923e644dc27c48f58976059436f86f909f118560b28417084a28dc4d9845d08e618fc80b455b856e0acc2708a35055a28b41628063145e0cdc51d83a90da20ae44c2816505220c042ad8a37083224ec4d9861508c2119451989cd22d628ac2a18709a3e61c2431ecf89202d185613381650d1e41fc31681ed0232501447a455b88ba150436f87390e2217342b6857d0a2a16f2270c2b70566018c517833714760ea42098a37083e11742a091e112750bce51a8a2d130a28e45178a3b0752059449d89b305d2052451b863b1f12105c37a868d147a46948fd84590db223d402282f2899b0adc1598063145e0cdc51d83a90572261415682910602104c51b841f05d224ea19bc2b70566018c180861514821384271863d0a0a0adc1598a35146628bc3ff82ad145a200417c85b9099e13342ed8a31063e120c188855b146e0cdc1958eb719cf3bb41428e7c8c7b0adc1598063145e185452084e314660e7c27086d1057226140b287ff10020c0417c8413146e107c49d850508b616e4266868f0bb6120c365853f0aba4fc45154615856e0acc1808615137228c230ac63d056e0acc30a8a3d00c628bc15c898505220c041b693ff08ca118422e89cd146628dc2098419146a24ec4d980e7062245ac515854319ce02fc18f516ba2d602ac47a804f0db14ffe15b82b300c628bc1d282ad145a0b1430a8a3d0da20ae44c28165052211cc2f2863f0cee3e2c2a08a37082610644d990168e2b115c38a463d8a7e0adc15682b3145a0b140318a2f0da20ae44c281650ffe200418082f90a0a16e426784cd221228c428783a51f9a1194230845708ba27345198a39146e10fc203839702c1185636882b70566018c51782b9130a05943ff880105fe0c0405f85050c7a16ec2678a41084a15ec518841d082e24ec4d991090aaa0e9451b8a2b08ba096407a86148da30acc15b87ff1002178c2ee85e11476290451e863d860202fc17f8505095e16ec24185510af502fe266850480c70acc15b806311ea0ae44c2829106020be4210841508464ffc51e8a371276099c31e8093017e0464043862f146217ec47c8ad48c7b405c31c862d022a1b440768161139902fe15982b7084624ec2108a3d04ce178420a8a37057226149ff8165055a28b414880bd017e405c31c863d1f1218b417b868d0da20b0422d89cd144e02bc519406385720adc159898505220c04031893b08424ffc51e9403280b0114064540384ce17daa00c2c302ad018e180806301914ffe20d842313654ff61cb8386a7f715042e64ad5947626e62678504936726cc49d80cf146926ce06a80cd128126c656a89b9136211044d949b9888611244dc4ad5889a113c2238ad4a7f303bc9fbc259022d478e1d8845323c54fd618080c885af0b5c0b04fdf9fbe3f6a9f9c54d0b99069e22d81a6a7e30cac07a83fa82070b6408148f9875a23e29f7d3ef036e06fc74853ef9bae06ec6d049e184be278218dcfbf06ca0e1418d83d709b612c421f53ed81e2045a9f5cf5d1ed21c6c10483b70a3a162a879d0f3090e47447e2865ca7c316340d885c703923f52974d1971a2a34ac69c8b75842a212a4e9cb75178a4f844e98b6696eb1ddc41c91e516e915de13c826f04f615dc3bb8421243609d41378577107209ec2bc800b04f201b42358928a59705d440f526b8eea1e2c3be84ab124d47a693592cb0e7915de8f4857908fe002c23d827904ea09bc13d8577082e108420e846b021601b47de83bd274642a494392e902223ede11f8fb6a1534ef49274bc5978a42a45bb53e983d6079c40b45b38016003c2d94bc5a77a09045e253e790ba05d44145191a3221dda974d2870eee1e149748b08a25f3f1c049912ea7c34f845ca53e582b6041a9f0cba3042a2dea8f4d1e904ea09e43ee8579001609bc13d8417084201b49f053e38e8e002c03387eb0ed61f7c00781070f5a02cc077809916714f863b5810b16a22dd65b28b6b042a2dd29efc23d27af353c1f88d50a3d3011413c827b0ed6002c23d826f082e108420e810b16a21f8c19d8fbd23d24f561a283471ab94f3e6ab8d25042a36029e5c7472793013c3f153c58fce1d1c04487d4a783084c5c453bd847e08ec5d25361a6c22dca9d1d35d0d3e4d865b2818f16cd4d7694392e91a2a4d2e0c98d34a5d306349745307971e2dec944823d10b14ba60c8823d1be94a1e943818d0326387a965c0510ef94ade646819119354aae5d2849317314aa60c78b9706862e6294cc18f16a94a265c192891701493e9278b7ea4ef1fac3f1832b0fe149ae02680530ea5497692e9175249d4956147925510721f7441d883d00a648f49279261031e)))) (q (q (q (ReplayFast.packedGroup 6 0x16942b4830305fe094c13d827504f209bc28284cb099e134424185270842105c20e85c10b2e0c7c2be858f0a22165434782ef07a211bc54189fb15122a3c54c8a7d15262a5c14a82bf03ce0e94221831108a60ec45938b0e88df13e42378aad156a2af455b895d08e22aea27cca17144628745068a21127211c61d2831101a6334a237c1e702d611bc5638ac1159a2b2c56283b10622371a237c205057e2bd434143d182ce25744a8893912c605ac1028af285df24f427c846f05de0f442a691d716690f460b3893312ae256c0b583b115f50bbe14d845d0bba0bbc0f3870b08e22a8c54e8a9f12a60e9418880d307a111c62ee82c5228a2272177c5dd08e2173c39c873b2096077c17787150886112450d4715942a110450842ef8bba1b7c17783a5141e139c4f84471858a0b2c4fe446f88ba177449b85cf0e7211bc38a89f913ea110c1d286de88df059c2378471128a252c4a689418622263a38ac1e708ba24dc2e7873b0bba412c14a894700a61c5249bc2c5059629ca38ac45d0bba173c39a873b0c5a412c08b829501ea29ca27cc5dd0e2a079c27c8a95151a253c540845708860e940b382c5052a2c3a38ac5dd1402284c50c8937143e0b2c1d281670e2913e614d81e702d625045508ab912b20b1422b816709f125062ee82cb12822b24561896108ae110c1d28167161d25061028db11b7a36dc1e383b5229e147a49ec5dd127a2aa45438ad112d22afc504816701a6079c0b5821c927b177422e893d14ea29fc4f9894905960a540f38167219924f649e8a0313fe281c4c58a0a927b0a6c0f3816b128624f4553894112cd250e555896b1283059c385493d88ba0ec46f78afb0a9a2a6c16284f88d1f28bc4c489b1130e26444d9915302ca1a3c4a189eb00a617da347c5dd08ba26341d2893d0d1e25044f4862d1463014c08c4a2f949629045388a6f14ca294452e8a6b040a0ec41888eb8931326244c8ca4314a628bc52a8a4d1316295a4c4c5dd1312250c53389eb14c229b451b816700a611241d284571fd627824c4c5dd08ba26341d2814d0196262449ec3a50bba0c44224898f127a29240b383d0931f11742ee82cb0a9a2cac7e6498d94be298c5228a4f1462262e1d8854d040a3b424c4ca47128229a4165854d02ce110c7e64987930e262c4c480e7132226c44c7898d05960e9457085dd08ba15347e6527f8a5602fc181857aa4cf17042e1852711a114be13a852f044d492e16885cca3c301240f180950181417e10d905f031e49fc38151cb975a0c3c5be80dd176606841ab818f237b0d0c3f151af8a1212149bb516b8a1212c49da515d87ba225a885c37522160d82348c5a51ed23d7425a850d0ba60c5c2cf842904fe1a441db513789222eca874c11b020d28d67ef8a352089434e21c890ea1a3455419d4f8f8be6430a097c12f01c504ee25a8f8f027613d285ec42f0cad2f662478bd88007000c84dc2850ce13e4e288830d1f2541be859801f002e2d625aecb5d179a006466f4b5d804e00745ae50258812495a7e0c2131d9e0f2475e4683852608147e08683050d4006584818d15d50c86211841f06420e127f8c25901ea0452362c5af0d8a0f4a315c2a721a50a76066829d22ba18ac80b4fd38a8e148a7d8c41d27353e2624b8e908cdb085c33690d095ab0ddc8374a3d85f20c040ed4a3b86fe06ec26445798a1215e41f3909a947305140a08a3585560532519c307002611ec9a44a2d815a492a515c215004206dc3974a2784d2093417c822693cb15dc1238564939b19443d94985a4ce03a249dc37f253923d60a082d70285239e21490ca900310a485e476986020c0c1134711868a06348004709884a159237ec34b03264002368c18f0f651b3e21e85d3238518fe23b84390c7e0f0235fc3e11f7118fe23b84392379185620c80e48c0311749fd45c988ba4fca2b6c64102a91576080816081e30a5c07891ae8ab7033c2268ff1202d14a62e984b509e113fe2ef82c321d1069e1cf81a689fb02ac90344f98bba0a4c2c290cc89d7013c9fb44e986a20ce2270d21d1f6e31ea266c2e30bb511ce26c91cb09b911b611e905688d30ab41824433a34a409447c43ef80464b2219bc4fd0df218c408a8119009e1da2179c50b07c20ef2177c461073e1b7a174c16508a21bf4367414986223ec2031c2b3056e0ae44c28063089a28d40a4841d1479052615b82ad0566052452082b9130a018c2268a350826113c51884690602106c20f893b15aa099c5178a370a8228b416292010c021c1a0a4c2b705660ae44c28063089e28c42268a350602106c20e841f145e28f449d8ad504ce0be415b82b3057226142238a390b22176c29f844d146a11b43ff8801094e480489d870f03ca1bd451384f909d612ec29485bc80c70adc15984e11482018c517833714760ea415c8985055a0bfc148830105f213340a48417084a28dc49d89b305d216442ed8557145603d412c81150c5e1bd40cf83ef13c9052615b82b3099a28d42708a4100c628bc19b8a3b07521b4415c898502ca0be451e84a705e61b7c23985e50e221be431f86bf029228dc21985db0a7e13fc177857088670adc159857d0b2210cc51c414985720adc1598985055a28b414882f9083224ec4d981490ab6164451c42f3856e0acc0318a2f066e28ec51e84a7099a138452086d10572) (ReplayFast.packedGroup 6 0x40a23a4c18d032632ba39fcded042e36da33dcc830cf6322a385c70b1912357c1e48d748e171c2c64383cf1ab51cae0c989ce8e2b348c68c821718f11c2e1e583c719011a3e19591dc8cf70fc464345fd801201a22e8c51d01aa17f2297c45d0ba1132e0b1816715c224b210cc28b0b3d003610c852f001a1084212806d22ae14bc081830b060e11c44ec8421083a1094006846b207e132c33d806d0d1e1fa43eb80890e911a3e18383090a561a3c9548bce8d1f0144029873e8cf700340358307061203a481f84cb0cf61a3c29544cb801a03a4035883f10121f943aa84cb009a1dfa347c67b0d1e05ac424831110851a3e4098311101919ee3f783110fd108660ff82188cf3084c10d8d548c7b140c18245d18bba3f32297c0bf02070acc29740bf817e002c235810288e3133c1c1421f912a02243ae4103817e15dc2c789d9001611ec10f8103082e107421284210eea1db43b5833b1f7a1df403685ce820715dc2c789d9082e107421085d10fba1fb423880d30aea2304081824f0fc22d448e287de8ba3043c005842100da11ec20e8fbd082e0cec17788831022211c2e7c16b0a550bbe087800b084201b423d841d1f7a105c19d847f077a15dc177857b1182093c2e780531665173e12783d1249e4d8406993bd10710bbe087800b084201b423d841d1f7a11fc20b83bd0aae15d408585970b9e2c249b088390476493a10fc0bf0aee163c23f800b08f6087c177810f082e10742108575077a0cec7de806d08e2173c4948847107a2bac9548bcf0e562fa22e7c00b08f63ef40299001110511c6005847b1f7a11fc1de89d90faa1f743f687e315d6039c06981b908e2275c26787e68b2b0334067884686b7043c9e593e285df109405f85770b1e002c3ba876b05de0804033835b125210848f442ef817e087c4ec847f0b2a45cc3c8853f0ab20bbc22e87868b2b02fc10f85cf0ab209242ca893103b5173e23f91728b2b1414267821f13b215dc23f800b08f61564124835b060a0ab420e85b3077a1e1419380e68b1f07fc0cf435b8aea087a177c577084a092c90187750f221db415e82db05ba067c2ee829b0ee21d9c3b581df02c63e2c12e8faa843f27642bb847f084a107420b857b08420bd44608515049e0d6c2738551043e1e1c3ba87770f221db43b8854d0536077c3858b031646084c574421f849e27640b3821f10be20444548847116620ac14d81df0e15087e0b3824f067627642c788bd102a2184425882d0536096406981df05de138433c821e8b1f059c12789d90b1e03d44018821107221ac14d81df059e097c06985dd08ba0bdc0a4863110b62784267850503fe486a2c7c167049e465c2c78803104220e4435829b03be0b3c12f80d30bba46b22c7c55501a621542a68d0c8aab487463f4551849e223c441883d10b21df444280d301ea1534645435b849e11fc23d800f08fa154c26785b506ce10fc2a8888710fa220c42c88810efa22141ad83b101ea35ba2a8c00f08fa154c26783670676002c23d8fbd0aa21e143c387890f021e0c1ad831106563b8a2a9c47d23091546127833b13b216ec2da855105fa08040ff806f24a91546127833b0016067c1828fd500da0b848ea91e523ce4f1a295c4d125120d2c1a28dd48a4f078402690e089a32e046e481911b15132e0b58b53099626b406989108997035446743d196be4a645a94149874a11240a442ef8bba0b3c7e7427982d2059c46c88d511ba05ac57e8ad9068e0cec57c426f8bba433210cc279033d06a61d284490292086458740f19b4a36ac1e38d9e81cf296c52c8ea6817f09bc073850d017e0c0407883d10b8903c6073826f0a563f0a05fc0e704de02fc7e140e784de14fc90581a908ee141c28785530aa2155421282ef099e13442e08291055a0ae420e842101ce0c7c265858f01e2149c06a80d3122d149e2218527040a2afc2388ac28a4f2acc2388aa88887334466b83c7199903c6570859501aa03c42218471862233346728cdf042a476a221c44301162972221c4430116290a221c4430e6a18b42e7808b127d03c606a852701e225942388aa48a4f25bc55a8ac504be3fc407a82bf040a19ec31440f1889a03542ee845d0a4e29144aa8a9d058a02147e680f112060e7c4ef8aaf01562262293c44d01aa149c22145958ba216544da89131342034c23845d1935e267c4d3863d1221165622483a50622165448d89a51356034c1028ccc8b2b177422e8fcd058a0b2c4ce458f95c20ae415680630b2a1742265c4cb0b1e2a42265c4cb134626dc4dd8915135218f612a8443059603d410287350cfa090a265c63d0e2a033434784ca8e2b05944b3897112da257c1d285dd08ba113c1628fcc8d1f03340458ad708e22ac231eca6701162b4a2e8ca8d011626622cac5d1133626544c985dd08ba24dc2ca45d18ba2022c54745d188ba24dc7c587350c5a17442e7808b14ed1746045894a8b9f033c7f8458f929a2a2c4cb8a7915262a140b3844f0596177422e858e8b2f2bac4e7818f16111656224858f874a3f32293c63d0e6513e61d8846e8997291c535847188864d7c7f8446f993233fc10a8cd088870b2c2e841a983520bbc1e8c4cb23d90bbe28283010b7d06a6137852b0352120c18084cb0b8509ee2488f1c84df49fc137857b0a4e120c2658505060212d4933426fa4fe)) (q (ReplayFast.packedGroup 6 0x6e4248931b099213140e583711f0d054e7b58f77077200fc01d80430d96054a3e4c8c70b9211fc22e847d0b4610a42cf85a51b3228ac73480571cca1c341bd910f0dd51f16005847b0042008c00b8b8f1b9e0d547de47c188fe0ef49c08e568f5711f423f843d0b4517264638cc888bb0df446385c90f821174086886b10c2215c3d591171a951176463845d049d1f0646387c10bff17fc08647c18b920df4463857d049e218426187ab883e24ca399c079277d1806107821104dd130e12784c310d517261be88c7045a0b2408685c9117a03e469d822f0c0209fc1e1910302aa436c32186451aee1c8c2fc87330a2a1eac296856f11951eae23f847d0afa1674466813923521eaa399cd2508fe11f46c093cf1eda236421492748c0311fc007847d0b3e21ec102873310a917262be84c301de03e420f878686fb231c2be87c70fa60df43e28601049e1ee4165854d0b921cd431687c10f9224d43b391e504b23fc408b8d3b1a4a032c0c682130f5a1edc1388920926b0df420f87c48f931f1c12787b90a9a1f246ab47c18f8e1f4c4638601049e1ee42a6837d0f8a11fc23e859f0f821f268f2841f0ecd1f06007800b15c6093c3dc8d57040a1edc399c5350452038409f460186fa1f1422ec41f02110f564ec84f086fb1f4c3e388c708fe11f41e183bd07aa0df42d187c90762117412785ffa0ca088a22ec7c7021a1ee42a68ed11cae08ec6bb43d58fa61f1c463847f08fa15f42cf87cf07aa15dc111810d0f720b2c2a685c90e661cd4391862d08ba145428e92630f6d117611187b90f9e0f0c23f847b08ba14f415391a9044a1e4c06580db1fe21d9a1eac7cf07861f1c23f847b0a6e1f3428b854107aa1174821810c88bb3b74734824f1b0208ec3dc43d582121d9c12791e51b010df623f83c3077a1f1c3e985dd08ba231c005800f0afa166457182c50bfe1f342a086010e661cd439c86c30bf218b487887b706fa04243b3824f23ca467c1338d77079604521bec2b307861a6413980cb01b6089c3c985150b6a059422686df07aa0df4187838b0f8117fe3e987c7118e24d42a685ff0f7124d608187b7001e002c2cc8ae3118e24d408687b9040a355c8f284250ecd24d646385ff8bfe093a463cfb50aee11fc2b3893505b6231a49ac93512863ed24a2c44d08921e824a1c00d0a5124fe188806e927b135c0e2493785b613d2365c3fb0d96191249acfb50aee11fc2b3847d0b3e0b4c463c24b0bff109408444c3a2060b442ff44c18982130c46348f393aa32745828df88e231c4441345cf8fea222440b85cf109d1d266238c3c8e231ff4044874c8dfb44748a442758bc61784462406f8a5601bc0c9818d1c5d01be2c38bce80af14242da91af090a14dc13a8057055e1bf40374693940a23cc02789348b0f4aa4944450187560eb41d18ace86cb07ac280422385a60932037c5b50962121426c858700de48ec1114337967a2d1c0c78b3a85d3116c174406f890a16d42c385090962136403785a106ca088e8d78057055e142424285b50a6e09d4111406f926e142424285b50a6e46bc13a87490b0e105c21284b10e22015c15784bb05b21a4c18281f911a201bc3a282250196039412688c102620cdc8f48939215247943bb43378fbe1d1c3fa876b04b20cda49cd1e926c124de24285b5096213642c3916b0b6a14248d78057055e121429b8275087a088e11183848e9346bc28484850b6a14dc13a8057096224dc15783050baa0a342cf43d187a21d2495b493780ae07bc2944933829e0fb48f280f90eed24b62ee892388ca0522388c509090a16d429b91af04ea015c15784b10dfa1364183830b07091bf625885b50a1207ec18285d70cf741342cf405780ae0c1c185838511d118f61fa824110c1088e0d1822480af015c8b591af0b6a12c4284859f054e121429b82750e8a248a02bc63d11d212c424285b509b60db42848537235e09d410684250842105c2ba87450906138c2eb85031f7a0cf4126819f060a230403682b10446015c3f888610f0e221445487a724ba4e8c0678fb680af19ec1f983f5214a3bac02b8f0e8cf70ebc33d86c507e240745b78d671a9e35640c98ffe8d8b2ddc6928d7d1ac2007437e463d896212142da84db0a1214dc8d782750d8a45ac8e482d9054e18f2362c4850a1212c436287450b6a14dc8d782750e22167c1538923844a04e421280e48e230fb428483bd096212143a288e90b6a136c1b68537235e09d41068425084215d42c7806d1f7a0cec46085d70a060c141118b5d0e224c5c1fb8beb1bde3cac37e8ef48e23347c6998d651ab61c445b842e9873e0ba2490c2a704491b1625884850b6a142429b91af0a2a15f4212841712420ac424188a90d8a1e1c06787a6924346bc28484850b6a14dc49082750449248606584b1090a16d428485370a2a15f420b84830d8b22a445d88150546112c362491b80a6245e2688bcf031e2e5a48ad1f31227404408a4911837640a2481d02b0411237601590d891b308548158f5e91ab0e04243865d08360c9a467c557230d212628783c08bd30f942f44843891a34ea41fcd350612123c697481386ee2482406d2a52142362a37dc4ab0df5202603c931a8bfb046c2fe47ef861a143c88447e980121f9624489228faf006c82c477f8c0e1a540488319028e471a3aac1bf06f6) (ReplayFast.packedGroup 6 0xbfc2bb88b905a21e1c222884b04d209c443091e50aca1fc42a48531052a070440a454983c207ac41684e5116d14c62f0935d2029111607b820b041a0b443c385771172056443980f708fe11ec43091e5040a3fb42c888bb06fb14e48c942d18aee22e40ac887301ee11fc23d826d04e621842b2884b040a3fb42c888bb0a7214646aa82439c46090476e415981ee164c45d815906fa0b448f28787088a15dc1398242888b056407b859311760df416891e50f0e1454931884b0a32109445c437d86fa05643e380f705b2166c45a84590b2622ec222857d0a9222e42bb824b10c2479416487870b5a212c14f82550a6116b600782a720aa05022a4c37d02b21f1c07b82d90b3622d422c8593117611142be820b10c24794164825b0f0e15242988291053e0a9442590550f4d14c62ef81630b5e1c8439686412096055c0ee8093039a14c22a4c5df02c609cc13b884b0fe20a7c2d787210e5a1904825815703c2079c049882d23fa20521bec15901ee0b642cd88b50b2622ec222847f08f615f406e837d0a9222e42b688612406092c135862b04a61fc44258539053e26f46d5456d81ba11fc116823b0482159473c45498aee092c21ad1e5084a1e1a1bec0dd02b203dc2c988bb08fe0b4443091e5047609043c387091cf10b4612792030aae18ac121c8b90a32212a0acc0f70b36164c45d847f078209fc007857d02b2351469f8d170282090c28a82d0848711fc23d8d4904862184127855727b9090e69f80dd045a08f46a641598f8e03dc2cd88b50b2622ec105837d10c214540ac82c908b211142be81550c86191439186cd0cfa16bc2d6843505d605b4121437d81ee1f1c105886102b2164c45d859b001e35541be884b24c608a42bb88b90282145c07088a886fb34646aa85931176002c10686790a3231fc23588b88417174c1274159859208b42cd88b50b260b642be820b06fa08bc0ac85491096174c9e7454988fe498c114857704e609c4065856511721e1c3f88d25031e24520acc4591176111413f851502b2055410486430cde1c8c3668f410b5e10d4151807d035d056628a88bb0bbe058c23f847b041a0a7c29c85af0aee1c843968641209605640ee81cb012614c61828a3d10590df623f8d3b0aca15dc2ba8d151a72498c5ba420b88fe166c1e08593117609fc11e8d151a66082c69c82d1842a3d7c425867324c63dac2bb83b50a2e22e2105c47f0b360f046998d150b2609fc23d820b041a4f62105c2090ce619bc7b58f41076a1c941e180571a6d03de46380f704160b4445e824f0a962182168c37d041622f416891030afa03b437e420b81ee082c24a80dc898b20dc2a08832859b21ec2a0887685130a2434342bd87e20fd46a0420b841603dc46382bd059a1524127837106c615dc23f886b047a08fc2b6885524c614c41de84c5232d15b668a800b041a084c23584e0859b03dc46382bd049e0dc41b1820b08fe11f42cf8103059a21ac43d820510a90b362a480f6857b0df488188c708fe11f42be80ed1d0a0434084826d044609342cf82bd05f20bf416685b503861bf443d8837034a207222ec877034a20ca166c8c7021a0424136824d05fa0af41118e8501da03dc1be910302c610945138235059a06742b685dd0a8221dc419845d0fed15b60b1887b106e232c3fd85e108bb07842b6889c87ab0f54109821519e10f569a08c94859b0484084423590aa1504428420b81ee124c10580f706fa231c166824f046a0cec1b8842106c50dc62a0854710d50d8e465854d10cd08d61278d4f046a24cc4358541084a219a166c20b01ee231c23f847d1d0a0434084826d0446168c21482cd06c620dc2a0842510650d8e70c8e6f08fa074462784f5071a0e5c760811d024201f41b18ccf0eca2ef2105c0f7118e11fc23e820b06e23a140868109105a09b4111859f10e60b3473781a507aa20521b8c8bd049e21842a18235098a22e211acd4f04823862105c49301ed03e6138926281ef0df488188c70afa03dc712820b021a355c8f2837101f208d43c388bd24961cd42fc845c898700846df445d801611ec20f8423084a0cec7de888511723b2475f83430ae10dc607b88c7041604346ab837d10c224cc86d8ed107e60b34764420b918e03dc1278109059a3b240a9c4971c4903de1be88c708ba054c07b85ff04fe11fc1de91030afa093c261886b10c224cc92587390c8e46ac10583f3059a3a543998e4284173aa43998e5681ef0df4881857d118e054c13f822d021a341c07c88bd24961ce4323823b1b32037407b82c902c646ac01080790bda44147ae81cd0c0208220a9c8c708ba0df40a9822d021a003c09f820b10e603e4683420b840a341c07780f90f0e212c06d84250d31054e2e4847d08fe167c22e88c70f56054c6f3820b06e23c8c2da8a2b1e490dc66f381b90f8a1cba105c7ab118e054c6f3845d08fe002c23d820d0426085467c86211e49054e463845d08fa11fc2d185c90f8210a41be910308f601f43e287c902a619cc103820d04160dc4650904f1bfa14ec24b8ddb098b108419d4371841a002c07484971bb60b36211833a8417440c23e847f0b4610a403e81530ce6082c16182070526083437586670b3e16940b1800b08f6083c109821506e213143108163166e06dc87a9061039641e416644c59a22015c687437180fa))) (q (q (ReplayFast.packedGroup 6 0x5849fe84c092c3258491d838692c30bfc18181c309812386470878292bf11fc23e84d722791d2e17c9300898313043a5880a92bb11ec23e938c8b4711fc23e81330262168a1b8c2dd21dd0d8e1b883631171256e10993c692b3042c23f85610fee1dac594837116a235f21b8c371117a150c430495785ba4dfa444c889118a12ac4454889895212b4444491584ce2452470c7870efa23843b647578e8e1f9c3ab87f292ab003c2c8859302851e863cc87ff019a1db23a5c4c10e961e623a0c7470fc61f743b5804f125113063a0808509811d063a080890f4124fe0db8b008eaf05a44804255801611ec19387570ea624fc3ad421d801611ec1938895110a24fc45441a98fb21d1c3fa87f10fbe1f843f187dd0fce1fb43f982c702d2178c229821d04aa06a24a9cb9f092e2f5a4a3c47f08fa251a260c74b0ead12f626084bc8e9725fc045874a929f07144a788a480c307f4030819c92a31e643d193ee929f22ec40d88e11119253623f89e492971fc43ea87eb11c21f8a49ac00b1269252644280510fe1251e09981310b4124d613b893380d2068225ec817097a206a490c75d0e961d643a988e186564fba466c0f50b91231e89c85728f93042c31e87f70fbe1dac2a380f51a0d18f632181910c7a1eac43387c910c92276085875d0ea21d1c39e80f5032103ee00780fb0b22050a341c2bf0d051bee2568e5e84af07b40ba825700a21bea3e4c4a91cbe37d40c684328f8b22e43f888b70eba0644254804508651d9607b90db05ca09342be830105220a2c0cf876510c221cc45c87f104b60afc2f085490f8a090411f8287161641da3e2c7ab0f83390c2478e5e8f5708ec6df818f1dad1d9607686430c7a33247d787430476219c42b87df0bc20994141818f031215c4576867e8e873b241f98ed08c7b03b431e83f70c52374c783818f0fbd1cbe8d4845115c91cb639687b501361d0a396c09f01321d32392c7e30d1e1faa1adc35b0ed51c862bb858e8e130cac04d8b428dfb31c475781d1104118063dc87b5215205d42d6cd990326397a0acc1f303b503de0ac847f0b5a043407b86010676109417685650c86125436546d588fe0bb424a86428d9711fc212856505da0cec32186cb1a0d1b361a287e28d97002c23d841f1f7a11fc176803f092e376c7848eeb1d2a3b24046802904763c0c42c885f00fa0c441d888e08cfb14ec09386988c87465c3218e4307e6395a321c3f507ee38ea314c23d04824f5a300c42301ed17268cb93df1a0d15ae28b903a87f7355411e8d8085eb35dc11e8d5081ef05642d685ff021a11fc005847b01ee15dc17a85751f6210841de8fbd130a117c38581a103221fb217ac5770bfe043423f800b08f6108417a833b083a465c7de845f034206441fd87e322ea2daa22fc00b26f50fee0d081910fbe1dac3f18bc5047a47541a28d6081ef05642d685ff021a11fc2b285c901ee06843ef87ad0fee1dac2a3825b1aae34ec69283fb0c521c1c08a856f0196084c28a82290fb90fee22f86c7092e0fea07bc47f0b5a15940ac85ff021a03dc69d83f1891a34d207bc47f0b5a15940ac85ff021a338c02285c90b5a05642ff810d01ee0fc476d835327ae08f43dc877710ce1f7c22f826727da0194816860087e316b42e4856b02b217fc08680f708fe002c23d833b00da01a40fe819f04e2190c6a78d5307e2354484e83bd0b220f0c29c93d11aaa417c63f4643801e08f43dc877710ce216441c8213042a1b54253886509ca138c41080b710ba027c53d456b808a11fc2b281590bfe043407b847b1a4a3464690823d0f721ddc43387df08be099c9f6856b0c52348c320860103fa01940cf833b04e2407429c8d1f0b224272300c7b9001e1d448d1882105c613b40f880b303b5172623f85ad0aca05642ff810d01ee002c0078187032201b42e486011a4a346468b8d21047a219c254886509c6139441080b703a23022300c187001604342ff819100da11fc2b2818f1afa0d4c76d8d6707e235ca2e4c5ad021a05641a98edb232d06469b085c9032117fe49991e50ecd16b607b85ad04da042410545c9831a4d2a0c8d3611a2a064469045ad81ee0b7c23f800b08f6092c12681090aae047421182ed083e048419d86990ad33ef40d0853b09fe1fdc3ee87ed0fc624a4575851b139e3f041a58ce489ff11ec23f853b00163ef427f8aeb0a56220a27fc3d108f611fc29d800b1f7a13fc41e872b125113fe23d847f0a7649740378213108e21441e783c9095a3ca221ac00b08f63ef40738883108e1fb429592af24b9056607b8159021a0b7c084826d06fb174c12642c393922df40c88da68487090c0c881931835090e610818d1865056607b85d30586056443987c702c603dc007857d049e218412188b91fda164445d837d086a08144258531027e0ac482a8225044e1e1c070851504b222a402b8d070896071411e84ff102a06d468a453181ba08f46a54435848622e41be8d57092a34aa1bec24f0869090e161815901ee003c1be8243088b16440a242438ad2093c430887308fe11ec45d8445109614e41028519048511162b4800f08890df62b482c302b203dc0078fed0b2214c422288bb0ad211fc23d837d109514c6127886110e6003c102884b088b04fc168c47f08f60ac41129003044d0b0e3e3815910e60b0c07b847f0606) (ReplayFast.packedGroup 6 0x1dd209bd175250e1f8a02fc0dd161221c440881a5105501362b5805f009a106c02b404d80be106c09b8269021611fc2bb85650452017c35190db0ad60c0c07b800b08f615f407285a30266251c90380931316411c4b0875b064e0d5426780c912da22743c38963116e0134219475b88fe15944b0810b240e002c1ab838500ce02a427e897e8b2f12444e744478f0a1fb4026875a826f15ac351805f01ee15dc13e81371102002c20d80e921b60bfc181847f08f611f40a686d9088e0e1426f89550ac2093c0ad80c50981111e86d841b130e11bc21e84470fe21fb41d887f2888f106c4c385970f0a20443d288ab02d6111c5c680ed05391b6600580e910a21dd43ee87ff108e1e6c80082a10db12206005841b01d215dc17f830306aa23f4064814d11021dd43ee879b110f16541e84881930e0f44384c747010a1e5a370c1d11802316232ec2790fda22bc41588ad0952273c6c98da703a2308213ccaeb01ce2c244e79245031e082e0e887d881f71dac3ee829d0f2d017e17f8303038215dc2b580fb021609a42a480f706061a8c0ad80c505f6076c076800b00da0cec105865d1faa017c3b587f10fc61fac3ec8747009e1c2202fc54901ee002c13c91e90dc2017c4a380e312522144256883c80bf0cec23f800b08f611f42be84cf0b220c8c2c38885111621f4443888108b6178402f46e186762f5c49393c68cbb03dc1cd84e32542133c89f420b8606031417d81db0aee002c03684bb04a611f434791e927d249ac08b862f0dea13cc1cd865d0b9e1b8427d40fb92b2082c07d468f801601b43b587dd0fc62ca43a3804f124d152623f847b0b6a14e207dc0f712b2481c351800b00da436c18180fb0192152207dc56b0d4615dc13e80fb045216d44ac847b05fe0c0c23e894881f703dc4ac847f0aee1594351827d084e11ec2b584bb05fe0c0c23e857d07ca038407d868f1293138c80c468f88fe1594005806d06760ba43e4876b0fe21f8c3f58b510d1d1f260c890a9250e08fc11d87c085d3219c42c88610f3a217443485e105d1152623f85770aca024c005806d0676003c05a889d09ca1f2428087f10a92258c45b8949225d2566351856b05f603dc89f85a30b6a0584005857708fe1584127827d045203941b1806d06760f944ca80ab132625648f486e117e126567ea80a9201a264e4ec84cf09811a8e86d856b0aee0bec07b800b08f609ac138810b0d4644fc2d183630b6a038c4c8841b07d60c8c0b084cf126a02ac054897a9323042c23f8565131e26443c687750f0a1ddc28d898711ed26464c888671072217c28d80d31a21264607a8d3b0aaa4f3c2ca879a931f042c45c88611152212c28d8cbb11ed1a8e135810b08fe15dc2b2827121b615ac07b800b240e411c351841b00ae03a435b83f711722184454884b0a36034c47b43f7919a219c41c885f0a36034c6788c8907ee34424c5c39724751ade085847f0aca1e1c3c687750f0a1ddc321851b0a8e3c5479683f307f51a8e07b847f0aee09ac2b2810b240e411c049827104a60bfc49a80ab01522bdc35b87870f1a1df43b687750f061ddc3b885e10a8e0cac0d3829b058e077c59786a28d6f0bfc2bb80f708fe09ac2b289350216481c0d08af7015202ac823809304e2436c129857d02ce262c321898f10ce21644018821107221742f0832b034e0a6c0ef86b72096073c66482bd1d19263e07b9207208e190c23d89890c5203d42bc898d9ad64f3c9e3498b82ce0114138826b0aee094c45c88611096205441685e105360b1c0ef82f70d0618c44398119026203343d3490190ce218c42d85e1120221724c4c33d0c8618a407a8d6b1a4a355c4ad855492ff25fc3c391910c8525fe19e8167131222e445a88a112fe22524c4c1670c864f9c466886710c6216c4bfc5e112012586085897e8ad715ac17f80f712c217144a349618ad611ec17f896092ff1dac3ef87f116a217224b6c10b240e024c823847f0aca002c4b284fd00ce18f444e49658126411c23f8565001611f427980a900ce1f2444e4963917212a445b49618af20532370cb3125522cb22b5c2ff0606070c2bb80f708fe11ec4b0826912ca15ac89f85c50a760f8c4c5896c8ad725944b0826912c603dc2be898909c61b8420d82ff0b8a002c0718303038615dc129897f0ffe21443cd87dd10a6211c42782a1095215aa4bfc2ff0b8a0c0c0e1800b11e6452c4c383d11316019a370c2ff0b8a002c0718303038601b428286e1131625fc8f48928931702ac06246e18aee094c3fb87dd0f2e1fe4594914b0dc126264b082690aee11fc23d89550a7115ae226856a930f32ec8dc878492ff1ffc57f879a92cb15dc8b1896492e324a408883d092cb03dc4b0830305f611f4127815b03b646ca4b0c9630606002c4b08965083601b4064496582160bec07b816112c202a44b289630aee09f423f8565001611ec23e80e5045214dc07d84f492df0e1c260496582160bec07b816105fe0c0c0e1800b0156259407283e512d925964b1810b05f603dc0b080ab05fe0c0c0e1857704fa11fc23d822912ca14dc1f1896d871613024b2c57702160bec07b8161015e11fc2b280fb060611f48c5496381ee25944b1496b8cf231fa4b4c84b1072259e314864292cb0c0c23e80c5015202ac8d9496384d6258608582ff0606070c17d80f712c2)) (q (ReplayFast.packedGroup 6 0x436c23f847b0a760fda091c04d01ee040410c815f04963e440058101011603dc10c80ab08f6048c20e8fbd0982262c1c242198116003c1cd843d11e9048e07b8451227e013424d83630246109c1e1831b0202022c86d800b00d22edc10c822500ea17542e48d251aae1dbc64545c98b9217322eac7630eda021439e45cd974a125c5ee45c9802e04446808fe119e50866005847b001e0a2c10c85b902860fac7df832288a303dc080808b08f611f44aa920709fa262c27184db12dd0c6e080808b009a03dc23f800b001e11f407180e507ce089c93182f90566050c0b0859f0156138c18d84c08247040402680f7001611ec212841f1f7a0fec24d82bb16ae15b4091920713160e1436a84508adb10940d086cb1172218444287f1274612b43d58e5e87f7013423f8fb50baa092c2b242bb883e109434c804d01ee126c15d82e988f611fc29d88b910c21e9c454884b01aa04ee28d88f68203022c02680f708fe002c23d847d0b46251c22782e50202109420f90550a76171409d81611316138c19084dc85771b54365413b823a0532080c0f70b4604c4099813b0202106c21080f70b460b94026844f060a077409881330116436c23f857d02b602ac057824b0aca411c27183fb04ea080c17482bb0f0d0ba613382e9119a2054439882d052a0afc0d2828885d32184401885710422194431875110be0a54160845308820eb483f42bb88fe15943bb85b30ada1722101c1690405040607b85a305ca01342278305026204cc045800b027602ac03484e303420402101c1670e7904ee02680f7240e249424d810a820302ac05782028117013407b810102be022c0eb8304811704ec04580f7020248ec180844f12aa0aec0e2800b08f6108420e8fbd084a003c23e838509b21c8403680c909ca02d215dc08b083a002c21280f7089e039409d895505160ba415d80570451113e15c894685d348ec005847b0116108420e8fbd07060a2c148813b084a0cf42be895501ca0aec4a788e112a208a428a872f019e260209dc08b01ee04040af804d02b6092c23f85a30ace44fc09d85b70af504ee0268305027616d42bd413b857a040c20e8421084a117c09d42bd801e07e40f780b48277068400580e5067a252c470888712a1022e07b810102be01340ad824b2476436c2be813b057a0ba42d1913f0b6a4f340458450843311fc23e85b704310ba6080804d03ae067c09d847f08f603dc080815f009a056c125856503ae0c142db853707c6106c20f833d001601b43b281910e4a1fc215ec13b08fe03dc080815f009a11ec0eb8305056e0abc29c413b809a11f409d82bd09de0b1e23f847d13b207ec33d42bd81ee04040af804d02b6092c09d83630b4615f415e88b910c21e9c45e88a1102a178412d81650596118415085cd0e76412c0ee82c70aa50af608080f7027601340af82bd03ae0b1e23f847d209a0c142dc859e857b03dc09d85a30202057c026815b049648ec86d857d070e022e23f856506c60af426080a9058e20643d4808b11350b1e2f0825b05d2203c3cc87fd101620742308165058e0e742278fcc85d30cf49f782e90f46108c466876285d30594150808b1122209c44f8461058e077c13742bd8f3a200c045885a827703dc080815f009a48ec23d847d0276251c0eb830505d20abc15e84f309b602a44b744518f4e20540458894857b0ba411480cb01ee04040af804d02b6092c0eb8305055e0a44826813b128e0cf486d84e507f6178415e88610f4e22ec439882d102a096c0b28451057e077c4c142bda1b60cf407b810102b6057c026824b08fe15940eb904d05d20c1415784e50eca0af2341c23b0e850af623f8565067a1a0c42b8821100606946a582bd1a891a0e19e847f0aca190c1fd85471b750fee23f85651172219c41988771032190c0d286290ada352a174c04d020203dc0af847f02b6092c2b281d7209a0cf486d83fb05d222e4428886710ee190c10286290e864f3a1fdc10101ee057c026815b03ae04ec4a3800b08fa13cc05483fb083e03ac0cf927287f7040407b815f08fe01340ad824b0aca11f427980a903ae0c14049833d21b6067c3b289650f890fde23f856507ed0ba608081d705d214121fbc3f70d6d0ba607b804d0202057c23f815b0496159409d894703ae413418282bb001e139405a89ed067a436c005857d0976163c3b2915725d20ba4071919100da106c1fbc3f7131d0ba619e847f0aca4ba4005847b0846107c093832305d21c2c1fd88470a3222c20ebc00f08fa075c864413b88fa255415c83050b8a075c4e24101867a436c02680f708fe002c23d857d02760b94903872b084a108c20f8121023a04047de81a10d3204a429d8131128e13fc15c87df0fee1f743f687e1060a178457081dd0d051cae07b813b240e0b94026837d02151a8e22091e286e31f748a588f2827711fc1b8813b0acd16564c385950ee90dc607b85a321b6013424d812902c20b847d4412b8a762642094c33d08fe002c23d810b22aa109420f8121023a3ef40d086990a7613fc3f887dd0fc61fac3cb87ed065603541ea8442824714fc212837106c50136026842321b60134091812b0aee0cec139841f025213fa091c04d04ee1fc413687df0aee1fdc2a381230d9515ae8f4874727921daa066c3d1064e1df441e80cd0f3d0c9e029852b0e56) (q (ReplayFast.packedGroup 6 0x323c07392af108d062e23f847b0a6e002c07283f504aa062a10ec21d010a02ac23e804d082a106405484f308be455a10ec085009a002c10e841908260c0c06491a704e20a2c4aa421d810a02ac0548fa883170c9c2218810810b013420c808508a2114c0c5821c88a703841148535128d087604285a31f72002c23d82bb1f7a01a422881a10ad6083423f8453090214dc2d28591043a2f045dd924f17522dfc0dc80290fc61fb41889212843b114410682bb001601a41018219001e11f42be81a109f213ac2e984e306720dac9838383043a2402275c88909d513e65c48bcf17da00a449d44eb83421dac3ef87f71652099c0438b9e890302142289081128d114e005847b05763ef40428451056208340348219009a0fb425d8057044e09c409989470b4a114c17491e91112493c5f78b89179e2fa41e385f088a7002c0348203009a0fb4007857d099e174c27184e50672240405a8453090213ac8f487bd0d26026c3a344eb8672002c03493070d3e0876955823d031e2b6c10e4481826e2ef424b8b9488a7002c0348453090204dc5a04481847a30ac6188c2d167a306c61b834527a5114e005806918ea2d346358c5b18c630948f4877288a30214145844f882601321fdd2cb10710fde3b580fb0fed0fd623f800b08f6039429b822887ab06dc5c443d3882e0df60058069069b06841e8868e84f301342098056810b02140c5c4170099021615d800b00d2062c13c81a101090c9e64881b719710bbe06e81b716f5021e11d823d25ad02163a38797010a1f540e284d3010e1f9a13cc18b057611fc23d847d04f20bbc256879f0ea6021c042887d13da201a177c75f0f52021c042889b13da2062163c867095a216213cc2bb001601a48f4818b04322ecc5c481b704f21d443ce8803010e27b442d42798576002c03491e9043211fc920869e83170aec0058069043209e416384bb05d247a4444924f173e2ecc5c4818b036e0d34193868b05de1bcc3c687770bf208f4900432784322164193880685df1a2c17786f90ea218c411d8116869b08644328817064f1a7c2e9895e85df0eac34586f90d0a125c1a642e9801601a40d087df0fc61dac3a38b290fea013c2f78b9f177e1be411d863109d50b1e00580690342071416387090fa90b1e0e2800b00d247a49f4924f0baa22245cf8bb317da06ec40c8807102e200c1d4823d227509e613c800b00d211ec0d0804d08fa13644ae84dd0b7207043b480e30d1e0f44209825485771054026428b801603a4227814c84f307142604255930e16543cd421d8eae1faa10cc04d082a0134082824f0abe168c16e824b04da002c13480e304d6469c2ac81ef88f611fc209840307fe14ec0d4c4ff017e1f720bbc3d51d8e409c6d9410184521e1c3c687750efa1e3c3c1851906560f5476340f7917e22bc22088b908a60ec407b40fb84ce244c8cf40f787f20f4c36186c881ab4f0492740bf834208a4005847b1f7a24a409b83d5017e220c19387ec817f2bac80089cf068e1f8a026c0f701aa02fc15a894700160134212841d0206022e074814c809b03dc06a85a305ca0134045815b04963e448238093017e251c49e92a1026204cc86d857d01f616d40e240fb88f6276417282b5060a07dc12581ef03f2077449e800b1f46053406585e901f601ac080841f0ada25a40bb87ed0fee146c0d44177801601ac10e863d04a90406005806b0d1e25b43e4886081f7108c3ad408b81ee03544a380bf127a4a842d182e501160134903839b06fa434206ac0bf009a03dc23f800b08f6035407d8421083603948e6853b0202458c24d810b1322481c1b1410181f6106c210804d017e002c06a80e5239a03dc0ad904707ed03ee07b808b0676035407d841d0202086405780ab009a0fec24d80bf21b611fc23d812312aa138c0bb853907ce47320bbc00b00d22c747d180e30d1e25b40c8878712e2212a091c47d058e13c2080c04d01ee0574174810a81f70cec06a80bf0116013407b847f084e03ec0ae815b021647f41cd824d254210f42e985750a52134c8e140fb809a02fc00580d501ca4734213833b011603dc23f821902be02ac1258069163a04042b3857501f61dd442382ef0fb903ee00580e5130e03ec1e88b510ed5040602680d5084e15ec05f80570389035605f804d08fe11ec2128423083e03547d191cd00ae14dc08e8b570e9625541fd824b06c615b206ac4230676107c21280bf21b603dc00580eb01aa0fec15d40d5883e11ec23f84250a76002c2118fbd02ba056c09091fd034213fc3f682790fb902fe04590db01ee11fc23d81010246056c1fa839b087a02fc2128423083e048408e81a10d3214ec27f87ed0fe21e5c3ee87f301aa13e205fc00f020203dc091815b01160fd41cd843d02860a2c0ae80ed009a1204005847b0216093429f9163062e250c210841d0aea040c05f91f902ee01a47de85cf0406178c07d884b107a211c426874f07561a8a07dc00b01ca261c49483d1088e1e5c22680fa87eb03dc091815d009a0cec868842105d3458c12641238202436c026847f001611ec091833b23360d3c1a98423084203940d088ff063614ec17486d91322261c23783d107ea1c2c3f6431b88fe11ec22841238202013423f847b0246108c210841b06360fdc228c229044a16dc29b43f7809a03dc10c815f0496) (ReplayFast.packedGroup 6 0x1d9a0f4c1a101c10496042804d0832048c2e980e10bae4dfc08380f90196104c20a800b125201a47dc81fd118610441cc80c4824703e40658229009a104c20c825505ce053207cc1e901f20b9c0268415083203e4070800b08fa048c2e281a1024a403422f8069031746dc278412581c201340d0841303d207fc0cf8271024a0532091c0f9024607a207cc0e1010e0214026800b08f611f42e98f97082e03e41c1827704e2041c20a8413278603a40c58fb9051614d4461841109c613b41cc84db00be09f441888f2870701340708419082a0c9e22f81a08277111c649851710a103e60f4859301c203e409c827f0ba63e5c0268087010a0fb423f800b08f611f42278277020e105420993c3077e03a4265853511861044271921909b60e0c479813b064d113e02680e1001641340fe841503420f4e20c806883d30214007845303d2166c0a041e988a60384026841703d20b541e9826b0b324dfa1e9c1e9009a0214070845307a6120416a8159015a11fc007914309d507a6026808501c2105c1e9847f001e11f427a8595073207a413581070ac6450c20841e9809a038422783d3082a105c0f4819e8b334a34125459581c2013420a83d3089e105c0f480c509031054232c00b1265116616a8f42889f002c0268443882618521bec26b033d0a8610e8068851708a41458cb884fb301c24a8bf884df0efc46141e9845207f40ff837c81c3021413e80e1044e498c15889c0822b177c2f088c881c309f411480cb08860214026800b04a615dc139828d020e469c070841504de04543ef82c70eee486c0efcb9f092a2fc208ac163010e0b2415087d50fee1dac2f080ef022a18c40ef82f705460a543fc85930fc1077e0f481df0fea13943ec42a1832242a407792870f1a1df411f823b0df509be13981070f5a1ee413987670f7e064402990a881c3002c13e804d04e6469c0428443020e15dc14682530452032c2be80e104de1eb43e687d30f721d9c2a182cb0b961cd420a862d14621efa137c27308ca1fec435879101de4e8a070c00b04fa013413991a7010a110c0838577051a094c17d822901961da4043847b08fa15f4070844f04de024c0ed84f109ea40d420a93c30ad6141420984810246133c95089bf073621fc1779191178a1f7c42c885f0622246a137c57d04fa110c11480cb04a609cc22c80e1801609f40268273234e021422181070aee0a3412982290196021c23f857d0f621eb43e687d30f721d9c0f385430596059c1378f8b05460a5415087350f9e1eec3c985f90c5a16640708633022a0efc3e585950c011166227815723560b24435444f8c8a191c3168739229221ac3c880ef022909f6026841504f908ae1bf822a888f1474649427d810a0134005847b08b209f41818447040201ac9e184130832113c4c2856b125214d2223c27d06061164042804d001611ec9e184130832113c4c28535082e002c0368303130a24a40428107009a0a3415d841111860e644e7865d15d607cc223444f9ee201321e9c419009909f6026841904f90a3623f924084fb1164026800b04fa0a342098984851b116413e800b010a013423d828d089e3ef4182841709020b9c1e9833907fa0e6427684e30cba14d21e9c459009a02140838417001601b40f7844f1f721042173c2b9024509f62bb827c851b116402685d705ce104c14642e7801601b423f847d09de105c15d84f1145a158c1e9856b0d1e035434f8838851b175c22c847f22e6175c0428459020e01341468fb905ce165627388c288b3013400584590832113c074446f9baa125c6c94459809a104c005804d083201b422c841708de1f743fb876b0fda034c28d857b9966157e24b8cf088df013422c8fb909fd11662018405049d110e026847f08fa1da41348a270c56089c2af82b30b3d052610d8fc08277002c23d832316122bac221846f0276487410a87b910b23d9c5738459029115262f08fd08a6b041c3db8839108e1dd4077870a827708a4420885b0276226a240c419020e104c20c800b01ca08a412a8417234e07bc1e884810fbd13ae20b84190ac6041c46144d784761cca269c7b910ba027c410448189c2336424a8ca688e72ecc0e88b468577222459442af904a20cc25687d883f700a483041f9831613c2091c47f08fa45042ce408783f2048c0e284d70576134c0268413082e106402b808707ea1da435a40878016013420c8069082e104c074808683f307e457b86b5055e07ea1a6d3c30709021e2a481a10d1e15ac927888924d624a45d98bef17122e7c1318851010e28aa0fdc1c50246134c026800b0826105c20c841500ae03ac12a81fb23a60d320fdc00b08be01a417f8af68247048c0fd89ef0d6a114e04289c088a31cb43e18759012e20a2091c1c508fa11ec26c82b703820c0c239818b024511161218b4683170214007859308890216005804d010a062c10ec41904390c9e25e8892843b031406181fd234d086611d870b108e0814438418b809a1064042800b0316474c57b81f913b6469a0c5c04d082611fc20b847b043a14dc7b8841500164f0c20c82190afa251c07283f503160c9c3b688031036204440c87990ffe096428c8b09047a1b8a193c04d08261054005847b27863dc423f8417043a14dc20c894701ca0fd40c5825505160214055847d127e137c91d83848517)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac5df47398a86355a39ac82710560c44412473390de229c2c088a48e5f002c23d85888e5b143c1df8413109106c603e81b0863f12241ee909f082a0c7a2bcc2170af11cae0268f928e4b02ac034472397ba04446794453805a114a384d15b2412041a0f9cfdb00fe3d5c05981f322011bee8af840d0786239c42446f38796085c7c046a180361a82347c3510345134648b84d10d1e064c71746e3892a2f421a7c393069e0ce236ac01f0042005c5a946d386fe422418a46cf8d9e12449c146cfa69a394226bc28509ad1b262468b9e8d87008c84183148d6f086c39f469f8042005c5c04693805200745c3468f831a1342346cba9168207445ca468b89222fa2342c18d0f65195658d86608c73084c961454f80fa006c811454b80fa06dc1bb8051088905be1ba84c8811f10bc142854f050a10bc802854b1f05014601086670cc2182c34d864b011e44a4028816e866b0cd42f992368b6341cc0644571836e1d220cad0170bee18e40ca92d28a3f38dc2178e2c88eb07f4034429f80560a7a097c3c708e9046e08d85fd00da07f40cf8271025d11e61e5908688eb0edc35c91071ff50dbe0268fc285d70854001429f88f611e47ed42458a460afc12d824484c311d41b791a10d1a17e4391829f0ae20bac13085b10a490a7e291851f053e16c223ac5df0bc2147a002c00525a906160e48444800b06149678f3125b211d4002804326160ddc9898f850cce19440c292cf25b247640bc844488eb125c9858185259e01dc798837725b200a485c41fb80fa0ddc93891d8830b4c4c03a81850d261a3c96c8f31005211ec96a81fb261e0204807802b25a211d434f41fba5b206dc0fd8f308bcf3d8433141858d0a4b6479880291e8e1a2c987868525b23cc401485e71efa19547a092d5031a07443d981850cd20814962447588ea0f2490b468f8d1e4c3c345d17f0d164c2a34fc63f1e4d1a3e347803b25a91a4e5f7848517d91a3e96c8f3100524aca345c49725a91a160188037261e45fc985467b9efa17cc7ba869d21c911a616a846888c71f6c3ec801282af118c0ab466d80fe02da32fc37f037e242438b464780f24cda31ec47708ea42ba319d209087e0512318c03700862dea310c34f2159186600c8b7a8c2b4cb46c34601892237da2dfd3291b21018e03185be8be3009412883ed0be1175e1a88fc88bab175c01f85d48baf175c60580351671175e01d80390bad17c61e5821b211a17bc35c81870c364a2c36945efa2223fcc84645e9869e4b8a2f1c40f2676109408545d780622d9a2eac03900662cf2001c1b90006488a2e6c18f004a3d1c94f45cb8c3219ca2e4c399230517162488e2882e305c483d86508b7305c43eb86508b6f422c96f41e9847607a22d7c4951b9d168e13f842912490da684a861f06d116762488e828b370f0c02b80e68b3308540b84595809a0c242c9c50911a116460db8c1e8af30a142d389028abb01dc1bb931e82e3064c00d81708a571434367429980ea3352053c299014d14a61f386208a4f00c48bb44f984821eaa265c07715a9120600e865e88a70d3c519444f879619b2052c3ab014904ee1e1813a854b0a9439743a38746149a223c07d2635111603b88da88570c2c940438387564782192c2dd0ab90c6e03e81ac85cf143c81240f3800203ca032c06527110a36183832484f300a41ba81b900fa432c85d842b0d2e1a747a086ad0ca606bc0d684c91ea605cc16081e1053216bc12e90e683d308fc71a419b837e404a070c37b00ee10bc7ad408585c20b6c083406f892212345cc84031749013623d800b08fe01340708413082e106420a853b00de02140f491f503360c6c27381db04e246dc15d8399234e15ac4a941e9810a01bc070847f009a105c23d84130a6e169429d8279082a002c9e184190af2117c51681a10ad608340d081e8810b038423f804d082e11ec20984190a7610540428271064d07e60b187670efa1e144b9879112461e02043c25904ce219a042c085010e013420b847b08fe0384209853708fa07e2121c2bb0fc61fdc3fa82670752231a043c04d080610141278087082e11ec20a887f001610648d3847f01c2104c29d820d0a6e169413c93c30a0a08042b582ef09f22f1416387de810b013420b806f01c209e420c8085001e090c282820101620e6c21b82e7051a448a173c30305fa013420b9203251a0932121c04d082e11ec23f80e1082614ec29b8419010a11f427885290bae164444b8411020e09a4126406f80160134042808701c209e420b847b08fe104c29d85370b4a090c037809304390a2e24b8e7c84fb125c24a8e9480df0134042808701c209e420b847b08fe104c29d85370b4a090c20a8419041a002c23d93c300de469c138845e80df0ce400781a104fa02dc8c082bb00de3c2c24b8e5a80df068419c828b0faa201c408806f0a560c444be428b867211bc0dc80dd092e3a3a13ec1a1206a049415d8c4518da06e46104243882a0ce4005847b2786106400780b300d206842b5824308a204945a48b3f03722cea121c415082e0684106800b08f64f0c0f4d181057613e2092c7d5100e111412185868247472c5d540f9868a0d0c21940e181f2032c114804d0826106404281e9008a048c2e980e10bae4dfc005847b082a3ef40928fb90a6907fe3ff876d01a620420b1c16302ce) (ReplayFast.packedGroup 6 0x72c20840d5925220e2045c08b001601b4037856b009e0cec23d841101aa12fc28d87df058e216420e8fbd0b0d03562b5800b00da24e45b48b6704162ce2045c08b001601b4037856b0baa013c19d847f08f6093c0cb84e30ac215dc20e8575049610447de83bd130a08a449482dd097a10d492987dd103e069406a84d0897f11fc2b392070ee512f62b5800b00da24e45b791bd16d9022e005806d00de15ac20884ab009e0cec026847f08fa107427883bd240e233c3c1851b039501be027833b009a003c23e8a2d018e40d417e830124060a3c1cd816109e205142ed84390f05013e005804f043a013c045800b083201b42b58411091e01ba208c04d168e2e7c2088bbe895715ac005806d009a1cec15d8b47173e10465f98bb309ae2dca06ad24f21660f4406a849101ba2cf45bd8079253503565a38b9f17660354323408b8832022a0ffc47d08f6137425e84be83f307fc2d9882b01a6207a045c04f00160a840d0405b892e05da027c04d0016003c045824f2406456c2ac81970a7e1064027826b033a092c022805b0e4a0be47f2813f08260ffc87c814d0196261428a81f90dba232c3e6888b115e24b444d404f8116093c2ac92030832013c0e4800f03de09a412582f902be08942d880b083df104c005806d01d207ba1d4c5b30dba02b622e8818811702b420b808a839721643ef84ab10c9022e20c808b0a7e013c0e4847f0ac6068420884e305762e7c5df8bb316e6072c8c8823b10b2219c1d48864882311ec0d084190116013c0e4800b278615ac0ef80ab08060f4c20887e30f5a03bc9ea91dc8823014c0c880ef0f7d0f4e3be878d23221dac2568e2f068a38f2045c08b07a5077e90d8776814b146c3ef82c703bd022e0458417015a068420c804f012611ec00593c3015615ac20883290a361f7c0f080a48a372f142988b94814b216443387df014a1d42208c4170342104c20c847f001610441df813308861d5c12a822505660fd21e9c0ad009e0724026800f08fa02c41e985db22ae13c21e9c2fd019102b620c845f0117002c00782ff0f4a02b420c84130e4a01b409f8271011502b605681a107a502b62bb8419015a1e343bb87a50ef20bec02781c9009a11fc23d85db0f22150c20987850e6a09c43ba853b040a146c76e4735a3221dac2d68ba4815b10643d28303009e072423f800b001e06841e980ad0826155422185b1016204cc1df8399082115561e887e10fbe0b2412040ad83420f4c23d8419009e002c9e180ac87a715dc20c87a507da0e34026847f0ac6138c1cb82bb07fe10fc7f280ab0ad62f845f98bb317d201f48b740ad815a032c3d282fb009a176c1e9853110ae1f7c0bc82408a632f149de8b6687a715dc3d2856b2436044405581910a621eb43f087f70ff6150c88b40ad819615dc17d847f015a118c2b18555250e486c1e987f68aab2f1492787de88c715dc2718399057604dc5df43d3819602b402685db178a1fec0888738859348749978554848302b406e804d24c20a1469e8111196d02b66958b950222329a027c0ad009e090420c87710342105c412800b001e118c1578053173d065e3d28196848302b4049800b008a106439287710f6a05443de882082a30b24077815127f1013e24b804e815b013c24b8735085202b41c6804d01ba0f4c20c81a10ad62e549308f7b072e2e6a027c241009e1cd41cb842901ba0e34026843f07fa386472293691c711cd605787ab1fc9013e12088250e6a1e8c41084190ee20e646978b9901de013c3da80ab0e991cd620c824101ba0134005847b0e4a1dc43da93c30e6a38646978e451b1a03bc3d9c1b720a11cd6209804d001611ec8bf83fd069a10fc39a882f0a3f147c715424184821eec1e988230832117c3d2c04d0f6d0f4e00580ad07a509063d1804d08321ecc120917f07fa1e9421f87ab104a1dc44108bc500a6013c3ec874d03fa06743dbc2fb05fe0a3a3d5c04d015e3eb2120c4190f461eec120882310ae02b43d5424188fe104c3d98411077e106420b847b00164f0c3d181390886068412080ad0f6d090641287711042477412087228f67106420b847b00164f0c3d1847f0806158c276882510421ecc8ee47a3849e100c3d147bb84fe1e943dd87a38f7a480c1278559083201348ad80c90f861e8c3dbc56b09ce1eda3e1c24f0a7e003c41288330ee202c43a6826702be0eac027824b1ff209ac15747bda4061064005837d00d91eee20c827f0f4a1ec400584170f66208442c8777015a01a43a884e70342013c3dbc2bb17ad1ece3d580ad01561dc407787b48f6301346a78d41050a35b23d5c00b00d21eac0d0856a8f572ef411d8b6e8f4b0134005917f07fa100c21f8419049e3f9405780ab0e4a20943b888210e9a013c5e247a388fe15842b184070db51e7e15982b107e91e6620f811d0d311e5e2f0821504224d8a3c9d067049d0ea61d484a722751e3e0058577083a15d443889850e151e0e23f800b08f63ec42b28577084215d47de845f130a08a43c0c0bf0a691dce8f285ff0f0d1dbe17e82fb033d1db615d89528ecf09543ab4765947a3f1c112476389ea021623e80851f311d6e27a847d147a3f1c43a84ee8eb3480c8fb475787a22d7c5ad91bd16b11d2e2b58b388e933d6442e41ff83fe07240d285b30e7f21c4069883a8e77002c03481a10576)) (q (ReplayFast.packedGroup 6 0x1054498847b001e3f141aa814307a204ac81e81f880df1f843f687f50ed61f643ee81e502ce097c160829301a646b2027c47f009e1054037824f032e14fc21085610846106c27682df09c6092c13a825304d609a405787e10fee1fb43fa876b0fb21f740f2816705820a4c33f90f0815f01bc127847f009e1054210856105be092c17f841b04d2002c21180e9015e061e0a6825482570b0c06e40af80de093c23f804f082a065c210856105be092c17f841b04d2002c21180e904d6003c1e8806709fa4462037c04f082a11fc03784210ac901be0278415009a002c00780af030e01bc2118edb08420d8c2ed920905fa0b643b9863303220e5c95c406f809e1084057806f009e04ac76d816902ea0d4c27c85ad0a3505a669d8d25031e35f2095c12b015e061c037804f0016108c76d835300ce190c6dd806f0c8602bc02784150bfe3ebc055818f249a1bf2095c0af10ce09942f0806f009e105402681690eee059c20d8edb10be05ac2ff920910d604ac42b82c50386218c87c8133128a1e740678297032a260a0e1c58507623cba095c04d08fe002c23d813d0262270c072812a82d734ec692818d16ed05a6211804e815f013c20a81690fbe10840b583631a0e21ac037886708463b6c3b787770bfe059c0438161012602ac05787511042078c16781a1008a0d4c3218faf0e861e5c41c82710b1e2194248913082d701343b785da82d301bc0278415009a05ac90481691a0e3b6c21180f50ed605d41a981a082eb1a0c321416b80de013c20a804d0842108c2ff8d0706c6151c2ed876f0fed01be0278415009a11fc430806f117a13b4210882d0846159409a878709c6482417d82fd23ca05ac0cf87f082d705d44b18d3480df013c20a85c700de05a6210836280df013c20a81c30fe201bc23f85c70ace05a445a804d001e050c4e189d110960aa41568815117605ac2bf8e00838701bc02784150b8e0224210836302d3108c045c8b508fe171c2b38861009a022c43985851dc239b411d8d84811722d422b8861059604c43b9911f0f8d0226026800f028627443d28301033d01be23f804f082a171c2b38861001610841b1842308361e1c454806f01ca1e9c0678cd9243a32d2037c47f0b8e159c09c813310e61dcc3e38d4b222e355a027c04f00de022c0e181cb03c228a40b48089102a09dc030821e811328a413b80610416227c3b080891039082e514827700c2082c3a8885b0112200a0b4c1cb00de070c13b80610116013c026847f084a0bb420f81a1024e0d8c87c86990d9622143ae88bd117222a442588b5075605a42ee90f10882115c89341e183c2072c03781c304ee0184045804f009a11fc005847b084a0bb420f81a1024e0d8c87c8fbd0d321b2c45a853b110a1d7445e887311522b841d586e883c3022c23f804f0396159c03781c304ee018419d800b08f60c8c0f0825707860ef4140844905e20b1c3a98751074a2502178c64310d6223c31483111d7e08ec6b042c785e2215c16582c685e30b14163c3a702d2112421283630a5d0a06045804f039601bc42d820b113d095e037808b04ae107c4594257839601bc12b841f10bd095e0f0804f039601bc105c54d0d950786027806f038609dc03081e1083e22a20f0c75d112a022440a81f7038a3e9c0e086b5056e12ec42587a70ba222ea0e5c1c30116013c23f847d049e1b6c2b0872109e1070e045806f009e052623f800b08f61094176841f0ac23ef412783630ada1b2c09387f1117222144548699095a14ec4258df502923422045c06f009e003c04580d505f20bec17e82df05ca0b6409f9055084a002c23d841f1f7a0134007814508fe0bb421f90f909da11f427182bb0a760e5c2e084d90386072c09380c703fe1c447558e5b03a231b20e5c47b08fe14ec32e837107f6017a06ac04d08fe10948bd8134811701bc027804d08fe09dc212808b049604d2045c2fd033d01be037808b26f203520c5c075036e008487140d588ca01ba045c06f126a03543d2806f0116068444c804d0016003c39281e081ab013c2bb806f04d6013417d847f0aca176c23e818b1269022e0e5847f009e01bc105826b0aca09c404583c108720ef419d839b27a20f6412b851b01a9095e3d282ff0016003c392911884170c9c03741cb809e0462045c9e300df002c036808b240601bc064856a80df072c0278119009e11fc0e583bd0116065c127806f001601b402685610bb2138c9e883d707b2092c15d8463045224a45f98bb3050a20ea0e5c08b032e093c037800b00da013c19d847f0416072c7f2815f049615dc2b084e30ed9072e037804d0395082e026800f0ad602ac0f0c14503970e5c21f408b80de024c005806d009e0cec23f808b01561dcc0c8876b0fbe1eb40a881cb0aca04643c141cb809e1fc43f1833b0396151c3fb811912cd072e6be83471ad5046623f82f0811715ac0378093001601b4027847f001e227404580b102be04642b285670aee138c7d88575130a08a449488390fba20f440f8257109d04662b58203001601b4026851b24121f7c410885910d61ddc92781e104c60eac2ee82cf0182184c30b862d05ee046414880cb051e215c91e828113920902045c06f001601b4027847f09da02bc27385670ee6146c0e58b7280df002c036804f08fe01bc2b5808b09da1d6427385670a36) (ReplayFast.packedGroup 6 0x15940a28c191822302c60b8c0d1826303c21482851edd05ae084847f0ac2093c3b9836302d60fda08cc04d05f2170c00682e505c23f52081c56b0149022602682f90b82013c04482e502ba106421180eb03420522044c04d05f2170402780eb011103ee16d8fd481d711fc23d841f0cf9022617e82fb08fe11ec007819d0832107c211853b0f321a6406d814905b204fa027c421084a013a032c00d0672146c3a48b6e809f040c005804f0a5a03a4032814d009e15d404440ab818615aa044c103009e14b412a800b01d215dc006847f082e23041de845f03420f4412787f10ed626243ef4065809e14b408185770016003c15c82ad01d604fc2108417084a15d412a88c10936117c0d083d10aaa1daa027c1030aee0134005847b0b820c0415c8421084a10742358fbd04aa003419c845f034203240d4400d809a11f402780650aee0224055841701f624c4084810b0b8228f424d8557001a13c207dc065009e105c2ba88c0815703ec055808900ca15dc027800b08f6046420b841d067624c47de80e5239a095481b845f034206a62b58756823303ec055808900ca15dc027800b082e107419d810902160464072849b0aea117c0d080bf045220f43ba87ff10a61e6c42387dd04aa098c02982a3089617da07dc0fb082e019207dc0ab011201942bb804f009a11fc005847b0676042408581310266126c2ab83c10a7e03ec1ac841d0aea3ef40d4845f130a02fc11385c10342212c41e883b10a6213442387dd10aa10d492e8283076210c20d4c00b015611ec032804f01120424099841d1f7a15dc085849b0aea11fc1e0813112620cec180814b056a0ac451e80c500d202fc0d240fb81560224027893106760e6a055c42100c90226212806480d70b4c147406580ca01ac20c833b011101ae0558065009e002c07d806d00d609ac083810b02b60872035c0fb00160194036806b015608040cf413b8276072c42340fb8156455c03540ab80ca002c055841900d2068407d41a5908e20ec40f87ff034a039a07dc04f0156100403584e300ca002c20c8069080a104c23d93c301da15ac27380d30f3e03ec4a985870946222a07dc56b001601a43f187f70ed61d1c3ec87fb144a4a240f182cf202a06f44bb87d481a711ec23f800b0a7603a40d440ab80d6019402780ed08fe002c007833b011201a449881090216109c1cd815d045a034c1e184e30ac2255c24d856b06061e94134850521e6446c051c47f0ac20cec02680a3173e2fcc5df8bd717e22ecc5f482851ec5028e157868d01462cec5bd81d116f9028e19d804d0146161c0c7926110d9028e3f887f70ed61f743fd8795042a150407d408980ca013c23f800b08f60484176841f023a1e642b4406b80ca013c23f800b08f6079415d80ab00d6028c19d808905da107c08e87991f7a14ec27f87ed0fba273c5754089814602ac032804f071a24c4084814f0111028e032800b03ca02ac23d804f2786101c20290a7014502ae027804d041602ac20c84070e1102ae105804f009a02ac8c39209021902ae032833b041613b40f2804f08fe002c2b282490156087c03680c2843f11ec23f800b02420bb420f811d0f323ef429d84ff0cba1f72055c04f009a11fc00780ab12620e5c176843f12560512105c47d22c2013c23e821f0242082a10fc06503ee11f422f820b945a13c20fbc30301890796032804f009a002c23e81a1024201a422f91b704d6041c0858407241213c2051c00b057601ac6fa8e5f1df63c3c5f8818d0d990226026800b00d21cec0d082bb0ad62e7c5f98bb3168e11cc142803b014501be17e8301051d019620a804f01da013423f842308363b6c8aa893102120574069806f04d64dfc032853f0ac2080c27180f701121e34457820b21f204f40998945043e1ea47d3829d10a102260278415084624c403780ed083604248aa826b00ca05749bf853f009a11fc2b084e301ee034c76d81e5011243e40cf81f70981079613a841b084604c481e821f115a21c4415878510220794160829513c6405210fcedb0836108c026847f08f606840228355033e0c048fa853b0b82039c09d81f9075103de13a82030016032c07289850266145410580fb0f0e1e2c3c4878501ee1cf2105c275117222bc46288bf0ebe03de1d686a280df013c20a8423021205748aa841b01da013423f800b08f601bc134824d0a7e1584271879f060a089411381dd0196039428a93dd02660fdc81984bb01ee09942b780fb0e1e1e2c37a84a909f5078602682a7051d01be20a804f22aa108c498810902ba034c76d841b009a11fc005847b08fa03a429d806f0f4a04c4147822304aa0aa4156856109c6136c1b883d106aa197436c40d388fe13b47e38561049901be23d841b08fe14ec0278415084604248aa822d1262013403784e30ac2126c17f85c1014e034c0e5c13b1926146445740d388fe158423d853b001603a40ca81cb015e034c262882c839711fc2b0847b0a76002c0748873059a1de439f8d10832b331c73b82131b55034e0d280d31c46074462940d3809a0a146ff8fbb1a2502be0268edd1e7a0a1475940a7909620ec423881f046a2154429813b0582112c053406f88f6106c23f853b0016108c074804f082a24c476d80ed04ea01bc057865d103e211c5758b0901ce063c37040af8836002c21180e9009e))) (q (q (ReplayFast.packedGroup 6 0x40fa09bc00d0fd61fdc3f187f10ade069c359870e81ef013c0448053009a176c15c85c1206611fc23d853b01ee101c20a8137060a043481c4137809e003418181d70a06117c0d080c3095503de29f800d08fe11f42b282690496089418280ed1262042428180f709e5021602680530112176c29f81bd009e0034007847d010a04dc0a182b92066170428a81512062055c82a8225060a075c281816109e603b420380f782b203da0abc04d0bb614fc006847f0016094c138827304d204d43978415234e13443f587f70ed61fb43f187f3073e17842b78167088211548934151809a02240de800f026e050c15c85c108fe002c23d8529207d04de0a8804d026e10fa0a8c04f0112014c02685db010a11fc76d83ff05da4f4405284270aca17048ff83d706020bfc125819f08be056c06284d10e8104de027808900a601342ed808508fe04dc18082ff056605440ad824b026a105420c8155833e07ba0a8c1370602003c006847d06ce02240ed89b909e504de026808900a6003c90c800d08fa0d9c02785db010a04cc23f800b08f6170c2e088d5099e13cc09b816103b605647e384070cb647d40f885650a760c9420d845f02a104de006804d0112014c23e84f30b8612ec2e0804f0bb6021423f800b08f6056c0eb80a9060a04dc29d8fb10836107c36d806902a315ac15d8bce826f002c138827304d2019c1ab84d105d1043623f800b08f608842944085837a0034026847f001611ec00781a9027e0ae42e080a5087e02140a681d70a52088418240a588fe3b6c1ff82ed07b2109a042c04d0572170428a9033001a11fc005847b001e11f41b3921921e6133c0a684f30a52076c0ac80db03ba07c4033835709a2090c3b540538112013c006847d00a602140868157082a1064052815b0ec5029600683390e5e11fc2b181bd001611f446181610dae0efc214813301ca05540a8816902c601b405281df047a04da0b4c00b01ca003419c847f0ac611ec29d82550592016c41c415180160394006833902a2058c12a84931955058e3cf827104490546006833908fe158c005806d014a077c2b58151015209041e94155801603940068339009a05541008cb523fe09520aac00d0672002c0728d0d02aa058c9c74155809a36fc6d68e0102aa0a1442b41638016039412a879f044a09c403680a5022206343b5415782ae02140278363021a11fc1de800d067a158c0298089037a013423d816302d214ec0e581331a0e022c0ba885710d6217c0e188628117022c45e41cb809a1e7c2e1800d001e11f40a1843f06ce133c8064169809a002c2e091ff057203a44c8416386c611fc2b1804d0396108c2e089dd0291055e086847f077a0214027800d009a11ec0858799025214ec15c85c0821b0214209810d083e042a086c085009e104c1b1847f0ac6341c042804f08260d8c006833d009a40c423f8563011206f4005810d0836107c2e082b901c6028c07793c702ae38946cc82151cd1055e164823b1dba086c6df4153801a0cf402680dd0c863894736828510e50436006833d08fe002c23d852908360f6420f810b014603bc9e38153001a0cf4270820504263d9443940ef9ad6390c11d8ec88147003419e88390e9233cc76482131bb502160298089037a013c006804d08fe002c116809f05fe09ac1368269013217041e184130ac2093c076815b010a0f8c20d83d900da07dc2b580a2813f11fc126824b020a158204cc04d08fe11ec17f82690a761702029c089037a013c026847f08f6003c09f82b90b820434209853b00a609a412684070495014e026800f037a04fc15c85c108fe04343978419082a1454819800d08fa13ac08386d703b202640a880ef00a6228c2a188a680a7003423e80530126027c0b4925103b503be3e685430fa5014e15f80ef02ae1c4c029415190ee150c43d40ef9116150c4474053801a0ce4077878d02a2011402981a10fed03be2a1825b0ae61e440778151068e1ec204cc163009a003c0de813f0572170428a9033001a21743bb886710ae21ac3dc885f10b2118404385e1073e0264a0086450c8217e42f285730892129c10540998f72003442e80930132134c0ac875083b3041c23f8563009a003c0de813f0572170400683390a2a06a4214820103b221743bb886710ae21ac8cf82c50e0e19dc7c6420b90b6133c4324201809a11fc23d80dd1a7638946cc8e6d1c9e390c71a828500fa010401481e5a68e17b20ecc00d06723f2c0aac23b1b75043628a800d009a11fc005800f0ac21e4c086836303961dcc6c28d4b1aae34ec14288770ef221cc42b8ae310de467c22d82370e2605520e5c42301d615b20dec04d162906a6026800f0282051415c828e82d320dc41985431041046611f80fb842620e2044c089023203ec2098109009a0be42e083e705fa0bec027800d08fe003c0a6813f08d20b4c16c80b71f621dcc1b180c508a2305a07dc1190112013417c85c10a2a170c17e82fb009e003423f800b08f614ec11280cb02d2109c0d480c500d206742b580fb05c6456c228833706b503ee17d82fd001601a40ce856b001a03ec23f81070ac602920d4c119001a05ae0ec866c82d3003423f8edb082a1dbc084816b0cda0b6c17185670ee60d8c0b483f682d70424006833d05fa013423f800b001e031495c816b05c60b7c16c84510ee6) (ReplayFast.packedGroup 6 0x37611480af021a125409580dc813f041c23d847f0a6e08a409d800b0b120034026847d0ac613ac36b809f014a046408a812d81ba39ac095c2851c45046639f8778822b1254057410d809a3b7c6c181191bfd029623f856308f614dc114804d014a0b24433886910ae21ac41c85190b02344a052c47b08fe14dc02680dd1966329c65b828510f1027e114800d067210a413f813904aa027c05292bd191e3234648807523bd029601080a501ba32fc65c807723bd02960108075014a33348ef8ca8814b4dac67c849319d5027e6428c7918fa4dac6404089810a013c006847f067a0424044809f0ee615940868363014a35ac6458d4b1a76355c692827f004201d40218113842642d2086c47f0aca01340079189027e04d417c814c813f11fc007809e81d708a4006833d0fba49dc0bb40e9801a1d249e3871512d619e427040db801a0cf44c640a588fe15943b98109001a0cf4027804d06c635ac6a58d851aae106c142873310da0cac439408988fe11ec29b810908fe003c044809f832e093c09f8561029a0b7c17f824a81130424026847f0ee61594044814d02720be415a80da811311fc2b28229001e04fc4c8918906c50216027804d08fe002c23d8085029602940448133013e03ac29b80e9130a1da413482fb0382041c20a87730aca036e06d85db06c503ae20d809f810a0224099804f001a11fc005847b001e027c83980ad016615ac06184511f8e0b440748539082604243ac856513a5030e0268b3f16822cec5a78b3d168e00840db8075031e0a142f540ad801a030c876866c813f02140448133014a052c027800d08fe002c23d846503fa2bdc062866d013e104c29b80e904e2261204fc04d08fe042436d87730aca036c266836281130294042814b009e013423f800b08f6003c0a2809f24120b940568161080e4f744a68305130a106c04484750341022600680a5001e0514026809f24120b94056816122a2101c23f804f010a11ec9ee800b129a261420d814b08fa0dac1f2838512f2137c4a788e105a203b429f80cb20e6030c490856b0246044c31786f501d6460438883a901122f642d38b4f03a22e9a075c00d278a0aec2e781ff0a020d92056c04d013e0294007814505ca482423e800d06d602140a5804f08fe002c23d81d7060a070405685651f621054074834d04e2137c8d385b10ad6141415d81ff17d902b6042814b001a013404f80a5001e051417281d703820c14049847d06d6013c005847b22b609ac134833d01d20f9420d838520e616c42b584df0a0a248415d84330b9d027e052800f028a11fc056810d01d615842b1809f04d609a420a81ee821b0294822800d020711f43b140eb814a003c0a280ad010a052c027800d049e0584071833d27a20d8c04580eb057a036c0ee830302ea0b443bb886710ae21ac431883902ce1b92075c24f009a0c140e0810d01b61d0c7d7817510d2215c4358581015e28ac75a40e3801a11fc209826e81b701346c28d4b1aae349414281b7100902b6042804f08fe002c17d82fd02be0b740ae82d1018a158c074841b00d2068408140a5810a052c006804d08fa04c409c828f1f5a026616c84f4810b002c07283c301c60834065800d009a11fc007847d0886466c20d83e707b60f940428a270252026417d87a504e204d40a1907306c610fc0a98367014a0db43624099944e0834026847f001e089c93182f9028604d4214843f06c6054c04c80a51b0a355c32b8d76814b00340528ebf1dd607a43a440a5801e003423e836706da02947688edd1d92130c8a340a5801a08ec04687491e1102666a58e791d52023474340858ed2106c8cd83c3041a013c08a804d08fe003c2b08fb105be18ac134813f0286092c1138fa3087e03b40ad8291147a0212044c5b3122a02b2042c00f001a11f41b3836d09e6117c0cf8899040615ac02982af0246021427b8b7a810b014c15785b3022618b404282ef08ba06d40e782671f9d02164038fef12361f52029cb8917662f3c0db8fee809f0134005800f009e02240de80530bb6036c09f80eb010a038c81880e4810b013c0448053009a176c00781bd01b604fc07581430a7e003423f800b08fa02648188fb10826106c04281612406092c04982ff04a609ac2e185c100da14540528137087e0f44095836722b2133c06487a1057615ac1ea40858112014c04c841b2336104c02685db2062013c00781bd01b604fc0758143010a0c3c006847d129a056c09680a5087e0d9c0a885c3099e117c06181a10ad61cec15d875717ae256c5c44151809a003c006847d0112014c0de80db009e176c042813f01d6026420d8413129a056c0968301147a16ec8d9412d861e0034026847d0b820fac15b8a3d0dae13cc22f8471206a130204cc04f0112014c02685db001e06f406d813f01d6050c006847f08f611f404c915f080e25340ad843f06ce03dc29d85c10b7a28f426784f281ef1e7c1124099809e0224029804d0bb6003c0de80db027e03ac0a1800d08fe002c23d847d02c2075c07b82ff0132170c2e08135014a14ec20a843f041a058c1b391a7099e032415d856b173e2e245d98b73007e4b0a07bc04d0bb611fc182824b056604d420a815481d711fc20c87270ac9036e027804d08fe11ec15c85c101ee107c075853b0f32036c09640f7809a0ae42e080f707ce)) (q (ReplayFast.packedGroup 6 0x13d4277872103ea117c0c880c906b50216006816b05fa014c20b8109001a002c23e808505be0b8c3b9842109e61c84062806d08a21d2a043c00b084211ec20e8fbd009a15d43c78d831a920a146aa408585fa014c20b8109001a11f403582db09de014c390847f0016159c3b98421018a01b42b5806480d700347d4405f80a6107402f851500a615dc027804d001626140448229010e214c3ba884702ce112c0458d03195a330466885a9050a20ec04c806b0f36405c31a86c7013e021412c823b0ab5027e00688450aee105c0cb8223109603b429f845b07f101ae114804d02620aac0358534811714541148847001611ec1e3809f0116333204fc5150452022442383c7014a002c23d809f0116039a052c04d001611ec0458ce8813f14541148847078e013c429844b001a2114005847b001e11f414282090ce619bc7a68f6b1e821c6404f80a506d610a41dc842106660ce47de8cda814b002c23d808b19b9027e142842f21fa023c0d88f550b1a0b3c1ce852e810f014c2bb85150016261402f8515260a08542cb8ca680bf1454029804f001a0134007847d019608a420e805f010a02240438785108e034410b821b1b1236746e08db7013236c48b48db500fa3f6436081830be50266005847b011710847de408780a61454065841d011208a41e783cb0d6e014c043808988fe105c1de4087801a002c23d8421082e0ce47de93c71dc9017e0298577001a105c02f810902b6126c2ab8102810b20e4434851d10bd017e0298577001a11f4127824b0aae24da029c04f001a11fc005847b010a022402f82dd00a6065c127824b0a7e0bfc13582690a72021c09d84130836466c03680eb02020f440c8811112e2214441e84ad0115021e23d847f0a7214fc006800b010e061c209841b233601b40758101032204444b893c717b5021e0268cd7198e32cc6898c9f050a21dc3bc87e1031a1b72033c067014e013404c80a5010e2fda04cc00d067a35547638ecf17860fcc0888786810f019c05380a5050a2ed2033c04d1b7a37fc1428daa80a7017c1168089010a013c006847f08f6003c23e815b020a0cf4043824700a614dc07b813b00ce026412a813302620dac08c80a7013e009484840a7809a04b204fc099001a027c0538213014a21145a58bdb071e2f8a053c04d184637fc7bc8daa814b06343ca409f892e3b1a04cc04d19ae2d846638cb3193e006c04c406780be021c123808905ba056c006800b08fa027c279858f1132019a04fc00b02b247e403340999a263de46024053809a022402f8105010e091c006833d02b60214027800f08fa0f0c20d8099045247d4315876505a247341f183d909e6050c21f836706da117c315820d009a068481a856b0186014c09182af0d1a074417792611009026602f8087048e14fc044800d020a0cf40ad82dd010a013c23f800b08f614e40808099147a056443a91f900d215ac15d892901150266006805f0112041419e8085009e11ec23f85390202056c076800b08fa13cc04c806d01d640d413191e9022e24a43178845103e1d3c2fd83a28133017c04382470b1d022e00693c7108a214441e8267073e3fe2043c08902b60034026847d010d017e044800d009a11f402f815b0216101c043d2090ec5017e0448085009e013423f847b00be10a409980870a72022c2b28fb107fe0fb409d8255198e344c47b8cd71fce33fa045c0870112017c099813d010a013c02692090116104c12a80a4811711ec23f8539001a0cf41b189910836040406d80a301ea21cc45c88bb1096146405740878112017c099813d010a013c006804d08fe003c23e822907ea14541f183d90786104c8cd8fb1087e48241b18153010e022c17a8d6122ca3492045c153009a05d411d8873117622f42c08ee0810f1ddc433886910d6215c3ce8087120d017e0448085009e013423f847b001e017c114853707b2104c20d919b1f6248241b18d0d138e0d8c005808b05a205d4138886710b201b40ef87df095a2fc202fc08900be013c23f800d010a013492680a9014e4824071809f067a0f041b1813101160264683841b02ea1d0c7d780fb0149029e23f800b0aca105449981ee80bf013c23d847f0a7211f4006800f06d60224042805f028609fc04f85651f6204ec39782551b9a272c6638cd719ee322403e91de813f11ec23f8539001a013490480e3067a0f041b189910836040404c8087117222ec45e87a7109622d428c90f680bf0224098804f08f611fc29c8085001a003c04f85630aca3ec420183ff240e04ec39780b5164a04342af805e813f04c4006804d08fe4824071833d07820d8c04580991a0e106c3a18faf014e084c0524099801a0cf423d847f0a7204044c480a281130034026800f08fa02240a081451f5a0aac04c828e81130214027800d08fe002c23d80890826162420a8537067208a409d809f01ba095409c8107080e100481e810d05b64dfc03680d2821b08a40d281f90329041e042847b08fe013c04484130a6e08a40058415013e0034007824f240607bc36d81a1016e031403440dd801a0ce42bd409f8112104c027808508f611fc29b82290276003420a83390af6013c04280890826105404f810708f611fc29b800b0b1208a409d800d009a003c23e82550272046406e83ff087e14d41b38195207a07e427284db0715) (ReplayFast.packedGroup 6 0x10f41c68125029a02d490c81b700ea1a849dd414d86da28e40a79219029904d603c8134829b00a40db8075026a2ffc1e482131fdd04d601d81d10a65049605092a106da049490c8029187e2eb403980891d1d049618580b5024a2fec7ff818f1889049601483af007601cc88682330ca20f242cd813481430084092814d24760e3490c8bbd189e00d40c680bb03a2476430880a0829b4864737412581060c2c05a812524323ada092c14d243204920a6c4b9029a4cc41e4815126ea485a0a8d219189d0536950836d075e166c61e905b2229052e185921906de376a0a4c01716f9051690c8da082830f0c02b80f0827b007c64a413ba432307209cc4911d7504de24888091da504d66618cc5031e1c5a099cc430b221a845a241319e8a08343bf412f83721a82096c4951e6d04ae10a8100825348b40b94127892a4eb2092cec51cde06e47379061189d048e10a83c724c9048601092a2823b0fa402b4119852a0a2208bc3e100ad04560168012822306dc1d040b7861202da086c42f1efd042e35784a0821309fc4924107806201ec7f14105847e00e482b4103860e12240624101806a1dea07dc1b70d4103de7b4909481eb084c10340efa4b20372075c0cd00e242e2074c40f23e210848b140e7878e12ec2be853f007e4bcc09785ed06e610b435e826081cb0f1c19a400b801607ca071c00b0519037600587ee81b7002c46e40d5801628d2069c00b11a103460058fde819f002c21540cd80164e82063c00b201d0316005901e8187002c7d240bf801647aa05bc00b221102d600590068167002c87d40af80163f6a056c00b0c91004e00580128157002c24140a982fa060c92340a780523d240bd9056813f06e404f405f80c2017a052c00b060e121c88440a38016423a04fc07d0d4102661fe909e8117002c469404f8816013a044c34b006a425a043c00b0b25021601d938480df0ddc8f7406d80fa19ea035c00b060e47aa034c3c70052085493789cc80cf00b41a8934880cb085400740618bfa41d40fe837c80bf046c8744053a0d24812027c50b24ad01362059256801f006c0c6823b248d00367cf800b80a60184090800d00ca017c029804d08fe003c03384250aca002c90385db05f20b6488c400b80d6019423f800d00a6019c212856500be013c026800b08f61d9420f82ed0a72108c09d84cd02923ef41b1845902a6028c10c8edc80cf01840938052801b017c006847d0eb6014c136806105be0484125406180ca014c23f806100ce10942b0856505be45ea033c06508fe01a41de800d067a014c027847b084a108c0334069883e014a030c053083e0034032833d00be014c027804d08fe002c23d83bd00d2093c212853700c2108c2b681a11f7a0d8c06a9209099a0be417e8227018e070409d896908a204942b88c2280c311ec23f804f00a601a42128537049e019417d87a504e609dc030813b06c62fd46fe80af12ea39a2034c0530846019423f83bd001a0cf4029804f08f61094033c799023a068429b806680cb1064029405f80a61064029842300a61094029800d08fe017c2b2856104da0b7c125815b20920484056405f801a003c032805f02be02da02fc06505b60b8c02f406580a6018402f826d09361e4a02fc36300bd018602685da80bf013c7cd806100be014c23f847b00ca21cc45c841f0a6e22a428b80ae80cb3e6c365805280c3003419e88a51176223443488c90656151c077405f80be014c006804d08fe002c007847d00ca065c2b2806909ea0b5414782ab0552018409e80a906d60c842604061801a11fc02f8065032e159403487a500a6003c0598061029101a6006804d241246247d6866c80cb017c03287a5001a0cf4029804f08fe11ec7cd90490c56018429c82ed083e0474090806789fe03aa02fc42500a7014c2bb806700be067c032c04d00dd017e033805f00a615dc027800d001611ec0078069067201b420b841d01123ef40428087021202dc0cb80650aea498c4c28780810f0214005806d009a0b547d681e10272022a042c00b00da0134098813d1386022a032c053082e019c2bb82230216002c034806d05ae1dcc055806480d31084029406780a6019c2bb842108bd019e029857700ce1c840ce81f1001a25ea033c00f00d205140a1847d001a0dac02f80530aee013c026847f001611ec2108417083a0f047de808500ce26140a58575070a48244bc84df0aa5019e2bb91350016108423d841d1f7a003419c8417009a11fc29e80eb00ce48241278551010e05dc494874901d20d140f48ebc810f093c005847b1f7a003419c88470eea25a49e387230e15019e00684210672107420b8087017e0f443ba883b109603d40334085882e0034026847d208a042c467875a80d3017c0298577009e00340058417010a04cc210841d011203940348129093615d4114845f0342022a034c0850266014c20b805f009e01a2045c00b01ca11fc23d853d04aa022c47d80ea80d3002c20e80e5084211ec7de800d067a013423e806909ea13cc90487210aea01b411480eb019a1d9a034c00b083a0394210847b1f7a15dc00682e1249a02a412581d700d206742b5808b045215d428d87570eee217c067879c8117002c072847f08f614f412a8b60810b014c20b81090aee0214125877300be0034026847d0842107404480870bb6)))) (q (q (q (ReplayFast.packedGroup 6 0x16645d241a7891a036a0cac0db1086036c1848187032a069c28580d2834f12346cc8e69187232d403d8fd6832b065406d8477091a30e403d8039031d065625780db016e142c990848d1b3239a461c821500f600e49c385b91e8a3d243808ba50366128c07593670a41061e2468e64826b008c09a4089803a02220bac0230da505ae10d924282bb008c293415780424aea093c497024d054e011869e81ff008c3bf40df86ee0fba06dce0d01b6102c70f807d1b26398414280e71c5e427c06f8e5c81cf49b40de8fdc81b7387c06d807d0652306c6cd8d1515e22bbc1428039220a3ddc85b81d3039a199c3398231047e06bc104829b09321a1a06fc1b7042a473a06dce1f00fa0c3469a8c331cc200e49c28285216e199c339823f035e3d7c72f81b91cba02fc72d40d1805602ba032c0210922055c0508e9b02ae124406f8065008600fc7518e8f21ba351a032c49702ae12440a980e701fe0574186843b1f721afc06d80d11a8e3ab40328bb281ff055c248815301ce0574288807f08763a3c661912b00ee03fa0aec1570922037c7514157892e055c24880a11e02037c78d8511204a052a0abc49702ae039c03f849101be05ac0d4818682af12440a980df01ce055c0ae814f861a053a0aec19519f5055e03e816b02ad03fe2f68625000e186c7dc83c321b60fb4109846d01b203fc0ae416b9ee2436a0aecd67120a35f20abc49102a6037c6b9815d19f5054e24b849101be3b3476182e702a5053e21d8fb901ab034406a40df892e124401080df029e039c050815702d6067c5d980770256028c756416b81ce072c06f41579d36055c78040df8042037a0b1c2130792499206fc14f02c6037c0d3803f00ee124499b8215042615f47418ead06ee4bcc0ba816a81bf125c0b18491033e037a0b5c3c300ae3aaa06fc0e71a8e3a3c99e80de82c712440508e9b02c6069c6b84163814205ac073830900173f241cc800a829f008497e8491029e028407381d7075e058c01f807d1efa3dd47bb866701da06dc14c81af039209fc823839902ce230a0ebcecb00ea06dc858414f892e0084073814f25f64cf40e7c4911aa5072e03f811482b312440ac41578352175c5f0414f82ae067c0a741c3892a3bea0e0d1f122a206f619f838d0995037e24a8eae81a302bc06f80d081ff051c11d80ff228506d60db83771fdd06ae03f80e2835301d407d400b82b6002a0d3c03f033701d40cd4133842602a409941a5833a04ca0cac1970c7104c603b83770261063e2f986af06ee0d242504189842a02a2094c215025105de0df837f0261051624b92f6823335740ae8ce081cf00840a2811902ee039c90a818900fa065c7bb8673092248d425a810301d231bc8968c148313028408c8c66828b4e9c08cd2a3028a05dc073807b010a19cc01d857d160e028c9d2821520d63d147a4822f0312063c58f8118828b05dc050807300763ddc32884951e42022c0a24177832a02840bb8c67033f065c03e819b9eee19440cd419d830605f43ca419b853205e48ec4197830205f432a8444832b05dc9d341338792084c09992290ca219cc9134191892e3a2a08cc207041208dc08c4177a546039c01d8177032201ec2e680850ca2084c74180cb06ee198c11981bf07860f247dc859b1d490646073817701424a8c109910d0ca204ec3688e9a82ef4a8c0bb418797d20334783417780e600ec07380a10afa4d3c0ba80a1269e1674039803b06ee08cc1e18fb9092e4ccc039803b06ee08cc1e183c726de3a4c02b8e9082eb001c30385f30dda0dec0df84c91e8a024410a82a482d7125c78040e78042039c9124167896a174c307892481cf1244073413787863b4c0e8813702c21a6c56e8ebb07ba0f7c4e740e781ce02847658e75010a04da073d22501ce12440b34169a3922c4447441679d9a054c4828163892e3b0a073c49102aa058c73a8b210a1a01ec0e885d3014a3aec0b38ed5092e3b0c07480e71aa5059e25885950b6a45ac761859f08520e3c889416381424be208ac3070229058622381b91ee5057e24387ae82bb084c99b4011819a144492c801082b312546be4157892a4ec20aac49102a7125476b415189222fc20a7c0a102971254790405f805e017c05a413783a2199c09b41458076028c13d81bf0e2e3d140c78f1f042a3b2a096c4910259022e286808a8277124477841358a4e18148bc41318262001a085c5f3021504ce10980a68143125c90c930313160282092c49726110286050843d237e04ec92f843d237e04ec050812518ae04d403a808308a604ca09dc0a1024a048409ac43d254246fc1b680830616310c74083811d4a04d408a8bb0826b06fc484819a824b125c050843d237e4ccc092923b087a0e34041802900f204d2092d21918b9028624b898b028a04949508381014204ec1a793ef219e41845c1813d06aa068c24a852b1bb50496950923b071a020c21e814501420e4c09d8dc3004604949f784950296376c0a6c4d5062d04d60e8803b220a4d1409a4145828a02864c5849701420084950838106da020c185921927de04540a6807525461a845a1414d987e2b7c5d6412580ea44340e881350cce053c7fa81aa81430284950843d24760e340928083061600840db921906da315409a8adf029e2f2405a8a38824b486473e40a181060284185923b2542) (ReplayFast.packedGroup 6 0x3e1432886670cc611140d7825d039a074c14982390d0e1a04143842f094a06520abc1191c0504ee08c80111c39046602c8119266a046409d802d00b2055c184801300fe05e60908c6682df00840cd413b80b2046499a80590232055c09d816f092200a467a8213015218e20b7c121061200ac0578c6682af01649a781188277016409d811980b2046492d8e4e823301649b94095879249ba02cc05906a23f2404a805881d71f446fd4095805a0d440fa825080b3055c0758119012a05bc0118377033e12440bc807d061237dc61082851232477c1f68d21267a01620bccf791bed05be04a811901d6055c248816f00ca01f4610807f03ed05be1bb802300ca01f483081bb1be216540fe415781d6004408c8095004612446f5813386ee01f4855844502f207ea085c023021503ae0c3811902de02540ab80eb019a07fc099820081d71244038807f01d6070462540eb82ae00ec6d38f7d02663dd4101837701d5080e665842f0941070e011936e830f061c0088ea282df02540c380651b4d046604a816f04061244102811903850816184802b015e37240908c588407061c7414119a57a080c6e480771dfa04642179151267a0e3462c803b1efd080e0088ef2830f124404a416f812a12440328dc8812b080c0b7925b040a02540c3807d038239820c3c07d0382243204ac09506ee01f41848313078e397c0b681871cb9025604a837700fa0c4c1e49326812b0c2401580af06ee008c03e90b903be025491a420580223944008938282df080c0b793b9040a01dc184836f03823852102c0111c15080e92d90a284030ddc03b81c106260f2465141ff80ee070466541fda13237ca0fbc377019a4cfc64d41eb80ee07062178377032a430448c4199836e06ba0b7d25b02dd001e01c92e5270e001c35786670c0e04120b7c1c102de0a7c851807703320dec18983c926ad06661bb8313078e0f24958416f838207dc38281fd06f600a40228077261a0c4c85586510dd60f1c1e281bf0e2e198c0b784c70422083c0f5849f1c1a06640d78659050a40ba0fece351c0a05b40478e3683ef01dc851802306ee42e418983c7262200149d5809580ee0ddc01190ab277207ec0db8445094a025484241c180220c240fb81c100fe0a7c00980151c5a32b46c8837700ee084c7c2865102e606dc70541c18022364400880771c5a30c40148377217200e40e08d3283f3004482488c3067907de00886ce83eb106415041f3830606047ce41f1892201946f541ef804645f20f4ce23017e38820f0c4951c01077e0968704830f142406981871cb5047e011881280b3056c03f80af12623e6c08f8059049a0b6c05841dd80ea38220ebd2191cfd065601181d682d705ac1098194831f008c0c740118022076e82384151f910766011839083af0ddc7a884a08023486400841cf890a02aa008c011039e0b9c9db41cf8022123424a8e48837b143c05541a780361b8a0cac2171b2d05ae6468215196505660108d8a826f1b245d2401185ce0042077cbab0036367a04cd06d0131036e24a93ae814f4f847324099a17e362a027c01717210046310804f002202640108dce81330044010848d1b91013e0118010809b0e3419f8f4a802301340088065120a04b2026c011009a142c04c8409009e0bcc84f80a701b6303c6268c5117fa10241de925b078645c45a040db80f600ec204909f0a160c2406984911d7619ec76940a7814e48ac053804d0132004420482f3009e124460a8c0304761e5492d9268814f02640268409213e0bcc027850b00220c24069807b0076029c2488dc90cf637c2053c49100f600ec08c867b014e084c6824099813248cc008409980221244184804d0a16034c008809900f600ec24a8f330cf63bea026c0db01de013206dc0db02aa004206dc0110c4248d406d812d892a4df206dc12d042a01ec01d84950922029c77d404d826e004406d850f009a073c2488d7f1af235ec69082eb1a8d036e91a8137002205649368fdd067e0e34310849509223ccc77d837501b504de0b5850f08120c2492c80ab026e08b49ac413782d6143c2048011032a48942488e751b7204dc1de419582d600440ca803f0922311485b8c72832b01ec287803f20ae12440ca92590f5e273c6d390b71bed065603d850f007e065433d8eab162637c20cacef71b923be477e82eb1d0505ae008816b246a40849c384910ce637d48968f3682d7125400841058fa20dec8a6809b2189039e1c693e081b745b418a401181b6241491a80db0022039c24686211c69039e6c98e1f1cbe38bc07380991cb9039e03d80e6802348d40828011091a3662008c011020a036c0d3840b02d606520d3c51124ad065603d8511061219ec0c3c48d010e3992008c0111c4a12340824011820a036c86d840b002205ae01c8842802301ec9c280070ca21234734816b0b3232d40088ba4820b01ec06d85111b26387c72f810521ba34d401c867b0b2a396a082c07b1cba039e10a810521ba34d206dc2e701b6061c0d38d991872389403d804f1cd2039c10a8e350b72242c5d240e781ce36620c3c0db1086061c06d8195091a39b46cc8e351872389403d8039270e1c0404c8e690b4e085429084a31e9106560c380db06ea123486f8c38830f036c421819501b6061c0d38d991c6a30e47128487270e194404c80671cd2)) (q (ReplayFast.packedGroup 6 0x16546ca8ff71b2504be1848489023a0dbc12d4007809e49f46c680f1009e49f46c68d871b2e01e40038d8b078e03a69b68d8a800f013c1ac927d1b1a04ec5bd8017009e49f46c68d87010a01e40ef808b01d236540038d148233022c0ef4085809e49f46c6808501e2366c6c3807915de0d6421781191b1204ec142809916f600c409785ed21c644142f990b70ce61c747b486af0412162c7ec868906c1046621785151b0e122437783e91b120db4142836112321aac7ae871b268e3ecc2c6854d26a50216027927d1b1a0214078d2191b1d02160278d9b085e0d646cb8d8700f249f46c68d8902760a145bd93eb0062005c2f6404fa4fa4c0c90c93352432055c078804f0b2a028c04280a302a5021690c815704be00ec2f9869d010a367c6d48da71fee2df2042c03b03a20214214910504fe24940964085807602142f98f7d0cce1abc304823106c1013e02792192669013e027921904be055c36a803b20161802075c48900cd013e07880eb2432055c124814902a6013c14284950cd212241f4842f02a24e4433240eba432097c078803b023203ac7f1842f03c103ae90c815704be0c2401d80bf010a17cc7be80eb0cce1abc304838d04ca45441298361085e36bc6fd82391a4d094e11883771b3d046690c80f104be00ec377836d0be61abc1b0849104a503c693e9303023209a408c80a102ae01ec133803b02a603c42d78255092a37f2078c1190142055c133815300f600ec05380850922199c131827f0cd2367c07888ea84c72494214826284d3028499a4267823202840ab8491025a2e246d3808b219e06ec6f84119a4fa124408c8dd484c7372408f8df284ab0ddc947411984c60d64248932b1bee369c08c82551ef108c61bb823084cb2df40828b8a84c712446f0921904c31244237425f80f201ec6d1425b9b0e09666cc816d1b29029e00880a684af347c0088d1a84ab005c5c442539bee10bc6f040ef805203ba128c1b9239d093e2e9863c81d73df47ba8359021a03aa126cea1017e3a7a125c63f061602ae25b80aa8493005c5bf424796fa00746cf42258eaa0dec2d3860b0dd6089211ec23d1791090e142813284830a140dc90e2847b2f545ed811516b50576039802102b9033604180cc80ab00c40398054847301e400b800680a7008c0188052846f08547a2423587024a82119c215258508c60828dca81770e2c9504055817601520b9c37502e508be90c815682bb00c4301815c82ef00840bb422786ee03fa09fc15b027d073e186850b039d08960dc84c8844705b46ed422189263aca10fc285041d087673980471d310866142819883fb07f46db421186fe01d484b420f842604ce03a8132841701d40db88de840b19448ec4013802a004c183906e834f0c2c0d3419980ea0662101c035007e2d92100c3cb250507fe01687e483fb011c6ef41fb991a0f246c541f9806a00cc68a405980b23d5a0fbc6191919074e21c872c81d703ac6f441cd839a074a0fac3d9246107a618680d5077d074e040843902b628e20e6c439077507060139238834f12cc059419b881a21220a8c017171d03de07b9194826b01d496341158912142c3d741078106045206dc43922b9029e93e92e680b343b4824400b814e002c023805900fa4ec202cc06500b2006c01a849120163ce202cc05902a1029e24a800b8336002c72f80db008e029c0838c38814f066c00580db008e0e648238e1307da01f409a8e69014639b4217828521fa246435d91331e821c640534135a08e0fb472f8193061217bc09a9356820f006c03d81070b7210bc10a8e6d014639a20cdc00b00b22e92005c00b008e1234730808f277104ce0db86708017069c109848d0266006c06d8047061212d40cd83cb2012067c1f8800b2469069e246813301b60c2465784b5005e066c9dc81a7015e48d20d3c21500624b0a0cfc07b006204bc82b90870e023f4a0cdc0ad1cb904d601780ae81b704d4023819b03d6019406d419b826a1254032804700b2069c5e88eff006a10bc7f1807d1d0d061e03b81c1177105ce014807b21a904de21780311fc504d6008813321464ee40db83770a962b7c0e492350732411c7ab88c28267016409b412f80624e12026c3770269012e02691f0808f0044023932900223644023c0470336016402581a9030d012e008804b036e01645ce801b00fa04bc0188033186234cc03f815b01c632b410981730c9a3d0422281af039209fc058c0b127ea071a097c1b71efa3d1431c8f41042a32b40d78e55050a047472c404b836e004402c8b9d003601f4729837b25c230c403f804b006634cc071815b025e084c83192210ca209fc30590c7027d012e0088e5300b22e742a78e50808f066c09981a9003601f40088e2d06ee06dc0fd90b90096011c842412f995a04bc67e413380b200445ce8bcd0d2604ca0cdc01126e1061e008868b1739055e0ab811902764be20abc1191c3604ee08c805d25fa12446dc805f8042067a026c04d22a1017602e802d06a204640088309002601fc70e8d891c0630a4010806706721224243838d1c4638842f887d1194e1abc02f92e51a55017609d81190612055c03e818700fe03340098fc90732385c5868b0b1b12329c02e81b706ee0f2435881c103f209e40f4418782ae01f409d8119008a385c5868b0b185236240db81fb06ee) (ReplayFast.packedGroup 6 0x30c41e58249185e0ae463440ed98d230a461980ed1816038c038923523e245441a8838d167a0924617825505621bbc1b6800706be064c3538b1b184d03b661480ed04aa0472076cc330562001c076811d849230ba076c68f167a006c0768c2726aa49e415d8c35023a30ea15dc24f1862175480542558a2a0adc61580f1167a093c6188c3305720f2c91a8bf9000e006c10a85990326491c328822d04aa302c03b907a84ab00bc2f18254857303c46148b3d1866093c6189235000e08542cc86510c9e3dac35e8fd90a4a1a4461d42b78562093c1348c30856b093c618842f04f607ac61642b3a41a486461642b198de124461b410b80ee042a0e1c1c302f902ae18680aa849f004490841bd896a093c0de42af80ca001a156c01908f10aae1e1805716110aa671d918d1c810a9e03c93551c1103260649052854b01cc6244113804a044a118c0231c6d089603280a11b46125c056414180ca0982056c065000e15f41ac829d0022055c5be8035028212d4112804f015a08c464742259b520d640ab8d9f048e0dd403b90b8828301941ac815716fa00d40a88007002216547e49047044a36ac19f83ed1b3e050412390c307661bfc1ae85f2844b01942ca8dab009e022c6478dad089e369a0eed219006a07740ab8b9083bb089490c815703b9089601a921902ae2f9c1128bc7267a002a151cbd3009e2d8a150cdc300ca3bb214fcdd500ca3c4214ecda100ca3a5a063ccaf1c9230cc0638b9e852300f48b3428f9a5e0a3c697811f1a2a17a4005411f9a5a34bc68a822f16ce047c69e82911a6e486469883751a5206e431b8d34823f34b469780111a6620fc90c8d31023e002c69c80bf1a6e34a414dc28522410a4611780111a662d9c2ca8d39078e08549328d34823f34bc2178291023e34b2148cd35091a17a469d428fa43234c2146ce3b0513123c7284039807a00e469742878022011c723428387860f1c13c42818a1e0efa13dc077032a0cc408542799c82015c722427780e61f5a0c0c37f236905f6995807502f9031e01580c682fb05bc0be818104eb06dc79f4273896e1bda113c07d036e0664113866083eb142c0fa4271861a12d41b78103090e10ec127426f88520c72136c491092e359a135c07d213509a61e3807726d9099e10b83cf0632463434e84290c464f6a118c491208e08c47518ead07da3e846a34263a166098c5e54265808600ec6304263a166006466e425f808600fc6b6425b808643aa112c035007e2de206ecf3501ba3ce2073c07501cd01661cb805881cf01dc73f40b99eee199c2f9871f050a10bc073810c801300248a6837b0fa2072405c90c4842308ec82e40ff826a01d40dd837f01fd07de25b81bd861a06f20f9c01101ba3c620f0c0111ad603746b441dd807600d45a741d983ba39ba0e1c07d050a07cc142807d216e05fc882417980ee070a0afc37700ee10bc0118f5a82ab008c10840ff81fe198209ec077031d048601183771002238a066c0cd02ad03ee90c8eee81130ddc03b808880df0f1c037400d80fe0032074c5d3073613d205bc07504b5013e0278065060e001c130812d011617241b7404f816e013c0af850f0022049a062c043007e4e7a030c0e900c243a205bc04f005e235405b821d009e0314257810302aa145409e83070016125412640c5818a02dc0fe40c5816e08740ab91370922089205bc04f005e235410e804f090e0c1c25780b7018a052c093800b02a902de02780fb043a121c05b805f028903ee10e804f0242121c18384af018a03ea090c21d009e01d40bc8497024207642488f0d013e3b0a0ecc487005e0952090d393024203c42488ed902562fca090c12118ed03ee0909234809f013c07d81fc809f03ec24884971e16125c248804f01f6087409381f71d8612dc17581031e19027e10a8242809f03ec0fe80fb013e124424b81cb009e317a04fc0fb043a124424b8f011e16027c5eb40fba432055c07d8151092207847558eb103b22eca112ce751d5a097c09540fb84be055c10e8491044a03ec5f642258922097c11283870ddd097e03880e2844b055c0178307015e06e412f8263044a3b2a131c1b905d61a845f742259daa2efc1128c5084bf2fcc8678c72816f411c05b84030a25096e03b8073188109568cd91c084a7125c6eb4249a43231a211cc2850269076601a81d884631254248933d1d5d08760d5800683fb125c98c41f7892e4e4a0f0c49124323a6a0eed2191ce1076600b80e08297052c90c8126833f486478d415980361cda0a8c0110439052603b81d8827b4e7497f4055802e015209dc01103f904de03b81dc8263008c0ac411b804204f202ec35900b903c61ac813a81d3002408d4085804604c2027c121000f48ac05385bf24fa013c00380f1010a363490c8d8f03f601ec0744085991a007c6c692191b1e361c64684b5015a365c1e5807b1b12055c10b8b7b010a00c43609057076a08b41f6819f1f223662078c04f24fa363400380f11b0d04be0ab8b7a81e348646c78d9b085e3234078812f1b1646ec3608157010904be6cd92191b1e01ec0758b7b03ee04da078d2191b1e366c217807b191a365c1e592df0b6e1ae4360838d0d2a021427483391b162034892408596f607dc9ad4007810a49f40278d8d000e03c46c38d8d06b204bc6c5813b01322dec01891670d3a))) (q (q (ReplayFast.packedGroup 6 0x2e24056801d006a01f40438f8f1be5035e248806e8113015c037806500a60e540ab81191b6236e46da808916fd01be02b8053065201bc70f848d1c4a100c823405380ae0044184832902320abc037806b1c3a385c70f8087045e486402e8b95002e0f1c03d805280af015c0a080c381ae386202bc1412522050402b92a1087a06f40a680c280af005c03b8119026201bc0b8818f00ae01740c280e5091e1cac72841859c0a085403b81ad02661944326827f1e9a3d040c2819080af01bc08c929500ae0f0c2da806f06ee44540a4869708523d0424991c904fe066418b8e12831f49ec0374171823204c4037848500ba11dc03b929501ca123c0de827b1ca210a40cd818f008234d2037c1190962035c18481b5016604c402e81ff019a079400b828700ee06c41348d8b042a01dc037806b267a0a3c01981711f1e38ba0d8cb97078e06c2037c0770b7200c40378e2e83ff035c18481b509620044059811905560fac114816b2432005c0ab828700ee06849b684d113ed079690c80d6836b035c90c80d702320c24043801700ba428c00882690d9d06c69b68b96822f002c0ef40d79b1a046471480d71c7610dc7dc80170786381c0da82150412045c02e40d7823238a42be80d7002e4a84703836d036e0a0c1858fef042a021c02e40d79c0e046471484b10afa06c402e827901ae121428483c3195605240da8429041a472413f8745044d06c608c8e29042a0f1c0da411983ca022c991811903ca08d400b81b10116002c9d941e58116019409641b1892e022c0de40af860e072c057802f16a9064624981671c6902761e48027075e079402e82a9085210bc18c8e450d2e3d047ba809d00d601fc0c88e18813b01ec7f492dd013a381c0d8827f124a4eca0f2ce190a2a009c6c688ef1c8a381c06b81608323009c1334115861e203408a8c7b06ea0d6403b8caf263e055c5aa4115991a0dd4653800b0096329206dc3751f2a430488540138322036c00992f91c35004e0c8831f06da036c84f87e9022a00440ff915d002609d421483611eea100412a8f7c832307fc18f836d01b6427c1f6850b07ba045400886d503ca0814105813700ee0642105c011041e41c47ad820a841f096c1078e068417005c6a18cbf04222eba102c401213d079684f840100220c3c28a8115040a0a14105820f03160792107c25b049d07961028285022a1b5418f850b09120f7403a86310fca09bc0f2420b8daa004403a820b1b1a477c68d420b80220ebc105820f0479082e107820b190509de6c9848f1b1909d609b807725f1095612d92851c31093e020907c840b08140518245802208b69ca8e44841332ac1098e18840f009400d8b54840b004424b8491053d06f624784931cbd06ce0be8e1882ef01d413a4169a52a38a20add2971c7d02c69dc801706ee056c184850701a6361c7068377016218dc1178b9282b701741e393b92432005c48f842f08523854492831704fe169470188d91b0d043e1048245040d03ce03c80291eee19447be8f41035a0864039815a81af084c099807d01e634bc109802500ba09fc1428e4504f247241e18429241e0edc35d86b90d823d047ba861b0cea05a49b280d701ea06cc087822d06364f9404e806a81e7084c012805d041e09fc1428e4504f247241e18429241e0edc35c86c10c3619d407940038426032c71f800320c639143278f5d02ee005c1048213004a09fc70382851c8a142425c843d254247242d0836d1c7e16940dc921282ef32ac0b0c07d1c7e36340b680250426418c721825102c2194413f81c91e9a059a0adc2791c7d047e03f8b67107e02d463d40eda67a0a3a026ce5b00ee38841bc848f1c7e03c45d08193009a03b403585b900aa0854109833f00ba068c65840eda67a34dc70780eba0f60812026ce3f1c6201342ae806b267a047a02ecd97264a03ac719805d1746006c0768017254e3904708807d1cba0d2c0ad8377212d056e018803300d64cf469c40eb82ee056c052805d1746006c708807d254e39040088e5501d639ac8058031006601ac69c933d264903ae28680ea80bb01740bbc0ed002d056e9538e4102b608bc5d1415ba54e39047089219002e01f473181b91cba49e40ac8d3900d6123499e8e68824710ec0de40eb8016388a02ec05d01d5047619885f280e701cc0bb40eda43203ae9538e40816306dc9564017823a363c724848f1c72055c5cd848d1c9e386c00b8e4d0b320854328827700d64cf4698813702e1005e05880171c5502c66c78e491c3603b45cd81231c9a123c2468e391c9e0c240588d31017e392c704807524f102c605883c71c9a39240768b9b03260c242468e4f017e4cf4725865f00d502c672480ed17360d2c8cc83ed208e01ac1538052802f38240db813701d62e6c00b8193203609d42f58651039209fc83d8d31049e01ac0ad807f01c602c2127c0eb04ee2e6a075d2cd01d638e20d6c215022103b60ab80ec823b047472340bd8376007497883190d2e18247a090c5205206b409a80bd234a0b04820411d9c9200442478e3881db4b3471c406b985203b40358c2b049230bc6348309056e001c05f800a81db30d40358c2b049230bc1ba8c33000e123c0df8c2d0c6e055c59e406b800e01ac61a824f187603b45fc8c292526309a035c11d00d648d2127c0a3023b03b41588bf9049e) (ReplayFast.packedGroup 6 0x1d48a683831eee1bac8d284c6812f06ec03a837f0046034c862809702ea131c08e86ec81a701d41bf8023013718240c4409780ea0dfc01180d3062a025c04d8134812f008c1bf80d3062a01d404b809ba492199a04bc5810b06008c1bf80d3062a463c8a680f9075a177c22681650136025c8d286f90dbe0a44197846681a707b401186970d3a3d048a6813504720b040be848f234a1bc4335829103a903060dd807506fe008c18c92f10d2e1a743048f410d5a43140488a3b03da0eb4060823902fa123c05e80c5852210ca060d1a90e5217ec1488481018102ae00e8d3e80f702ac00880c5015601ec00880d30b8a3b9a069c011007e0044055802325ce02ac0d8801d22be0f0c0cd842900a600440a480d301ba074c78240dd850a1ecc0bd88e481a706dc0d880111c8a0a14121812904120f8402e40c99732070c5ef40aba4fa125c0298057106a123c70f84af039e027c02e40a5802201d49cc407b80220294287803e80df007470f801d091e06c2036c011007f049c03d4025829e015a00ec06d00de02ac012801d00da032401f816e8193434c003406f892e01b600e802500de20d493d806d00820a140c540c3a5262e82037c011003a01bc6c680111c0e062c14284371c8901be0088e07003a0d64012830d075e00e4019808101862e6405a828500de010e1048132803b0044021801d1b1a00840648011008600740db8017004a000c02e8215145604a4135823f04fe3914721843b12490076012803f04760324021801100ea03442f98f770d5e1a743398fb301a6413c8968c951ba2377400e85110241034e00880d300ca000c6ec40d38022000c78b40d18022008c08d8021003903260218011018b381c055c0112631010e0628497004a0104001805d091e08cc6c94025804a4b6c24b8025828200940088b6f1a820ebc0d48256804b0094008812f1ac6041c0088025025e358c021850b0c7e0044012812f0156358a021c025025e00446b18d67019218fc25d804281930044012812f1ace358c24581f72685030e00b806d886e015a012c02525b6125c012c011075e3504147825700ca35b40368025038501b601181c2804b00940c74043891e12340f0401d80220ebc037804f1b8500160089314800705140618005000600441d7930300dd000e0028011003a019402986bf1c32000c655401d8192004c00280430a16004400e81c304be01b424884951e264b040f9401d80fa142c008830d02823864722801d1732034465580d300050346008830d07c2034415a802b007203ca064c0050022004c75b81b70192336c109826b054238a2064c50b002600441f086a50d7e10a47768ce704323d3c3328ee9090a4d1a021c011004600846e140058026004493e804301920012021c041006e010c01c8d2b023e34b4109807f0ca20442002d27d0a16004c186800501ba034c03e8f770ca2004c09e80650d7e38c48318ca8827b01f424b8057048238c206ec17d1c2d001603e85ed1eba142c28a806d091e00140d08ed31af2396c24a823b00ca3ecc06e40c3828a142c009819d018600447038d41007e04f2061c497018634a20a2c011028a005a0d0c50b061a034a00ec013002238a4285830d003a00cc33d81a0818b125c41a40398072031403541b1802206be0d98e6e8343034c71f419d80220a2c7024191836e06fc74e418f9906013c6ac41898d2e0c540bbc3311ef905ce8058056822b0454658409d86ea0272064c0232529030e020813c815b0dfc71f407ba14e1f0202bc245005f366c1168173005e01ac70a807b015900be0b98057005e385202bce371cb205cc00b807700ae01749ca81731c8a055c0618ba680ff0ddc03b80230d363d347bb81ef065a0d7a017c00d002e01f4017802d1cc22e9c0db80210326406c2f581770ca209fc0e4907b1a7a071c180807e80af0ebc187823101ca015a03fc07f019103be0778246830b008c11540fb802203ea0acc249245d000600081888077125c0de4039807600e209fc07f027d02a600080a880af391402b8e5880f705cc00b807b036e05647304173a43208b20aec60d06c1030e6cd830f002239641848e6102ba01ac2468e6d24324cf405f80171c2a34f40618e6682e30f2c2bc416d892e0a220a6c025033a402a0a0c28f1a5504be24b92da823300cc156410da432005a082c01102d103b61ac812e81b712ec1ac8157001641b4082807d06f606e40e283890342279c268829b2156036c0768ba70b4606ba082c35902ae41b40828e0506ea01dc076c00b065205cc85c806b006603b2082c35902ae2e4a075c011008e387206bc0d7003601f408280eb1c3d0416008933d22a2388470e806b071a00c408680531c4d03ae695819300fa03aa06bc1b9008a01f470f80d702b24cf403540d79a562e5493c8e1e818701f41ac80c31c5e362c93c8157172d030e03e83750186001c6cd92ed1231030e03e80c3085e036a061c37500fa0d64730931f015b055c5d340899c8a030c722807706ee008c71f808906c210a470381bb015a1bac376860b0bea04140488135185a051c13f90d6815b381c03b837706c210a438685a5062e05b472140898d4e1a540f7864b1c7e38f425287171b1901be6c880111b19015e90c8269002d014e08c805706520c240088053072a055c037806503e2022406b8de11b92)) (q (ReplayFast.packedGroup 6 0xc77380250922125c7618031004a07f4032849700560374782402b804a00a4032849700fa1a84064802b032e0212018c025006200a40fe9061092e0c2c1ac808d007209b40ac80b500b100e6032808101ba3192018c001024a0096008802500064a5400080030262009493e803f262a01d4072805d0062005c03f827b0cce10a42178199021200ba018c48f01960d640d38e5b272e12045cf80c7005600f403940259b1a000470381b3000638a4012801700620a140178053017500c60018e291c0e06cc0128017061606dc01185e70252083402e8031096602cc01f40319c0e06640db80751c7e02b407f8051275100960008e071c760224142892e8007000c0e5800306aa0874012804f000600c470381a300ba010410a92c3007201840714021800206b43278215004206dc1bd82eb24261a440174031845e000a012c025091e0ca40018045009e032c93e93151cb601d4010803102220944328864d1e8245340e480490082000402e927d00420ca498a80750076027c01788d7015e0acc25a80e88093013c0518e1f050a015a018c03b004a013c018805d09121bbc06783868063013c1949315042a0102012c48f009e0c1c012927d007602fc70f821500b90096027848706520c1c93e803b262a0dbc020824300ad000e001821c803b402c009c329006200cc035933d0281000e0278003007e486400b800b2642000c01f804f2432005c0058e1e8007000c02780131c1a4c545c99219032604dc00e8031006601ac99e8d28803b013c90c801700423ddc00e86510e2e0132009c04f0026009490c84b70082040c119805c804b000400980750042013c00b85e90082062c14c85f304fe0a140e486af02ce00ba00ec04f011605ca009c04f035601ac2f4919c800700040278b9d0002013c06580030d9e00446c89219002e011c06b401180020a32002c42f1d61000e0008cc1009e382a000c003092e00040088c69000a00440fe8002800b000c05380050372034483040058002000c15780a700f6004413280051e263a44630817d03a201e414291050226008c677804f1dd1001624b8003814e0084053801100da02f4001801300ba001470381b91c32007439882eb0049001641a80a70006004c02e800100d600f403c80bd03724a4411b80a6800704140018005002200fc0088e0700f638fc0d980a7037200749498fbb004b103490f8056800b000c0088e19003a32ac00283e122be00fa002c0110006386403d8e3f014e381c02e82eb00ae048c01f400380f6000c94b400180220014012891d000a125c03d8011000a4fbc012829d00ca00040e280491cfa004c0278e93197a169c10d8063045228fa024c011004a39bc008802500020dfc00280d1003a434c0528e8b0df609f2012c025000a004402f80490026013c02d817d01524b0a02fc02500020014032817d0022000c06e806f00be3c12037c00502fa073400e4049804a00140be801d002207340b78497032e3b8a012c049000a05f400e8001002201bc03a80251b86008c6ee837f0142374437d809680df00140be82850092000400880750376414424b817f0306370c0119104809300140be80010022004c0278049050a01d40dd805b0ce101260028025002237740508271012d009624b80048003001403d801104a60014008807b1f12001403d817d0092009410a8000809300140be81f5003900960be806501ba3cea000c17d00024b0a002c07b015600140088277004a012402b814f00dd0126009805d00220bac020d2910365009604d8025008204c40498075037604d487186670cc2182c34d86e7002205a40dd837f062a43142638049093a10ca012c041003a0a1401240418022010470340bd80f602ae008815a8137385c00181b0812f01ec0088da11bae088c6e8404180f6383c70280038082000c2478097079a0f3c055914d013604d2055c1bb00ea0dfc01186670cc2182c37390c5012228ec26391a50b5643fa04dc04100ea0dfc011809b0582000c04b83cf079a123c24b8041037601d41bf8023218a02440f18297202e18d431d866b0bf61bd40ea91a51222034c0ba4097891e125c02081bb00ea0dfc011831925e202f434b869d0c1203148624041808210a4247827b01810106020828127390106011837f07860c6434b8f75008223c403b8493012e1bec06f80aa812f0c3473c8c4901aa0072020c02306fe0f0c249830d008203540cd82a5256a3122020c3c3003a02ac04b804125ea30f204bc90f1ce1000e04b800301e63a7c31f849303ee3aca079c09700460dfc07983c306321a5c7ba800301f20c34478923f01aa352406fc04101bd000e011837f01e60f0c18c86971eea041c1ac84a111e210a424b850b00d607a400141078a16025c247824b1d3503ce04b837f004603cc18a86971eea041c44b8429032a123c060410781f20a0411040f9885210e42508e9e81e70d0c04b8ead0686225c21c84930006457c75740c188723a6a04bc37f004601d40dd80970d8602443048176812f030403a837f0046025c51d86eb0d36492418a4097837601d41bf8023012e46a439484810bf603cc18a817502aa1a5c01e860911f24312079d1a90e521bd42fd807506fe12040dd802306820d0c0698185218a182c37591fb098d034e0dd807501a6199c33088d70dce23e426340d38376) (q (ReplayFast.packedGroup 6 0x260068276800b000c00c8001003a362c098801b002e00140298d9b1b2201f464681fb0382424c00940058032007400d80171b1636541ba8131000e0014009800d1f920cfc18a86970c123d047ba8008803b004400cc615001612440078e7480170074005801b002e00640ab932301ae2e5200ec00b1c05006e90c8019800a004e00781ae802305f4007c0050006002c248800f19da002c002800f09220a7c007800b03fa087c002800f2606002a007c00b0922000c00880131936001c001800f01e242cc97780468027002c008800f008e0694005806500061244685800b0022003c00180f12166070c24880031985003e00e80132432055c001830f04c612540078cf917ca084c00c400f801e4864248800323e20cfc67a801d002648640ab8003061e098c10983c9012a3ff4339801a801f007490c81570922007c6b882130922003c5f0401f8922000c67a401d802648640ab849500062e140038c971bce411c99e933907da3474313823b01f9006e0bd80f480331a1404a865080274864000931c8023000400584910022011c0cf401180224864005814b0922000c6f08cf502ae084c5f0818d001e35c48f8933d067e01540ac40118016004403280f10922000c0098bf31a16084c03b81008027002c00880f10922000c0098b5f0036070c661401380ee0534008c4911b4e000c07886d50922070c6e4860100220c241b7812c8023001c24385c90259002e0008003001600440098057003200ac7028ca92432147c142801700fa00c46c5401980220074008810d0026015c00c801100fa4d44075401d8002382c90c80b0803300440018023003204540864019802204340008003195a004c02b8ca500220c24047807d196a4e2c05f805c802700440018013002e007c00c80530229006600c800b0022004c00b8053003a383c06d8d86803b004400f80190026055c0298017003a4bac5d08d9502c6396a00fc0190016004400980171b16036c0298e30803b000400c800b0006004400980170556007471880db1b1500761e481148033004400980eb002d004e90c80118002002c0028003195638ec7038e29004e0f2400880531c7e027400b84b90106485c32990631b19004600280571b1a001470382850006010a005c001003210a40098017000a002c71d801100ba000c65583cb042e381c04191d11c7e05c401792a106da01d400f81bb0ce209fc0a181470122187406c40198002004c00b8005001638ec008805d000632ac1e582171c0e4b7c3798f6d0d721b042d2827f050a1aa433a802f0a46413c25c843d0a8a16842868e428027000400880050016381c001805d1956085c71d83cb217a00bc02981608017004402e8005000605ac90c801702ae0a1c012800b16f6001c64681df267a0f2c1b481408017000c90c801702ae0a1c012801102d6017400582070a7e004c7a28f491eee17b482b90b5052a0f440f387010c3e0afc1e585230402128c2a440138002486400b800b02ae0a1c008805d00262e4c04f8021005e022c02640118002000c0088489000a32ac0338b55195a3294646801b2432028c00b805700fa00740054011800200440028019005200fc18380bf1c7e4a4c6c64019805212241838033017e486403382870032030c5bd4019a432005c0128019003900ce90c8117002d00c62e591b0805312240028e0700ce2e4c00c80a300ae043400080051c0e00940338b931c16402c00993b8804b0d6409b4011814600ba002c49706524c54008848f092e000c01d8caf004a4a541838e1f000a017405180bf00ae396c9498d92800b125c2478005006e00440148003195e387c00c8f770ce617cc381849301ee0f2c10b810e8053125c194807526290046000816c800b125c2478329000638345cf8caf0022009494a81cb092e123c7068003195e01d458c8b1700d6007c46b8005000d009624b81c100e201f403c801704e601aa002c6670ca24764088819911b6097414982c1257d000e01280310006001401c802900ca05f406e81dd02dd00a60ab8495000e04ec014803504064cf45c74029800e3f2419f807500460c247c7817902aa37946f380bf1bc500160129219000600c4012815702a200a41128005030e2eba002c035000a05e46d14005892a0c240c68005006602dc7e48069067e09340c881811d3900ce09586a1049a0642002c035044a1244002810a80530ca40ec8d9d1752019401a815f1cf5000e0008031004a000c70580390161000e012921900060094018803d019a01040358029002e0ddc0228b950016012c019404586ee23b2020c1b700ea00a490c801706ee42ac0cc827f006604fc822814708520572019c001002e03ac194814102f207ac019802f172a014c06d8ba0807b00c40128003026204340008d91061203b413481eb02f20ddc02e802f03f2021c0258258807348640124031800600c470b80030062009490c801701e22e5c0158e0500fa026401c8e3100a6015c04780b9002638d201cc37b03762b7c0ed806a8063000c012803103ae48646e2815703522f2a018c00302720d6400180250056055c01882251d1203bc5d5842f006a0d640738fe2806300941ac81570922000c06581530386372403281a9054500ae0008e2d1d0205f402380fa804b0094130802b004a124424b81b71d1d00ae0128491092e) (ReplayFast.packedGroup 2 0x1e00040be80188003002c00c8011000e002413b80190002001403a802d16f6003402e8003191a364400381df267a411c68a83ed0231003600080051b22001c0ef83070912028c05f80cf1b36365400b800d002a00b45bd80e103f24cf413b400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32769 : (runProg 6 (evenMask 217) (s32769,get4 s32769 0) p32769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h85 h89 h108 h110 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s32769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1247 96),Z5357,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u108 Z2219 108),Z7046,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,(R Z7566 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z233 65),Z4558,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1471,Z5602,Z1471,Z1471⟩,⟨(R u113 Z2520 113),Z7178,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,(R Z7645 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z544,Z4810,Z544,Z544⟩,⟨(R u96 Z1649 96),(R Z6389 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2866,Z7276,Z2866,Z2866⟩,⟨Z3848,(R Z7770 u116 116),Z3848,Z3848⟩⟩,⟨⟨(R u51 Z955 51),Z5070,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1956,(R Z6796 u82 82),Z1956,Z1956⟩,⟨Z3109,Z7395,Z3109,Z3109⟩,Z4086⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4374,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1349,Z5407,Z1349,Z1349⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R Z7089 u82 82) u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3418,(R (R Z7583 u83 83) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z323,Z4626,Z323,Z323⟩,⟨(R u32 Z1533 32),Z5657,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u51 Z2636 51),(R Z7213 u82 82),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3656,(R Z7665 u85 85),Z3656,Z3656⟩⟩,⟨⟨(R u108 Z600 108),Z4923,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1760,(R (R Z6509 u89 89) u116 116),Z1760,Z1760⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7314 u82 82) u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3873,(R Z7806 u116 116),Z3873,Z3873⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5129,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2038 48),(R Z6813 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3156,(R (R Z7503 u82 82) u85 85),Z3156,Z3156⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4434,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,Z5442,Z1380,Z1380⟩,⟨(R u48 Z2349 48),(R Z7110 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R Z7602 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z378,Z4702,Z378,Z378⟩,⟨(R u32 Z1574 32),Z5716,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2750,(R Z7231 u85 85),Z2750,Z2750⟩,⟨Z3706,(R Z7697 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4959,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1819,(R Z6737 u89 89),Z1819,Z1819⟩,⟨Z3005,(R Z7334 u85 85),Z3005,Z3005⟩,Z3978⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5198,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R Z2135 u73 73),(R Z6834 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7521 u82 82) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4218⟩⟩,⟨⟨⟨Z184,Z4490,Z184,Z184⟩,⟨(R u32 Z1426 32),Z5475,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2409 48),Z7140,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3517,(R (R Z7622 u83 83) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z504,Z4768,Z504,Z504⟩,⟨(R u96 Z1606 96),Z6193,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u119 Z2815 119),(R Z7251 u116 116),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3763,(R Z7732 u89 89),Z3763,Z3763⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5006,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6761,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z3046 u115 115),Z7360,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4046⟩,⟨⟨(R u32 Z1206 32),Z5266,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2172,(R Z6857 u116 116),Z2172,Z2172⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7540 u82 82) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4332,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2229,(R Z7054 u82 82),Z2229,Z2229⟩,⟨Z3375,(R (R Z7570 u83 83) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u6 Z263 6),Z4574,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1490 u13 13),Z5616,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u113 Z2556 113),Z7185,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,(R Z7651 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4906,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6403 u83 83) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2924 113),(R Z7281 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3859,Z7780,Z3859,Z3859⟩⟩,⟨⟨Z990,Z5092,Z990,Z990⟩,⟨(R (R Z1975 u70 70) u110 110),(R (R Z6800 u82 82) u116 116),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4390,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5423,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2295,(R (R Z7096 u83 83) u89 89),Z2295,Z2295⟩,⟨Z3432,(R Z7588 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z334,Z4650,Z334,Z334⟩,⟨(R u96 Z1547 96),Z5666,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2646,(R Z7217 u83 83),Z2646,Z2646⟩,⟨Z3665,(R Z7671 u85 85),Z3665,Z3665⟩⟩,⟨⟨(R u108 Z607 108),Z4928,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1765,Z6557,Z1765,Z1765⟩,⟨Z2978,(R (R Z7320 u83 83) u85 85),Z2978,Z2978⟩,⟨Z3877,(R Z7820 u116 116),Z3877,Z3877⟩⟩,⟨⟨Z1050,Z5141,Z1050,Z1050⟩,⟨(R u48 Z2047 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3165,(R (R Z7507 u82 82) u85 85),Z3165,Z3165⟩,Z4178⟩⟩,⟨⟨⟨Z148,Z4444,Z148,Z148⟩,⟨Z1405,Z5449,Z1405,Z1405⟩,⟨(R u48 Z2359 48),(R Z7116 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7606 u83 83) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4722,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u32 Z1578 32),Z5738,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7236 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3718,(R Z7703 u89 89),Z3718,Z3718⟩⟩,⟨⟨(R Z694 u13 13),Z4981,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1831,Z6743,Z1831,Z1831⟩,⟨(R u51 Z3016 51),(R Z7340 u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z3988⟩,⟨⟨Z1148,Z5206,Z1148,Z1148⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,⟨Z3223,(R (R Z7525 u82 82) u116 116),Z3223,Z3223⟩,Z4234⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4506,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1440 96),Z5489,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2456 48),Z7155,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3525,(R Z7630 u83 83),Z3525,Z3525⟩⟩,⟨⟨(R Z509 u73 73),Z4777,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1630 32),Z6225,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u119 Z2827 119),Z7256,(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3813,Z7736,Z3813,Z3813⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1922,(R Z6767 u85 85),Z1922,Z1922⟩,⟨Z3052,Z7365,Z3052,Z3052⟩,Z4056⟩,⟨⟨(R u32 Z1216 32),Z5320,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2182,(R Z6863 u116 116),Z2182,Z2182⟩,⟨Z3321,(R Z7545 u82 82),Z3321,Z3321⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4342,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1312,Z5383,Z1312,Z1312⟩,⟨(R Z2241 u111 111),Z7059,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3388,(R (R Z7575 u83 83) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u6 Z272 6),Z4590,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨Z1519,Z5632,Z1519,Z1519⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7204 u82 82) u89 89),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3619,(R Z7655 u85 85),Z3619,Z3619⟩⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨Z1723,(R Z6413 u83 83),Z1723,Z1723⟩,⟨(R u113 Z2936 113),Z7290,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3863,(R Z7786 u116 116),Z3863,Z3863⟩⟩,⟨⟨Z999,Z5101,Z999,Z999⟩,⟨(R Z2002 u55 55),(R Z6805 u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3134,(R (R Z7494 u82 82) u83 83),Z3134,Z3134⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4406,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1363,Z5434,Z1363,Z1363⟩,⟨Z2316,(R Z7100 u83 83),Z2316,Z2316⟩,⟨Z3437,(R Z7592 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R Z347 u67 67),Z4666,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1557 96),Z5673,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2712 113),(R Z7222 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3683,(R (R Z7677 u85 85) u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u77 Z647 77),Z4938,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u51 Z1775 51),(R Z6629 u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2988,(R Z7324 u83 83),Z2988,Z2988⟩,⟨Z3881,(R Z7834 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5158,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2084,(R Z6822 u85 85),Z2084,Z2084⟩,⟨Z3182,(R (R Z7512 u82 82) u89 89),Z3182,Z3182⟩,Z4194⟩⟩,⟨⟨⟨Z160,Z4458,Z160,Z160⟩,⟨(R (R Z1412 u83 83) u89 89),Z5463,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7122 u89 89) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3495,(R (R Z7612 u83 83) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z473,Z4734,Z473,Z473⟩,⟨(R u32 Z1582 32),Z5768,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2775,(R Z7241 u89 89),Z2775,Z2775⟩,⟨Z3739,(R Z7716 u89 89),Z3739,Z3739⟩⟩,⟨⟨(R Z745 u13 13),Z4990,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1848,Z6748,Z1848,Z1848⟩,⟨Z3026,(R Z7346 u89 89),Z3026,Z3026⟩,Z4002⟩,⟨⟨Z1160,Z5222,Z1160,Z1160⟩,⟨(R Z2158 u44 44),Z6846,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3236 u55 55),(R Z7531 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4248⟩⟩,⟨⟨⟨Z194,Z4526,Z194,Z194⟩,⟨(R u96 Z1450 96),Z5502,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2469 48),(R Z7161 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3559,(R (R Z7635 u85 85) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z519,Z4785,Z519,Z519⟩,⟨(R u32 Z1637 32),(R (R Z6351 u82 82) u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7262,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3826,(R Z7742 u116 116),Z3826,Z3826⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5041,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1927,Z6772,Z1927,Z1927⟩,⟨(R Z3077 u44 44),(R Z7371 u116 116),(R Z3077 u44 44),(R Z3077 u44 44)⟩,Z4066⟩,⟨⟨(R u96 Z1232 96),Z5331,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2203,(R Z6872 u116 116),Z2203,Z2203⟩,⟨Z3326,(R (R Z7552 u82 82) u116 116),Z3326,Z3326⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4358,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1324,Z5397,Z1324,Z1324⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7067,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3399,(R (R Z7579 u83 83) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z309,Z4606,Z309,Z309⟩,⟨(R u32 Z1523 32),Z5646,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R u51 Z2600 51) u55 55),(R Z7208 u82 82),(R (R u51 Z2600 51) u55 55),(R (R u51 Z2600 51) u55 55)⟩,⟨Z3637,(R Z7660 u85 85),Z3637,Z3637⟩⟩,⟨⟨(R Z591 u44 44),Z4917,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6427 u83 83) u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2959,(R (R Z7309 u82 82) u89 89),Z2959,Z2959⟩,⟨Z3869,Z7796,Z3869,Z3869⟩⟩,⟨⟨Z1014,Z5121,Z1014,Z1014⟩,⟨(R u119 Z2022 119),(R Z6809 u83 83),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3141,(R (R Z7499 u82 82) u83 83),Z3141,Z3141⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4422,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1373,Z5438,Z1373,Z1373⟩,⟨(R u77 Z2339 77),(R Z7105 u83 83),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3454,(R Z7597 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z353,Z4682,Z353,Z353⟩,⟨(R u96 Z1561 96),Z5693,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2724 113),(R (R Z7227 u85 85) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3697,(R Z7690 u89 89),Z3697,Z3697⟩⟩,⟨⟨(R u77 Z654 77),Z4951,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6732,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2994,(R Z7329 u83 83),Z2994,Z2994⟩,⟨Z3885,(R Z7842 u116 116),Z3885,Z3885⟩⟩,⟨⟨Z1102,Z5173,Z1102,Z1102⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6828 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3193,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3193,Z3193⟩,Z4206⟩⟩,⟨⟨⟨Z178,Z4474,Z178,Z178⟩,⟨(R u32 Z1419 32),Z5469,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2405 48),(R Z7131 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3509,(R Z7617 u83 83),Z3509,Z3509⟩⟩,⟨⟨(R Z484 u9 9),Z4738,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1602 96),(R Z5973 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2781,(R Z7246 u89 89),Z2781,Z2781⟩,⟨Z3759,(R (R Z7722 u89 89) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z749,Z4996,Z749,Z749⟩,⟨Z1871,Z6754,Z1871,Z1871⟩,⟨Z3035,Z7353,Z3035,Z3035⟩,Z4018⟩,⟨⟨(R u119 Z1194 119),Z5239,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u108 Z2165 108),Z6851,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u119 Z3255 119),(R Z7536 u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4546,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1457 96),Z5591,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2509 113),(R Z7174 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,(R (R Z7641 u85 85) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z531,Z4803,Z531,Z531⟩,⟨(R u96 Z1643 96),(R Z6365 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2861 u55 55),Z7270,(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3831,(R Z7756 u116 116),Z3831,Z3831⟩⟩,⟨⟨(R u51 Z943 51),Z5063,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1932,Z6778,Z1932,Z1932⟩,⟨(R u108 Z3094 108),(R Z7383 u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4078⟩,⟨⟨(R u96 Z1241 96),Z5347,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2212 u44 44),(R Z7040 u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R Z7558 u82 82),Z3333,Z3333⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1250,Z5363,Z1250,Z1250⟩,⟨(R u108 Z2223 108),(R Z7047 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3352,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4562,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1477,Z5607,Z1477,Z1477⟩,⟨(R (R u113 Z2521 113) u115 115),Z7179,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3591,(R (R Z7646 u85 85) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z548,Z4840,Z548,Z548⟩,⟨(R u96 Z1652 96),(R Z6393 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 Z2870 119),Z7277,(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3849,Z7774,Z3849,Z3849⟩⟩,⟨⟨(R u51 Z956 51),Z5072,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6797 u82 82),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3115,Z7396,Z3115,Z3115⟩,Z4090⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1352,Z5411,Z1352,Z1352⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z7092 u82 82),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3420,(R (R Z7585 u83 83) u89 89),Z3420,Z3420⟩⟩,⟨⟨Z326,Z4638,Z326,Z326⟩,⟨(R u32 Z1534 32),Z5658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u51 Z2637 51),(R Z7214 u82 82),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3658,(R (R Z7667 u85 85) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u108 Z601 108),Z4924,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1761,(R Z6525 u89 89),Z1761,Z1761⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7317 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3874,Z7810,Z3874,Z3874⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5131,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2039 48),(R Z6815 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3157,(R (R Z7504 u82 82) u85 85),Z3157,Z3157⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4436,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1383,Z5444,Z1383,Z1383⟩,⟨(R u48 Z2350 48),(R Z7111 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R Z7603 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z4706,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u32 Z1575 32),Z5719,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2754,(R (R Z7232 u85 85) u116 116),Z2754,Z2754⟩,⟨Z3708,(R (R Z7699 u89 89) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4960,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1821,Z6739,Z1821,Z1821⟩,⟨Z3006,(R Z7335 u85 85),Z3006,Z3006⟩,Z3982⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5200,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2136,(R Z6836 u89 89),Z2136,Z2136⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7522 u82 82),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4222⟩⟩,⟨⟨⟨Z185,Z4494,Z185,Z185⟩,⟨(R u32 Z1430 32),Z5476,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2410 48),Z7143,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3521,(R Z7624 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R Z506 u73 73),Z4769,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1607 96),Z6205,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u119 Z2821 119),Z7252,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3764,Z7733,Z3764,Z3764⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5011,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6763,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z3047 u115 115),Z7362,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4050⟩,⟨⟨(R u32 Z1209 32),Z5271,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u108 Z2176 108),Z6860,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7541 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5377,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2230,(R Z7055 u83 83),Z2230,Z2230⟩,⟨Z3378,(R (R Z7571 u83 83) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u6 Z267 6),Z4578,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u77 Z1502 77),Z5618,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R (R Z2574 u82 82) u116 116),Z7186,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3616,(R Z7652 u85 85),Z3616,Z3616⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4907,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6405 u83 83) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2927 113),(R Z7282 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3860,(R Z7782 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z991,Z5093,Z991,Z991⟩,⟨(R (R (R Z1976 u70 70) u104 104) u110 110),(R Z6801 u82 82),(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R (R Z1976 u70 70) u104 104) u110 110)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7491 u82 82) u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4394,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5431,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2300,(R Z7097 u83 83),Z2300,Z2300⟩,⟨Z3433,(R Z7589 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z335,Z4654,Z335,Z335⟩,⟨(R u96 Z1548 96),Z5667,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2647,(R Z7218 u83 83),Z2647,Z2647⟩,⟨Z3666,(R (R Z7673 u85 85) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u108 Z611 108),Z4929,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1770,Z6561,Z1770,Z1770⟩,⟨Z2983,(R (R Z7321 u83 83) u89 89),Z2983,Z2983⟩,⟨Z3878,(R Z7821 u116 116),Z3878,Z3878⟩⟩,⟨⟨(R Z1063 u17 17),Z5147,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u48 Z2048 48),(R Z6819 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3176,(R (R Z7509 u82 82) u85 85),Z3176,Z3176⟩,Z4186⟩⟩,⟨⟨⟨Z151,Z4446,Z151,Z151⟩,⟨(R (R Z1407 u83 83) u89 89),Z5453,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7117 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3488,(R Z7607 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z459,Z4726,Z459,Z459⟩,⟨(R u32 Z1579 32),Z5742,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2762,(R Z7237 u85 85),Z2762,Z2762⟩,⟨Z3719,(R (R Z7706 u89 89) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u77 Z703 77),Z4982,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1834,Z6745,Z1834,Z1834⟩,⟨(R u51 Z3017 51),(R Z7341 u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z3990⟩,⟨⟨Z1149,Z5208,Z1149,Z1149⟩,⟨Z2146,Z6840,Z2146,Z2146⟩,⟨(R Z3233 u55 55),(R Z7526 u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4238⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4510,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1444 96),Z5493,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2460 48),Z7156,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3536,(R Z7631 u83 83),Z3536,Z3536⟩⟩,⟨⟨(R Z510 u73 73),Z4778,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1632 32),(R Z6237 u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u119 Z2828 119),Z7257,(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3816,Z7739,Z3816,Z3816⟩⟩,⟨⟨Z894,Z5016,Z894,Z894⟩,⟨Z1923,(R Z6768 u89 89),Z1923,Z1923⟩,⟨Z3054,Z7368,Z3054,Z3054⟩,Z4058⟩,⟨⟨(R u32 Z1219 32),Z5321,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2187 u110 110),Z6867,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3322,(R (R Z7546 u82 82) u116 116),Z3322,Z3322⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4344,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1315,Z5384,Z1315,Z1315⟩,⟨(R u112 (R u108 Z2269 108) 112),Z7061,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3394,(R (R Z7576 u83 83) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z300,Z4594,Z300,Z300⟩,⟨(R u32 Z1520 32),Z5637,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7205 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3620,(R Z7657 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z587 u44 44),Z4912,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6415 u83 83),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2942 u89 89),Z7291,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3864,Z7790,Z3864,Z3864⟩⟩,⟨⟨Z1005,Z5117,Z1005,Z1005⟩,⟨(R u119 Z2015 119),(R (R Z6806 u83 83) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3135,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3135,Z3135⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4410,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1364,Z5435,Z1364,Z1364⟩,⟨(R Z2318 u13 13),(R (R Z7101 u83 83) u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3439,(R Z7594 u83 83),Z3439,Z3439⟩⟩,⟨⟨(R Z348 u67 67),Z4670,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1558 96),Z5674,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2713 113),(R Z7224 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3684,(R Z7685 u85 85),Z3684,Z3684⟩⟩,⟨⟨(R u77 Z648 77),Z4940,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u51 Z1782 51),Z6641,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2989,(R Z7325 u83 83),Z2989,Z2989⟩,⟨Z3882,(R Z7835 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z1095,Z5160,Z1095,Z1095⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6823 u85 85) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3184,(R (R Z7513 u82 82) u89 89),Z3184,Z3184⟩,Z4196⟩⟩,⟨⟨⟨Z161,Z4462,Z161,Z161⟩,⟨Z1413,Z5466,Z1413,Z1413⟩,⟨(R u48 Z2402 48),(R Z7125 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3496,(R Z7613 u83 83),Z3496,Z3496⟩⟩,⟨⟨Z475,Z4735,Z475,Z475⟩,⟨(R u96 Z1599 96),Z5796,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2776,(R (R Z7242 u89 89) u116 116),Z2776,Z2776⟩,⟨Z3756,(R (R Z7718 u89 89) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z746 u13 13),Z4991,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u108 Z1853 108),(R Z6750 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3028,(R (R Z7347 u89 89) u116 116),Z3028,Z3028⟩,Z4010⟩,⟨⟨Z1162,Z5235,Z1162,Z1162⟩,⟨(R Z2159 u44 44),Z6847,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u119 Z3248 119),(R Z7532 u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z4250⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z4530,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u96 Z1451 96),Z5587,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R Z7162 u116 116),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3560,(R (R Z7636 u85 85) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z520,Z4791,Z520,Z520⟩,⟨(R u32 Z1638 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7263,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3828,(R Z7748 u116 116),Z3828,Z3828⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5055,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1929,(R Z6773 u116 116),Z1929,Z1929⟩,⟨(R Z3078 u44 44),(R Z7377 u116 116),(R Z3078 u44 44),(R Z3078 u44 44)⟩,Z4068⟩,⟨⟨(R u96 Z1235 96),Z5342,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,(R Z6873 u116 116),Z2204,Z2204⟩,⟨Z3327,(R (R Z7554 u82 82) u116 116),Z3327,Z3327⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1327,Z5398,Z1327,Z1327⟩,⟨(R u112 (R u108 Z2279 108) 112),(R (R Z7082 u82 82) u83 83),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3412,(R (R Z7580 u83 83) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z310,Z4610,Z310,Z310⟩,⟨(R u32 Z1530 32),Z5653,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u51 Z2633 51),(R (R Z7209 u82 82) u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3639,(R (R Z7661 u85 85) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z593,Z4920,Z593,Z593⟩,⟨Z1755,(R Z6437 u83 83),Z1755,Z1755⟩,⟨Z2962,(R Z7311 u82 82),Z2962,Z2962⟩,⟨Z3870,(R Z7797 u116 116),Z3870,Z3870⟩⟩,⟨⟨Z1015,Z5126,Z1015,Z1015⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6810 u83 83),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3147,(R (R Z7500 u82 82) u83 83),Z3147,Z3147⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4426,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1374,Z5439,Z1374,Z1374⟩,⟨(R u77 Z2340 77),(R Z7106 u83 83),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3455,(R Z7598 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u6 Z354 6),Z4686,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1570,Z5697,Z1570,Z1570⟩,⟨Z2734,(R Z7228 u85 85),Z2734,Z2734⟩,⟨Z3701,(R (R Z7691 u89 89) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R u77 Z658 77),Z4953,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6734 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2996,(R Z7330 u83 83),Z2996,Z2996⟩,⟨Z3886,Z7847,Z3886,Z3886⟩⟩,⟨⟨(R u6 Z1105 6),Z5177,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R Z2131 u73 73),(R Z6829 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3202,(R (R Z7517 u82 82) u89 89),Z3202,Z3202⟩,Z4210⟩⟩,⟨⟨⟨Z179,Z4478,Z179,Z179⟩,⟨(R u32 Z1420 32),Z5470,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2406 48),Z7135,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3510,(R (R Z7618 u83 83) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z497,Z4740,Z497,Z497⟩,⟨(R u96 Z1603 96),Z6023,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2782,Z7248,Z2782,Z2782⟩,⟨Z3760,(R Z7724 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R u77 Z761 77),Z4997,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1873,Z6755,Z1873,Z1873⟩,⟨Z3037,Z7355,Z3037,Z3037⟩,Z4022⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5241,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u108 Z2166 108),Z6853,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7537 u82 82),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4550,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1458 96),Z5592,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2510 113),(R Z7175 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,(R (R Z7642 u85 85) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R Z533 u9 9),Z4807,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1644 96),(R Z6373 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2862 u55 55),(R Z7272 u116 116),(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3832,(R Z7757 u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u51 Z945 51),Z5065,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u6 Z1934 6),(R (R Z6793 u82 82) u83 83),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7385 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,Z4080⟩,⟨⟨(R u96 Z1242 96),Z5351,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2214 u44 44),(R Z7041 u85 85),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R Z7560 u82 82),Z3335,Z3335⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4326,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1255,Z5374,Z1255,Z1255⟩,⟨(R u108 Z2224 108),Z7050,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3359,(R (R Z7568 u83 83) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u6 Z261 6),Z4566,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1484,Z5610,Z1484,Z1484⟩,⟨(R u113 Z2553 113),Z7180,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R Z7649 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z557,Z4904,Z557,Z557⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6397 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),(R Z7278 u116 116),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩,⟨Z3854,Z7775,Z3854,Z3854⟩⟩,⟨⟨(R Z957 u17 17),Z5089,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R Z6798 u82 82),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨Z3121,Z7397,Z3121,Z3121⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5416,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z7093 u82 82),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3427,(R (R Z7586 u83 83) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z328,Z4642,Z328,Z328⟩,⟨(R u32 Z1535 32),Z5663,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u51 Z2638 51),(R (R Z7215 u83 83) u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3660,(R Z7668 u85 85),Z3660,Z3660⟩⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨Z1762,Z6541,Z1762,Z1762⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7318 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3875,Z7815,Z3875,Z3875⟩⟩,⟨⟨Z1044,Z5137,Z1044,Z1044⟩,⟨(R u48 Z2041 48),(R Z6816 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3158,(R (R Z7505 u82 82) u85 85),Z3158,Z3158⟩,Z4162⟩⟩,⟨⟨⟨Z141,Z4438,Z141,Z141⟩,⟨Z1385,Z5445,Z1385,Z1385⟩,⟨(R u48 Z2351 48),(R (R Z7112 u85 85) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3463,(R Z7604 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z4710,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u32 Z1576 32),Z5724,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7233 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3710,(R Z7700 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4979,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1822,Z6741,Z1822,Z1822⟩,⟨(R u51 Z3008 51),(R Z7336 u85 85),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z3984⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5202,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z2141,(R Z6837 u89 89),Z2141,Z2141⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7523 u82 82),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4226⟩⟩,⟨⟨⟨Z186,Z4498,Z186,Z186⟩,⟨(R u32 Z1431 32),Z5480,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2411 48),Z7144,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3522,(R Z7625 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R Z507 u73 73),Z4771,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1608 96),Z6221,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u119 Z2822 119),Z7254,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3784,Z7734,Z3784,Z3784⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5012,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,(R Z6765 u82 82),Z1899,Z1899⟩,⟨(R Z3049 u115 115),Z7363,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4052⟩,⟨⟨(R u32 Z1210 32),Z5314,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u108 Z2177 108),Z6861,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,(R Z7543 u82 82),Z3317,Z3317⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,Z5381,Z1307,Z1307⟩,⟨Z2231,(R Z7056 u85 85),Z2231,Z2231⟩,⟨Z3380,(R (R (R Z7572 u83 83) u85 85) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u6 Z268 6),Z4582,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨(R u77 Z1508 77),Z5619,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7202 u82 82) u83 83),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3617,(R Z7653 u85 85),Z3617,Z3617⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4908,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6407 u83 83) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2930 113),Z7284,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3861,(R Z7784 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z992,Z5095,Z992,Z992⟩,⟨Z1977,(R Z6803 u82 82),Z1977,Z1977⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7492 u82 82) u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4398,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z5432,Z1360,Z1360⟩,⟨Z2306,(R Z7098 u83 83),Z2306,Z2306⟩,⟨Z3434,(R Z7590 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z336,Z4658,Z336,Z336⟩,⟨(R u96 Z1549 96),Z5671,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2648,(R Z7220 u83 83),Z2648,Z2648⟩,⟨Z3668,(R (R Z7675 u85 85) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z612 u80 80),Z4930,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1772,(R Z6577 u116 116),Z1772,Z1772⟩,⟨Z2984,(R Z7322 u83 83),Z2984,Z2984⟩,⟨Z3879,Z7830,Z3879,Z3879⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5150,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2050 48),(R Z6820 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3179,(R (R Z7510 u82 82) u85 85),Z3179,Z3179⟩,Z4190⟩⟩,⟨⟨⟨Z158,Z4450,Z158,Z158⟩,⟨(R (R Z1408 u83 83) u89 89),Z5454,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7118 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3491,(R Z7609 u83 83),Z3491,Z3491⟩⟩,⟨⟨Z471,Z4730,Z471,Z471⟩,⟨(R u32 Z1580 32),Z5746,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2771,(R Z7238 u89 89),Z2771,Z2771⟩,⟨Z3733,(R (R Z7712 u89 89) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z4984,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R Z1843 u44 44),Z6746,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3018,(R Z7342 u85 85),Z3018,Z3018⟩,Z3994⟩,⟨⟨Z1151,Z5209,Z1151,Z1151⟩,⟨Z2153,Z6841,Z2153,Z2153⟩,⟨Z3234,(R Z7528 u82 82),Z3234,Z3234⟩,Z4242⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4514,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1445 96),Z5494,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2462 48),(R Z7158 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3553,(R Z7632 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R u32 Z1634 32),(R Z6269 u116 116),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u119 Z2833 119),(R Z7259 u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3817,Z7740,Z3817,Z3817⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5022,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1924,Z6769,Z1924,Z1924⟩,⟨(R Z3073 u44 44),Z7369,(R Z3073 u44 44),(R Z3073 u44 44)⟩,Z4062⟩,⟨⟨(R u32 Z1221 32),Z5323,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z6869 u116 116),Z2189,Z2189⟩,⟨Z3323,(R Z7549 u82 82),Z3323,Z3323⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨Z35,Z4346,Z35,Z35⟩,⟨Z1316,Z5385,Z1316,Z1316⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7062 u116 116),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3395,(R (R Z7577 u83 83) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z306,Z4598,Z306,Z306⟩,⟨(R u32 Z1521 32),Z5638,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7206 u82 82),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3632,(R Z7658 u85 85),Z3632,Z3632⟩⟩,⟨⟨(R Z588 u44 44),Z4914,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6421 u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2946,(R (R Z7307 u82 82) u83 83),Z2946,Z2946⟩,⟨Z3866,Z7794,Z3866,Z3866⟩⟩,⟨⟨Z1008,Z5118,Z1008,Z1008⟩,⟨Z2016,(R (R Z6807 u83 83) u89 89),Z2016,Z2016⟩,⟨Z3137,(R (R Z7496 u82 82) u83 83),Z3137,Z3137⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4414,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨(R Z2319 u13 13),(R Z7102 u83 83),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3451,(R Z7595 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R Z349 u67 67),Z4674,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1559 96),Z5679,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7225 u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3686,(R Z7687 u85 85),Z3686,Z3686⟩⟩,⟨⟨(R u77 Z652 77),Z4944,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u51 Z1785 51),Z6701,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2991,(R (R Z7326 u83 83) u116 116),Z2991,Z2991⟩,⟨Z3883,(R Z7836 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z1096,Z5164,Z1096,Z1096⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6826 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3189,(R (R Z7514 u82 82) u89 89),Z3189,Z3189⟩,Z4198⟩⟩,⟨⟨⟨Z164,Z4466,Z164,Z164⟩,⟨(R u32 Z1414 32),Z5467,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2403 48),Z7128,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R Z7615 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z478,Z4736,Z478,Z478⟩,⟨(R u96 Z1600 96),Z5797,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2777,(R Z7243 u89 89),Z2777,Z2777⟩,⟨Z3757,(R (R Z7720 u89 89) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z747 u13 13),Z4993,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u108 Z1859 108),(R Z6751 u83 83),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3029,(R Z7350 u89 89),Z3029,Z3029⟩,Z4012⟩,⟨⟨(R Z1173 u55 55),Z5236,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2162 u44 44),Z6849,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3250,(R (R Z7533 u82 82) u116 116),Z3250,Z3250⟩,Z4254⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z4534,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u96 Z1452 96),Z5588,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2507 113),Z7170,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3561,(R (R (R Z7637 u85 85) u89 89) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z522,Z4800,Z522,Z522⟩,⟨(R u32 Z1639 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7266 u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3829,Z7752,Z3829,Z3829⟩⟩,⟨⟨Z941,Z5057,Z941,Z941⟩,⟨Z1930,Z6776,Z1930,Z1930⟩,⟨(R u108 Z3081 108),Z7380,(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z4070⟩,⟨⟨(R u96 Z1236 96),Z5343,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2205,Z6881,Z2205,Z2205⟩,⟨Z3328,(R (R Z7555 u82 82) u116 116),Z3328,Z3328⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4366,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1328,Z5402,Z1328,Z1328⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7086 u82 82),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3415,(R (R Z7581 u83 83) u89 89),Z3415,Z3415⟩⟩,⟨⟨Z319,Z4614,Z319,Z319⟩,⟨(R u32 Z1531 32),Z5654,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u51 Z2634 51),(R Z7210 u82 82),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3641,(R Z7662 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u108 Z595 108),Z4921,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1756,(R (R Z6469 u85 85) u116 116),Z1756,Z1756⟩,⟨Z2965,(R Z7312 u82 82),Z2965,Z2965⟩,⟨Z3871,(R Z7803 u116 116),Z3871,Z3871⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5127,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R Z6811 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3152,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3152,Z3152⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4430,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨(R u77 Z2341 77),(R (R Z7107 u85 85) u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3456,(R (R Z7599 u83 83) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u6 Z365 6),Z4690,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨Z2748,(R Z7229 u85 85),Z2748,Z2748⟩,⟨Z3703,(R Z7694 u89 89),Z3703,Z3703⟩⟩,⟨⟨(R u77 Z660 77),Z4954,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6735 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2997,(R Z7331 u83 83),Z2997,Z2997⟩,⟨Z3974,Z7852,Z3974,Z3974⟩⟩,⟨⟨(R u6 Z1112 6),Z5194,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R Z2133 u73 73),(R Z6830 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7519 u82 82) u89 89),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4212⟩⟩,⟨⟨⟨Z180,Z4482,Z180,Z180⟩,⟨(R u32 Z1424 32),Z5472,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2407 48),Z7138,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3512,(R (R Z7620 u83 83) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z501,Z4741,Z501,Z501⟩,⟨(R u96 Z1604 96),(R Z6177 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2783,Z7249,Z2783,Z2783⟩,⟨Z3761,(R Z7730 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R u77 Z762 77),Z5001,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1880,Z6757,Z1880,Z1880⟩,⟨Z3038,(R Z7356 u116 116),Z3038,Z3038⟩,Z4026⟩,⟨⟨Z1201,Z5248,Z1201,Z1201⟩,⟨Z2170,Z6854,Z2170,Z2170⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7538 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4554,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1463,Z5597,Z1463,Z1463⟩,⟨(R u113 Z2517 113),(R Z7176 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7643 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R Z536 u9 9),Z4808,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z6377 u82 82) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2864 u55 55),Z7273,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3842,(R Z7758 u116 116),Z3842,Z3842⟩⟩,⟨⟨(R u51 Z946 51),Z5067,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u6 Z1937 6),(R (R Z6794 u82 82) u85 85),(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z3105,(R Z7386 u116 116),Z3105,Z3105⟩,Z4082⟩,⟨⟨(R u96 Z1244 96),Z5352,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u108 Z2217 108),(R Z7042 u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3337,(R Z7564 u82 82),Z3337,Z3337⟩,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4330,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5375,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u108 Z2225 108),Z7051,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3372,(R (R Z7569 u83 83) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u6 Z262 6),Z4570,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1489 u13 13),Z5611,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u113 Z2554 113),Z7181,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R Z7650 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4905,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6401 u83 83) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2921 113),(R Z7280 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3858,(R Z7776 u116 116),Z3858,Z3858⟩⟩,⟨⟨Z989,Z5090,Z989,Z989⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),(R Z6799 u82 82),(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7489 u82 82) u83 83) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4386,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5418,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2292 108),(R (R Z7095 u83 83) u85 85),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3430,(R (R Z7587 u83 83) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z330,Z4646,Z330,Z330⟩,⟨(R u96 Z1546 96),Z5665,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2645,(R (R Z7216 u83 83) u89 89),Z2645,Z2645⟩,⟨Z3661,(R Z7670 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R u108 Z606 108),Z4927,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1763,Z6543,Z1763,Z1763⟩,⟨Z2973,(R Z7319 u82 82),Z2973,Z2973⟩,⟨Z3876,(R Z7818 u116 116),Z3876,Z3876⟩⟩,⟨⟨Z1045,Z5138,Z1045,Z1045⟩,⟨(R u48 Z2045 48),(R Z6817 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3163,(R (R (R Z7506 u82 82) u85 85) u116 116),Z3163,Z3163⟩,Z4166⟩⟩,⟨⟨⟨Z147,Z4442,Z147,Z147⟩,⟨Z1396,Z5447,Z1396,Z1396⟩,⟨(R u48 Z2352 48),(R Z7115 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z7605 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4714,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1577 32),Z5737,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7235 u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3716,(R Z7702 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z671,Z4980,Z671,Z671⟩,⟨Z1828,(R Z6742 u116 116),Z1828,Z1828⟩,⟨Z3009,(R (R Z7337 u85 85) u116 116),Z3009,Z3009⟩,Z3986⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5203,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z2144,(R Z6838 u89 89),Z2144,Z2144⟩,⟨Z3211,(R Z7524 u82 82),Z3211,Z3211⟩,Z4230⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4502,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1432 32),Z5488,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2427,(R Z7146 u116 116),Z2427,Z2427⟩,⟨Z3524,(R Z7626 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R Z508 u73 73),Z4773,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1624,Z6223,Z1624,Z1624⟩,⟨(R u119 Z2823 119),Z7255,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3810,(R Z7735 u116 116),Z3810,Z3810⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1920,(R Z6766 u83 83),Z1920,Z1920⟩,⟨(R Z3051 u115 115),(R Z7364 u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4054⟩,⟨⟨(R u32 Z1212 32),Z5318,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u108 Z2178 108),Z6862,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3319,(R Z7544 u82 82),Z3319,Z3319⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4338,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1309,Z5382,Z1309,Z1309⟩,⟨Z2235,(R Z7057 u89 89),Z2235,Z2235⟩,⟨Z3385,(R (R Z7573 u83 83) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u6 Z270 6),Z4586,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5624,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7203 u82 82) u85 85),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3618,(R (R Z7654 u85 85) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨Z1712,(R Z6409 u83 83),Z1712,Z1712⟩,⟨(R u113 Z2933 113),Z7285,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3862,(R Z7785 u116 116),Z3862,Z3862⟩⟩,⟨⟨Z993,Z5096,Z993,Z993⟩,⟨Z1990,(R Z6804 u82 82),Z1990,Z1990⟩,⟨Z3132,(R (R Z7493 u82 82) u83 83),Z3132,Z3132⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4402,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1362,Z5433,Z1362,Z1362⟩,⟨Z2312,(R Z7099 u83 83),Z2312,Z2312⟩,⟨Z3436,(R (R Z7591 u83 83) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z346,Z4662,Z346,Z346⟩,⟨(R u96 Z1556 96),Z5672,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7221 u83 83) u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3670,(R (R Z7676 u85 85) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u77 Z646 77),Z4931,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u51 Z1773 51),Z6593,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2985,(R Z7323 u83 83),Z2985,Z2985⟩,⟨Z3880,Z7832,Z3880,Z3880⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5156,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2083,(R Z6821 u85 85),Z2083,Z2083⟩,⟨Z3181,(R (R Z7511 u82 82) u85 85),Z3181,Z3181⟩,Z4192⟩⟩,⟨⟨⟨Z159,Z4454,Z159,Z159⟩,⟨(R (R Z1410 u83 83) u89 89),Z5455,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2363 48),(R Z7119 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3493,(R Z7610 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z472,Z4733,Z472,Z472⟩,⟨(R u32 Z1581 32),Z5764,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2774,(R Z7239 u89 89),Z2774,Z2774⟩,⟨Z3735,(R Z7715 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z724,Z4985,Z724,Z724⟩,⟨(R u108 Z1846 108),Z6747,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u51 Z3019 51),(R Z7344 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z3998⟩,⟨⟨Z1159,Z5214,Z1159,Z1159⟩,⟨Z2156,(R Z6842 u116 116),Z2156,Z2156⟩,⟨(R Z3235 u55 55),(R Z7529 u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4246⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4522,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1446 96),Z5498,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2464 48),(R Z7160 u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3557,(R (R Z7634 u85 85) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z518,Z4782,Z518,Z518⟩,⟨(R u32 Z1636 32),(R (R Z6349 u82 82) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7260,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3823,Z7741,Z3823,Z3823⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5028,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1925,Z6770,Z1925,Z1925⟩,⟨(R Z3075 u44 44),Z7370,(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4064⟩,⟨⟨(R u96 Z1229 96),Z5330,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2201,(R Z6871 u116 116),Z2201,Z2201⟩,⟨Z3325,(R Z7550 u82 82),Z3325,Z3325⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4354,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1317,Z5389,Z1317,Z1317⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7066,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3397,(R (R Z7578 u83 83) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z308,Z4602,Z308,Z308⟩,⟨(R u32 Z1522 32),Z5642,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7207 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3635,(R Z7659 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R Z590 u44 44),Z4915,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6425 u83 83) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2958,(R (R Z7308 u82 82) u85 85),Z2958,Z2958⟩,⟨Z3868,Z7795,Z3868,Z3868⟩⟩,⟨⟨Z1010,Z5120,Z1010,Z1010⟩,⟨(R u119 Z2019 119),(R Z6808 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3138,(R (R Z7498 u82 82) u83 83),Z3138,Z3138⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4418,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1371,Z5437,Z1371,Z1371⟩,⟨Z2338,(R Z7104 u83 83),Z2338,Z2338⟩,⟨Z3452,(R Z7596 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R Z352 u67 67),Z4678,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1560 96),Z5692,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7226 u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3688,(R Z7688 u89 89),Z3688,Z3688⟩⟩,⟨⟨(R u77 Z653 77),Z4946,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R Z1812 u115 115),Z6703,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2993,(R Z7327 u83 83),Z2993,Z2993⟩,⟨Z3884,(R Z7840 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u6 Z1101 6),Z5172,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6827 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3191,(R (R Z7515 u82 82) u89 89),Z3191,Z3191⟩,Z4202⟩⟩,⟨⟨⟨Z165,Z4470,Z165,Z165⟩,⟨(R u32 Z1418 32),Z5468,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2404 48),Z7130,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3505,(R Z7616 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R Z483 u9 9),Z4737,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1601 96),Z5801,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2780,(R Z7245 u89 89),Z2780,Z2780⟩,⟨Z3758,(R (R Z7721 u89 89) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R Z748 u13 13),Z4995,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6753 u89 89),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3032,(R Z7351 u89 89),Z3032,Z3032⟩,Z4014⟩,⟨⟨(R u119 Z1184 119),Z5237,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u108 Z2164 108),(R Z6850 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u119 Z3252 119),(R Z7534 u82 82),(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z4256⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z4542,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R u96 Z1456 96),Z5589,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2508 113),Z7171,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R (R Z7640 u85 85) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z529,Z4802,Z529,Z529⟩,⟨(R u32 Z1642 32),(R Z6361 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2840,Z7269,Z2840,Z2840⟩,⟨Z3830,(R Z7754 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z942,Z5058,Z942,Z942⟩,⟨(R u6 Z1931 6),Z6777,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u108 Z3088 108),Z7381,(R u108 Z3088 108),(R u108 Z3088 108)⟩,Z4074⟩,⟨⟨(R u96 Z1238 96),Z5345,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2209,Z6882,Z2209,Z2209⟩,⟨Z3331,(R (R Z7556 u82 82) u116 116),Z3331,Z3331⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4370,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1330,Z5403,Z1330,Z1330⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7088 u82 82),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3417,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z320,Z4618,Z320,Z320⟩,⟨(R u32 Z1532 32),Z5656,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u51 Z2635 51),(R Z7212 u82 82),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3654,(R Z7664 u85 85),Z3654,Z3654⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨Z1759,(R (R Z6471 u85 85) u116 116),Z1759,Z1759⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7313 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3872,(R Z7805 u116 116),Z3872,Z3872⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5128,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2035 48),(R (R Z6812 u83 83) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3153,(R (R Z7502 u82 82) u85 85),Z3153,Z3153⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4432,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7109 u85 85),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3458,(R Z7600 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u6 Z366 6),Z4698,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u32 Z1573 32),Z5711,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2749,(R Z7230 u85 85),Z2749,Z2749⟩,⟨Z3704,(R Z7695 u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4956,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1818,(R Z6736 u85 85),Z1818,Z1818⟩,⟨Z2999,(R (R Z7332 u85 85) u89 89),Z2999,Z2999⟩,Z3976⟩,⟨⟨(R u6 Z1114 6),Z5197,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z2134 u73 73),(R (R Z6833 u89 89) u116 116),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3206 u128 128),(R (R Z7520 u82 82) u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4214⟩⟩,⟨⟨⟨Z181,Z4486,Z181,Z181⟩,⟨(R u32 Z1425 32),Z5474,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2408 48),(R Z7139 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3515,(R (R Z7621 u83 83) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z503,Z4751,Z503,Z503⟩,⟨(R u96 Z1605 96),(R Z6181 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2785,Z7250,Z2785,Z2785⟩,⟨Z3762,(R Z7731 u89 89),Z3762,Z3762⟩⟩,⟨⟨(R u77 Z764 77),Z5005,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6758 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3044,Z7359,Z3044,Z3044⟩,Z4038⟩,⟨⟨(R u32 Z1203 32),Z5249,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2171,Z6855,Z2171,Z2171⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7539 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4266⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4556,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1466,Z5598,Z1466,Z1466⟩,⟨(R u113 Z2519 113),(R Z7177 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,(R Z7644 u85 85),Z3579,Z3579⟩⟩,⟨⟨(R Z538 u9 9),Z4809,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1648 96),(R Z6381 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2865 u55 55),Z7275,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3847,Z7768,Z3847,Z3847⟩⟩,⟨⟨(R u51 Z954 51),Z5069,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u6 Z1943 6),(R (R Z6795 u82 82) u89 89),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z3108,(R Z7387 u116 116),Z3108,Z3108⟩,Z4084⟩,⟨⟨(R u96 Z1245 96),Z5353,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u108 Z2218 108),Z7044,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3339,(R Z7565 u82 82),Z3339,Z3339⟩,Z4318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32769 ok32769)
