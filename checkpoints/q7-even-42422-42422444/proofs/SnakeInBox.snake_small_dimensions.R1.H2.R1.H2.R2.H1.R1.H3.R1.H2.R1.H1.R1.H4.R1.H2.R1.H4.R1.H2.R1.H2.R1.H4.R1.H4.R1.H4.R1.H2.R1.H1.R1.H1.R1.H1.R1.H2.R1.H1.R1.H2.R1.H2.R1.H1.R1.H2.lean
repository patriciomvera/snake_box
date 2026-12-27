import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38474 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3309861) (lf 7305649321597894688782) (lf 286731)) (node (lf 1315079681447600162) (lf 963865983540813870) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14295867593) (lf 9371864810638310735902) (lf 14295867593) (lf 14295867593)) (node (lf 16577781959) (lf 747686058225090572) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3539291) (lf 1107967979624955926) (lf 42334217805837)) (node (lf 1523884) (lf 1080981565829988387) (lf 1523884) (lf 1523884)) (node (lf 1679437) (lf 9298239971626505338924) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 747686058896179222) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 3506559) (lf 111063962566726) (lf 1237139)) (node (lf 64324987297813) (lf 5829873772398985314328) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 7896134307331279798330) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238713) (lf 1157536168196784198) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008792731) (lf 927827290380066844) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 9297969746852769595420) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 9371909876321398472788) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 8559982879317617229832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 127552879132686) (lf 13355786375)) (node (lf 1324087979945549858) (lf 963870381587218467) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468220762355195970) (lf 7600842277067709333544) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136904835899593) (lf 725162012908371982) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891648401540) (lf 3211625) (lf 891797395863027738) (lf 918828891648401540)) (node (lf 3288719399) (lf 1135039055815114819) (lf 3288719399) (lf 3288719399)) (node (lf 43435743043599) (lf 8855364992568851546158) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 738678859909857306) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047977422454807) (lf 837748700024881168) (lf 137452510462026) (lf 1252047977422454807)) (node (lf 93696104730989123407757334) (lf 6641584554839210524696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 9372080998813587701818) (lf 5973401685) (lf 5973401685)) (node (lf 67627146502203) (lf 13557047370) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33537051025421) (lf 774706000279396382) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 9371873816738053865500) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 9298239996915272777818) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 9127690248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 1107976775717404692) (lf 92918464454791)) (node (lf 57727112241189) (lf 954873077803057219) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865442438) (lf 8855274917277769089064) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 876619) (lf 88520216379406) (lf 876619) (lf 876619))) (node (node (lf 113810124972175) (lf 3441009) (lf 91270471270436) (lf 113810124972175)) (node (lf 3288703017) (lf 6198808649475800924176) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378695822) (lf 9298059832039456702516) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826975031351) (lf 1157562553523453978) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7895918115861830975622) (lf 1134986279256350736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 9371864807339775852568) (lf 3825655849) (lf 3825655849)) (node (lf 16711885001) (lf 9298276015816687157320) (lf 16711885001) (lf 16711885001)) (node (lf 68727329235005) (lf 127554154233960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52228882915343) (lf 1116979577060089886) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 7895963155152276619294) (lf 8523341855) (lf 8523341855)) (node (lf 729121) (lf 1157503178686709768) (lf 729121) (lf 729121)) (node (lf 3440913) (lf 5682272791614206427148) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 9002749780780306956310) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 963883575726948387) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143177) (lf 9150548923247225389096) (lf 15638143177) (lf 15638143177)) (node (lf 8523472943) (lf 141300532297748) (lf 8523472943) (lf 8523472943))) (node (node (lf 44531361882121) (lf 3506553) (lf 1107975676206350372) (lf 44531361882121)) (node (lf 12550856885) (lf 7895963147455695224848) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 8855364996966898057270) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363734) (lf 891803996489564198) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 972878685320454294) (lf 1116976278525206552) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253801626) (lf 9372081008709192351820) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204578889919) (lf 1126035157578367094) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843072142) (lf 1144006672785104936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 9150404802561591132190) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 1157552656710696968) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522841) (lf 9396125708) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 9002749776382260445198) (lf 1204357)) (node (lf 99517145063557) (lf 1116988373153112110) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295834757) (lf 8043744273325080887326) (lf 14295834757) (lf 14295834757)) (node (lf 1908841) (lf 17248124940) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121271134789642) (lf 3440993) (lf 90170288537626) (lf 9887797121271134789642)) (node (lf 59926403915789) (lf 1135024762163740707) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052440094493458444) (lf 7896026214343152943150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056435) (lf 1157536164975558678) (lf 2056435) (lf 2056435))) (node (node (lf 46732801155093) (lf 702640709056036880) (lf 13288439878) (lf 46732801155093)) (node (lf 12416622757) (lf 7895909108658213191704) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415303) (lf 8043735281518988918842) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 17248600134) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008776339) (lf 963856087935901724) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 9371765730346996776988) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 9372081013107238862932) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 9224065665972369047560) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 137448483930126) (lf 11208417415)) (node (lf 127005338443943) (lf 1116992771199516707) (lf 127005338443943) (lf 127005338443943)) (node (lf 113812943986823) (lf 9150368779262130241576) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789159081) (lf 738678859104550926) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 17043571204107) (lf 3178861) (lf 111061009776666) (lf 17043571204107)) (node (lf 11142112670088899641358) (lf 1135043453861691459) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100948774286038799349235726) (lf 8855401021365870575662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461525) (lf 909815645750247450) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615582834835) (lf 927820693310300176) (lf 15570141288) (lf 100615582834835)) (node (lf 16577405111) (lf 7895963151853741735960) (lf 16577405111) (lf 16577405111)) (node (lf 8120901717) (lf 9150512912042392404040) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229371) (lf 1157559258209747018) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736280076) (lf 819741997224189982) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 9371909845535072895004) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 9298276037806919712880) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 9224416946743304585224) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 884756) (lf 92918464454789)) (node (lf 89462576903014139050622984) (lf 1117002666804314179) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12101532535098593321030) (lf 8855337967672552390696) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727060930637) (lf 1107974028549603342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697607) (lf 3342709) (lf 9224119724561060380708) (lf 113811198697607)) (node (lf 7583703081) (lf 7600761199080276983824) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 8855419039062914973748) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672243) (lf 1157536165915082788) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7896026205551422750854) (lf 702645107102547992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 9372026936926361485336) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 9371873843126332932172) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1108013062487457896) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52231030431767) (lf 1144001175226966046) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325179) (lf 6715398556030482104350) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 1157507576733286408) (lf 1827025) (lf 1827025)) (node (lf 3178773) (lf 84671790792716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1812045835) (lf 3391821) (lf 9224119716864478986262) (lf 1812045835)) (node (lf 128105521160357) (lf 1080977167783411779) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 9371927866530652176424) (lf 1663051) (lf 1663051)) (node (lf 1648386740366983214) (lf 127554154201108) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 82209907429036952849072136) (lf 3244411) (lf 7453376409769309945894) (lf 82209907429036952849072136)) (node (lf 16308986037) (lf 7896026197850478526480) (lf 16308986037) (lf 16308986037)) (node (lf 16174948497) (lf 8855401025763917086774) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957162926262) (lf 17248337958) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 17044376608779) (lf 1143997876692082712) (lf 17044376608779) (lf 17044376608779)) (node (lf 1414164371881811994) (lf 7379454319987958022172) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1126021967331803290) (lf 9298122896727891165262) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153061709118423230) (lf 7305541231908302716936) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270361) (lf 918828887084392492) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 7600896314765679738910) (lf 1548465) (lf 1548465)) (node (lf 1990885) (lf 1107974028146950152) (lf 1990885) (lf 1990885)) (node (lf 3277083) (lf 9224416948942327840780) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 11074084997) (lf 3375401) (lf 9224119712466432475150) (lf 11074084997)) (node (lf 810742502202318980) (lf 981883680853491747) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15369609349) (lf 9150566932148176764958) (lf 15369609349) (lf 15369609349)) (node (lf 66527500509225) (lf 141296640294924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479126669) (lf 3539297) (lf 9224110711864247484442) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 1080983764853276739) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738507) (lf 9371783754641110941742) (lf 14832738507) (lf 14832738507)) (node (lf 66528305913909) (lf 1157552657650221078) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243039680132481045) (lf 756683906732064784) (lf 1044943972449714246) (lf 1243039680132481045)) (node (lf 16443154597) (lf 6420178589958019465240) (lf 16443154597) (lf 16443154597)) (node (lf 135804116066455) (lf 9371909862027747311674) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979483) (lf 141300532609094) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615122) (lf 1080949679992365084) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094074909) (lf 8043618171436002656284) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 9371927891819419615318) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 91268592222216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3359031) (lf 747680004065902612) (lf 1122313)) (node (lf 127005875298439) (lf 927843783054671907) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023109831) (lf 7379517376979811090472) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 1157516373229092878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863667727) (lf 3309933) (lf 10335649818) (lf 43433863667727)) (node (lf 11745419407) (lf 1144052852273938499) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 9150666020136072118318) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618382004) (lf 1044923634571608090) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118208171548823) (lf 963849490866135056) (lf 16375513196) (lf 118208171548823)) (node (lf 16577454263) (lf 7895990173451506008088) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 8043744296414825070664) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513274) (lf 17248878696) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 990895282853224602) (lf 927828389891694622) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341807) (lf 9371927859933582409756) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 141296371245064) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 7453124193896525578252) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 1126027458379579412) (lf 110512261111941)) (node (lf 89464347826477860678565896) (lf 1080976068271767587) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027399367) (lf 9371864816135868874792) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314408012) (lf 88520752545812) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786694) (lf 3277175) (lf 909817291930681380) (lf 927837190414786694)) (node (lf 11879702673) (lf 6198817656675055681552) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 9372080995515052818484) (lf 7583965257) (lf 7583965257)) (node (lf 136905775440055) (lf 1157552658589745188) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 31337759285257) (lf 783709902542848024) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 6641539521041959993372) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844770185290) (lf 9371909871923351961676) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872513900345000124) (lf 134151224066156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 900812289283219496) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 6862999530218191224862) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 1157516372826439688) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 91268860657676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 5033385995) (lf 3424597) (lf 111060741341206) (lf 5033385995)) (node (lf 8560081976655523119240) (lf 1144027563506122787) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291179273090748661770) (lf 9298275998224501112872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194641) (lf 141303619682324) (lf 7584194641) (lf 7584194641))) (node (node (lf 97316511015049) (lf 3391869) (lf 11140956198) (lf 97316511015049)) (node (lf 16308953235) (lf 7527172381168909221904) (lf 16308953235) (lf 16308953235)) (node (lf 12544308438262711230484) (lf 9150666024534118629430) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528306077753) (lf 141298385125414) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738724379) (lf 774704902311346204) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107355) (lf 6862963500321660567580) (lf 12685107355) (lf 12685107355)) (node (lf 6241869853) (lf 9298140911126400680014) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 8559928836122088685576) (lf 1056893) (lf 1056893))) (node (node (lf 1319065) (lf 1116987273641484332) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 8855274911780210950174) (lf 1515681) (lf 1515681)) (node (lf 1908965) (lf 88520081440780) (lf 1908965) (lf 1908965)) (node (lf 3490077) (lf 9529622542) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1351813) (lf 3506473) (lf 111060204470286) (lf 1351813)) (node (lf 1026919682631049348) (lf 1135006070465789987) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125358554284164) (lf 9372026940224896368670) (lf 125358554284164) (lf 125358554284164)) (node (lf 132506789404841) (lf 1125988426924900364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835717) (lf 3260771) (lf 9002758790178584969242) (lf 112711552835717)) (node (lf 11611185293) (lf 1144034160575987747) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 9298077843139431333934) (lf 14832738445) (lf 14832738445)) (node (lf 1675405039931916340) (lf 1157559254720086038) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47830836387863) (lf 810727102260609040) (lf 127556905664586) (lf 47830836387863)) (node (lf 65425170161687) (lf 8043492068447412797464) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108004270018969750) (lf 9371927876426256826426) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727731871803) (lf 1126008769299300422) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 1134992876326379548) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9371783744745506291740) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 9298276023513268551766) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 108860778528776) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 747687700647411732) (lf 40134926082057)) (node (lf 1035927981128999046) (lf 981886979388497978) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035945575865450695) (lf 9150404808059149271080) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 893035) (lf 1157536164438687758) (lf 893035) (lf 893035))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 9003056027753991962650) (lf 9961593105864873598986)) (node (lf 3288719405) (lf 6862873421732043227152) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378728646) (lf 9372062977818008420398) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2023543) (lf 1157559254988521498) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1080943082922598416) (lf 137455329034356) (lf 100615985488019)) (node (lf 135801968320663) (lf 9150404799263056248856) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 9371909869724328706120) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 16510099574) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 981871586225446942) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 9372080982320913285148) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 141303619682337) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 9224011624975863758860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261243017) (lf 3424585) (lf 84672461881366) (lf 110512261243017)) (node (lf 128104447402149) (lf 1144026463994478627) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 9150512894450206359592) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523751531) (lf 141298250317844) (lf 8523751531) (lf 8523751531))) (node (node (lf 9346855575561) (lf 3408249) (lf 135250937036836) (lf 9346855575561)) (node (lf 16174686381) (lf 7895918111459421437968) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9150485880549023481910) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323415) (lf 1157559255659610148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252200188107194376) (lf 963853888912908312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 7822131141761518780444) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 9298239989218691383372) (lf 138003676356811) (lf 138003676356811)) (node (lf 8523833463) (lf 141304022384748) (lf 8523833463) (lf 8523833463))) (node (node (lf 7010483411371519295630) (lf 1116985074618007587) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516145) (lf 7379517371482252951582) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 1157536164036034568) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 9224263826554996965388) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42333143932939) (lf 3490135) (lf 134150485868566) (lf 42333143932939)) (node (lf 12550791341) (lf 1117009263874179139) (lf 12550791341) (lf 12550791341)) (node (lf 119860593524939) (lf 8043618180232095678508) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663492272) (lf 725164212468531222) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 9003056034351061729318) (lf 7674638256168252850316)) (node (lf 133053122248850) (lf 8043708236831480463376) (lf 133053122248850) (lf 133053122248850)) (node (lf 1761367) (lf 8043681238323460374586) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1157560355305472038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85232590957989897477251082) (lf 837755296490479644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325083) (lf 9297933718055750565916) (lf 12819325083) (lf 12819325083)) (node (lf 6241755165) (lf 9372026966613175435342) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 1125974681820758024) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 900815587818102830) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 7896107270340352737310) (lf 2105505) (lf 2105505)) (node (lf 1876133) (lf 725164211797442572) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 6051225688587089690638) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548875) (lf 3326245) (lf 7453223274187839537166) (lf 548875)) (node (lf 99517413531813) (lf 981880382318559267) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369609417) (lf 7896134291938117009438) (lf 15369609417) (lf 15369609417)) (node (lf 16577781927) (lf 891801246301208588) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997286160605194) (lf 3318163) (lf 1125982378402873366) (lf 9887652997286160605194)) (node (lf 1523886) (lf 1080981565829988419) (lf 1523886) (lf 1523886)) (node (lf 59929625469003) (lf 9372026947921477763116) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007283) (lf 1157516373765963798) (lf 2007283) (lf 2007283))) (node (node (lf 1269907) (lf 3539327) (lf 909835983628353606) (lf 1269907)) (node (lf 11363464596172608667668) (lf 6198808653873847435288) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12618104422856315822150) (lf 8043708259921224646714) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302812360920) (lf 13288128545) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102814874558611) (lf 927827290380328988) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845856923) (lf 6863008536317934354460) (lf 16845856923) (lf 16845856923)) (node (lf 14832853149) (lf 8855419056655101018196) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 693629116653715464) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 9530343438) (lf 10134610055)) (node (lf 1324087980348203042) (lf 981884780365135907) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762757849154) (lf 7895990182247599030312) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 128108474212521) (lf 1157507577135939598) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828892453707908) (lf 3228009) (lf 9002902905366661087258) (lf 918828892453707908)) (node (lf 4228243495) (lf 1144046255204073507) (lf 4228243495) (lf 4228243495)) (node (lf 5302214671) (lf 9150512897748741242926) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028021) (lf 738675009941438490) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047979033067543) (lf 900799095143424016) (lf 9224416983027188301898) (lf 1252047979033067543)) (node (lf 11437512784544503480342) (lf 6715371531134182948888) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401673) (lf 9298077857433082495048) (lf 5973401673) (lf 5973401673)) (node (lf 13946306041455445884986) (lf 17248632906) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 51129237069837) (lf 783713199668355102) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 9372026973210245202010) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 134149546344456) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499207) (lf 3408193) (lf 13288128532) (lf 110510650499207)) (node (lf 57727649128487) (lf 981894675969933347) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9150422822457658785832) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 141296774512654) (lf 8255266891) (lf 8255266891))) (node (node (lf 113811198713999) (lf 3457393) (lf 747687705345048612) (lf 113811198713999)) (node (lf 3288702993) (lf 6641530507245635469328) (lf 3288702993) (lf 3288702993)) (node (lf 999912930287337614) (lf 9371864822732938641460) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1684415537923154006) (lf 747687708901818404) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7896026205551489900690) (lf 1134986279256612880) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 8043744270026546003992) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 9372062992111659581512) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 141302814310504) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431771) (lf 1134993975837745182) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 8043537107742221467678) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 88519813005320) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457297) (lf 82472767504396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454317793767399558) (lf 3244363) (lf 9076536757075279380502) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 963883575726948419) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270217) (lf 9371909852132142661672) (lf 14564270217) (lf 14564270217)) (node (lf 1648386740367212622) (lf 141300800765972) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 82208726765350394861289480) (lf 3539321) (lf 1125990074984267812) (lf 82208726765350394861289480)) (node (lf 12282405011) (lf 8043537100045640073232) (lf 12282405011) (lf 12282405011)) (node (lf 14027432081) (lf 9150512902146787754038) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968363702) (lf 1157533967026012198) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7969822190145161576584) (lf 1134990677302861848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 9297870667660967264284) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051418) (lf 8043744299713359953998) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153061709118619870) (lf 1157562559697469558) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1318945) (lf 783720897659125804) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 9371765731446508404766) (lf 1564833) (lf 1564833)) (node (lf 876611) (lf 88519813726216) (lf 876611) (lf 876611)) (node (lf 3162395) (lf 134149814779916) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9076536752677232869390) (lf 1204359)) (node (lf 125906229469349) (lf 1135002771931029550) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369576581) (lf 8855401012569777553438) (lf 15369576581) (lf 15369576581)) (node (lf 66528037642313) (lf 1044923633632083980) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720901) (lf 3473761) (lf 738675008532152346) (lf 86321394720901)) (node (lf 11068316686594672459788) (lf 1135024762163740739) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249124504285802504204) (lf 9150404811357684154414) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2007157) (lf 10805755926) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 702640711203520528) (lf 134153707094086) (lf 46732801187861)) (node (lf 16443187381) (lf 8043483061248158040088) (lf 16443187381) (lf 16443187381)) (node (lf 119311441649815) (lf 8043744288718243676218) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854496202495295672) (lf 1044943976006484038) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073901723) (lf 963856087936163868) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 7379535384781250838556) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 8855419057754612645974) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 6125057697579801018376) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 1125977980356362254) (lf 13355901063)) (node (lf 127005875314855) (lf 1135007169977434147) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 9297942731852075089960) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 1157515273717448718) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25840603766799) (lf 3195245) (lf 9076707896060143026202) (lf 25840603766799)) (node (lf 11879702695) (lf 1144050653250650147) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 9150548926545760272430) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461493) (lf 1157536165243994138) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 927820693310562320) (lf 134155988795496) (lf 118207768879251)) (node (lf 101717107859607) (lf 8043537104443686584344) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 9298086864632337252424) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 1157560357721391178) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736230924) (lf 837756396002107422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 8855419025868775440412) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 9372063014101892137072) (lf 14967038159) (lf 14967038159)) (node (lf 3195149) (lf 5682236762817187397644) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 16375513108) (lf 110510650499205)) (node (lf 89464347826477860678582308) (lf 1135017065582231619) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12101532535098123534344) (lf 9371846801737359360040) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930605) (lf 1157560353694859278) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3162487) (lf 108862657576996) (lf 113811198828687)) (node (lf 7583703057) (lf 8043483056850111528976) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 9371927873127721943092) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538391) (lf 11007172644) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1253401) (lf 702645109250031640) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9372062965723380514840) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978123) (lf 8855392030659290234956) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067049149) (lf 1157560359734657128) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86440483642843358226989070) (lf 774711499381112872) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292335) (lf 6862972508620426952734) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 725164211529007112) (lf 2105567) (lf 2105567)) (node (lf 3277077) (lf 9076491715581447454732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3490125) (lf 7453376400973216923670) (lf 5033271307)) (node (lf 128104447385737) (lf 1117005965339246659) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081294923) (lf 9150666016837537234984) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648386739964330030) (lf 141302814277652) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 82209907429036952849055752) (lf 3277179) (lf 108862791794726) (lf 82209907429036952849055752)) (node (lf 16308936851) (lf 9150404794865009737744) (lf 16308936851) (lf 16308936851)) (node (lf 1744981) (lf 9150548930943806783542) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 1044926383820439590) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437673631771) (lf 711654505380560924) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414197357364871227) (lf 8043537106642709839900) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6241869909) (lf 9371909873022863589454) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 76974940848136) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270353) (lf 981879282806915107) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 7822257243650597011486) (lf 1548449) (lf 1548449)) (node (lf 1990887) (lf 1157560353292206088) (lf 1990887) (lf 1990887)) (node (lf 3293467) (lf 1125976880844734476) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1122437) (lf 3408169) (lf 7453376396575170412558) (lf 1122437)) (node (lf 1026919682631073957) (lf 1080962874132160564) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554317000) (lf 9298140884738121613342) (lf 125358554317000) (lf 125358554317000)) (node (lf 1621361844068098088) (lf 1098966829160628236) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112711552868493) (lf 3162467) (lf 91269800181786) (lf 112711552868493)) (node (lf 11879686309) (lf 1117012562409111587) (lf 11879686309) (lf 11879686309)) (node (lf 13758980237) (lf 7600959373956556062766) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 88520753250326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132513813) (lf 774698305241579536) (lf 9224416980828165046342) (lf 1243039680132513813)) (node (lf 134702591025317) (lf 6862900447727854010392) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101254) (lf 8855419042361449857082) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979451) (lf 1157559257941311558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 1080949679992627228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107765) (lf 8855274910680699322396) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 9150666042126304673878) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 9002758780282980319240) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3408183) (lf 10066509844) (lf 22541666230281)) (node (lf 819750800968704134) (lf 954865381221548067) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393151111) (lf 7600878305864728363048) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150634525732254580904) (lf 891801246435426318) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961448981879765196810) (lf 3162479) (lf 134150754304026) (lf 9961448981879765196810)) (node (lf 12819226767) (lf 5756068777307456864272) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 9298239972726016966702) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150688575524852891828) (lf 1157552657918656538) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100615582834823) (lf 963849490866397200) (lf 16509747308) (lf 100615582834823)) (node (lf 12282290327) (lf 7379517368183718068248) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 8855401035659521736776) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 1319020) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117414157133615939724) (lf 954849988058570782) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 9298239962830412316700) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 10805583892) (lf 14966972575) (lf 14966972575)) (node (lf 3326221) (lf 78074720927756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 137447141638164) (lf 92919001391241)) (node (lf 97318121824421) (lf 1080976068271767619) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 7896134297435675148328) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314407980) (lf 141297310679060) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 3309943) (lf 127554355527716) (lf 927837191354318991)) (node (lf 16174686383) (lf 6641539514444890226704) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 8043618185729653817398) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 90170758889508) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 48929945329673) (lf 810731500307120152) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 6715326497336932417564) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287955624935450) (lf 8855419052257054507084) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1153060609606779068) (lf 141303619682412) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550765582) (lf 918826688061136936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 8043591150937750011934) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 891801246032773128) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 9076545758776975998988) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155085) (lf 3359063) (lf 9224281846451064619030) (lf 1155085)) (node (lf 8560118005452542083208) (lf 1144027563506122819) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99740291233316286277107722) (lf 9372062974519473537064) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194609) (lf 135250735710228) (lf 7584194609) (lf 7584194609))) (node (node (lf 114908697059465) (lf 3416479) (lf 134151559610406) (lf 114908697059465)) (node (lf 16308986003) (lf 7896107262643771342864) (lf 16308986003) (lf 16308986003)) (node (lf 16443449557) (lf 9372026953419035902006) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 1098969579348983846) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 783712101566103580) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845873339) (lf 7379472334386467536924) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 9371927887421373104206) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 639585921125171208) (lf 1056889) (lf 1056889))) (node (node (lf 1319057) (lf 1135001672419213347) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 9150422816960100646942) (lf 2105529) (lf 2105529)) (node (lf 15638241445) (lf 141296639574028) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 1125977980355641358) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9597689991) (lf 3375405) (lf 8560199055398266290190) (lf 9597689991)) (node (lf 1368103) (lf 1144013269854748707) (lf 1368103) (lf 1368103)) (node (lf 125358554316932) (lf 9372080983420424912926) (lf 125358554316932) (lf 125358554316932)) (node (lf 136904835915977) (lf 1157562552583929868) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552966797) (lf 3309923) (lf 9076545766473557393434) (lf 112711552966797)) (node (lf 12684992653) (lf 1117024657037197347) (lf 12684992653) (lf 12684992653)) (node (lf 990906280989769868) (lf 9371864819434403758126) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905641320629) (lf 1157560354231730198) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447000599) (lf 819734300642795536) (lf 13556875338) (lf 47832447000599)) (node (lf 65424633159703) (lf 8855148807692109463576) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 9150666026733141884986) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243630683) (lf 1157562556476244038) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 15944730714125) (lf 1144000075715076124) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 7527172387765978988572) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 9372062999808240975958) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 9224263824355973709832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469110281) (lf 3391803) (lf 11006148628) (lf 1188972293469110281)) (node (lf 1035927981531652230) (lf 1080966172666970147) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 963883583378350214) (lf 9371765736944066543656) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8255283307) (lf 10805690382) (lf 8255283307) (lf 8255283307))) (node (node (lf 87420906365063) (lf 3309935) (lf 9224416956638909235226) (lf 87420906365063)) (node (lf 3288719401) (lf 7379382255796850196496) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 9372080992216517935150) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511255) (lf 1107974029354909722) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 1080943082922860560) (lf 137455463252086) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 9371765728147973521432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 8855419050058031251528) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 17248993398) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696870935) (lf 1080950779503992862) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341879) (lf 6715371534432717832222) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 725156514947497992) (lf 778321) (lf 778321)) (node (lf 3293455) (lf 747674506507747340) (lf 3293455) (lf 3293455)))) (node (node (node (lf 6198790635083801870468) (lf 3457353) (lf 6125057705276382412822) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 1144026463994478659) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906183) (lf 9298086847040151207976) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523751503) (lf 91270269943828) (lf 8523751503) (lf 8523751503))) (node (node (lf 26939175854093) (lf 3424633) (lf 137449960325156) (lf 26939175854093)) (node (lf 11879653521) (lf 8043492064049366286352) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9371846809433940754486) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323383) (lf 1157560355171254308) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119307280507017) (lf 981868287690563608) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 9372026965513663807564) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523833439) (lf 1108019659557224564) (lf 8523833439) (lf 8523833439))) (node (node (lf 8191075032088930599054) (lf 1116985074618228776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788214909369626001440) (lf 7896026205547059920926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 10805641224) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 111060070252556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3539287) (lf 135249997512726) (lf 24740957921293)) (node (lf 12483674284) (lf 1135023662652096547) (lf 12483674284) (lf 12483674284)) (node (lf 13826097355) (lf 7527172396562072010796) (lf 13826097355) (lf 13826097355)) (node (lf 140753663295664) (lf 738678859641421846) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 9224416963235979001894) (lf 7674638256168252850312)) (node (lf 133053390684306) (lf 9372026932528314974224) (lf 133053390684306) (lf 133053390684306)) (node (lf 48934106488855) (lf 8855337977568157040698) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 1125991177113255974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426366930954) (lf 837755297094647836) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16845889723) (lf 6862972507520915324956) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 9298276019115222040654) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 82472499068936) (lf 2105593) (lf 2105593))) (node (node (lf 10773132750418941878306) (lf 918829986596020270) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9445588753034933305504) (lf 8043681222930297585694) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577798375) (lf 1157509776025010188) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 6125012664882062114830) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 141841429446666) (lf 3162407) (lf 90169483231246) (lf 141841429446666)) (node (lf 95119098552453) (lf 1080959575597105187) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758963845) (lf 8043708244528061857822) (lf 13758963845) (lf 13758963845)) (node (lf 15503777959) (lf 909815644810723340) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474236461066) (lf 3375457) (lf 6125057707475405668378) (lf 9887797112474236461066)) (node (lf 1417261) (lf 1117010363385823267) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9372080991117006307372) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846348531) (lf 1157533965952270358) (lf 16846348531) (lf 16846348531))) (node (node (lf 29139004497941) (lf 684626310546522128) (lf 9224281872839343685702) (lf 29139004497941)) (node (lf 11363716799950966136868) (lf 6641530511643681980440) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12617996333166656798742) (lf 9298086856935755857978) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 9445854497302812360888) (lf 13288874054) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407060603027) (lf 954848888546943004) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548349) (lf 7896026204447548293148) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 9298239993616737894484) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 9002704737087451774984) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 134149948997646) (lf 11208351879)) (node (lf 100617059377319) (lf 1080963973643681827) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 8043564134837543878696) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 725164211931660302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046286980976582788) (lf 3309929) (lf 9076689881661633511450) (lf 7527046286980976582788)) (node (lf 3154436111) (lf 1144046255204073539) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9298086850338686091310) (lf 6375989319) (lf 6375989319)) (node (lf 136905641205941) (lf 747686059164614682) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252047979033116695) (lf 900799095143686160) (lf 1126010965705195594) (lf 1252047979033116695)) (node (lf 12416639143) (lf 6862945483724127797272) (lf 12416639143) (lf 12416639143)) (node (lf 8120901719) (lf 9371864833728054919240) (lf 8120901719) (lf 8120901719)) (node (lf 13946297033705294348346) (lf 1157552661139882058) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237020685) (lf 783713201077731358) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058205) (lf 8043744272225569259548) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 9372063002007264231514) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 135249057988616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 13556596756) (lf 92919001325703)) (node (lf 57727112241161) (lf 981894675969933379) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 7600959370658021179432) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930667) (lf 1098966829294845966) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938911367) (lf 3482023) (lf 9002758795676143108132) (lf 96217938911367)) (node (lf 7583703085) (lf 6862891436130552741904) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 8043744285419708792884) (lf 5436465229) (lf 5436465229)) (node (lf 1684412239320891446) (lf 891802896977936420) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7896026202252887867526) (lf 1143993478645309456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 8855401009271242670104) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 9372081006510169096264) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 1099005863232700520) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696838159) (lf 1134993975838007326) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 6862963501421172195358) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 141296371138568) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 6051225687487578062860) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793767399556) (lf 3293515) (lf 9224110709665224228886) (lf 7379454317793767399556)) (node (lf 128104984289445) (lf 981897974504865827) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012041) (lf 8855419032465845207080) (lf 15638012041) (lf 15638012041)) (node (lf 1648386740367212590) (lf 1318932) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 82209907356971112272592904) (lf 3187075) (lf 9076897052742051069988) (lf 82209907356971112272592904)) (node (lf 16308953269) (lf 7379472327789397770256) (lf 16308953269) (lf 16308953269)) (node (lf 16174948553) (lf 9371900852629469298742) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957968232630) (lf 909818394999078950) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 972878685320454280) (lf 1134990677303123992) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622809) (lf 9371657643955939688476) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 8855401038958056620110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061709118619838) (lf 5239505895649074839560) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 270367) (lf 900814488306475052) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 7379535385880762466334) (lf 2105535) (lf 2105535)) (node (lf 194620672196642) (lf 141296371859464) (lf 194620672196642) (lf 194620672196642)) (node (lf 3195163) (lf 135249326424076) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 9798992004) (lf 3309863) (lf 9224110705267177717774) (lf 9798992004)) (node (lf 99517413499013) (lf 1144009971319816227) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674957) (lf 9371909846634584522782) (lf 15369674957) (lf 15369674957)) (node (lf 66528037642281) (lf 1157552656979132428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 3490145) (lf 9002749782979330211866) (lf 95117487743109)) (node (lf 11068532865974057410572) (lf 1144031961552699427) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027432139) (lf 8043618181331607306286) (lf 14027432139) (lf 14027432139)) (node (lf 68727597867093) (lf 17248206870) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243022086335823893) (lf 711647908310794256) (lf 135253218738246) (lf 1243022086335823893)) (node (lf 12685058213) (lf 9371648634557661675544) (lf 12685058213) (lf 12685058213)) (node (lf 135804653068487) (lf 9150548933142830039098) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 1157552660871446598) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 981870486713819164) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107771) (lf 7822257242551085383708) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 9150566962934502342742) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 90169080578056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 9224470993237368012814) (lf 13356032135)) (node (lf 100617059360903) (lf 1135007169977540662) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 9371729708147047514152) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 747686058359308302) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43432789811215) (lf 3244397) (lf 9224281848650087874586) (lf 43432789811215)) (node (lf 11879702671) (lf 1144050653250650179) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 9371909855430677545006) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513108) (lf 10805788698) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 87421443301511) (lf 954842291477176336) (lf 135255500439656) (lf 87421443301511)) (node (lf 12819292327) (lf 8855193843688383250456) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 9371873840927309676616) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 1157562556744679498) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 846764701413228684) (lf 837756396606275614) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091037) (lf 9150566931048665137180) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 9372081028500401651824) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 6124958620587021942796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325701) (lf 3547567) (lf 16509747220) (lf 92919001325701)) (node (lf 89464347790445215167578120) (lf 1144024264971190339) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135754527527676485877768) (lf 8855355982071061905448) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 1125988427059118094) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 3228023) (lf 9224263839749136498724) (lf 783713206245908614)) (node (lf 11879702701) (lf 8855139796094808195088) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 9298239976024551850036) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 11006910500) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13745439023113) (lf 711652306357305368) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 52232909840411) (lf 9371900864724097204300) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609606975708) (lf 1126027460996972648) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664234464075638292494) (lf 783718698635870248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 738678858701897736) (lf 1826977) (lf 1826977)) (node (lf 3293461) (lf 6125057699778824273932) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1812062219) (lf 3490127) (lf 108861718052886) (lf 1812062219)) (node (lf 6789194545579406164104) (lf 1135020364117164067) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50033081278475) (lf 9298239969427482083368) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 10805411860) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 3309947) (lf 111061815083046) (lf 79724190736521)) (node (lf 12550856851) (lf 9371765723749927010320) (lf 12550856851) (lf 12550856851)) (node (lf 1531287651155116117) (lf 9371909859828724056118) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 2039929) (lf 1157552658723962918) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 711654507528044572) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548475) (lf 9297915703657241051164) (lf 1548475) (lf 1548475)) (node (lf 6241869901) (lf 8855419053356566134862) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 6051171642093026263048) (lf 2105473) (lf 2105473))) (node (node (lf 1319071) (lf 1080958476085461027) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 7896044219945569435678) (lf 2105533) (lf 2105533)) (node (lf 16242229476) (lf 1125988426656464904) (lf 16242229476) (lf 16242229476)) (node (lf 3391773) (lf 738668406630416398) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074117765) (lf 3424553) (lf 108861181181966) (lf 11074117765)) (node (lf 1026915284316102788) (lf 1116991671687872547) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 116561924391044) (lf 9371927861033094037534) (lf 116561924391044) (lf 116561924391044)) (node (lf 1621357445551554600) (lf 1157559254048997388) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 95118293049477) (lf 3195235) (lf 8560036932408750424090) (lf 95118293049477)) (node (lf 11879686285) (lf 1117012562409111619) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 8855337970971087274030) (lf 121509793849485) (lf 121509793849485)) (node (lf 1675407239156768852) (lf 141297311383574) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1237015) (lf 783705503086960656) (lf 1126008766681940038) (lf 1237015)) (node (lf 1098981675520925860) (lf 7379409281792660979736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962077846) (lf 9150566947541339553850) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727732002907) (lf 1107994370789785670) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983818403986) (lf 1116978477548462108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094009373) (lf 9150422815860589019164) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 9298239994716249522262) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 9076545756577952743432) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 738675003700232212) (lf 40133852274697)) (node (lf 1035927981531660455) (lf 963872580610506787) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127007486173319) (lf 7896026211044618059816) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579047833768) (lf 1157533965415399438) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961593097067841052682) (lf 3211631) (lf 135250265948186) (lf 9961593097067841052682)) (node (lf 855780697969049742) (lf 5829855753602429288464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 9372026949020989390894) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298262528114529304756) (lf 88521021685786) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118207768879239) (lf 981863889644052496) (lf 16778215532) (lf 118207768879239)) (node (lf 16577388711) (lf 7896026202248525037592) (lf 16577388711) (lf 16577388711)) (node (lf 14564384969) (lf 9150548940839411433544) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048782010) (lf 2105452) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 990895282853224588) (lf 963857187447529502) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341883) (lf 9372026939125384740892) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 141302814277665) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 8559928838321111941132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 1126034055449444372) (lf 110511187435657)) (node (lf 101716168335525) (lf 1135019264605519907) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 8043708250025619996712) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749316948012) (lf 88521021014036) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354310790) (lf 3342711) (lf 11006738468) (lf 927837191354310790)) (node (lf 11879686313) (lf 6862900443329807499280) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 7896107283534492270646) (lf 7583965201) (lf 7583965201)) (node (lf 140204310421719) (lf 141298250907684) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84628054252200188107210772) (lf 900803493190197272) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639145) (lf 6862900449926877265948) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 9150566957436944203852) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 135250735710316) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 87421577519247) (lf 981877083783626787) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 8855247890182446678046) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 1157533965012746248) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 108861046964236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 15944059559947) (lf 3424599) (lf 127553416003606) (lf 15944059559947)) (node (lf 8560118009301034123400) (lf 981901273039798307) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99740291233317385788735498) (lf 9372080988917983051816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279994892218925104) (lf 141303753916436) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6493974569610265067656) (lf 3473789) (lf 135251071254566) (lf 6493974569610265067656)) (node (lf 102266796671122) (lf 9150485859658302554128) (lf 102266796671122) (lf 102266796671122)) (node (lf 16443482325) (lf 9372062982216054931510) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445145505848) (lf 1157559255793827878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404224882845128286218) (lf 810733699330375708) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564859) (lf 8043555121041219354652) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 9150666037728258162766) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 9224011622776840503304) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 1135001672419401772) (lf 303139) (lf 303139)) (node (lf 1450145) (lf 9297996769550045495326) (lf 1450145) (lf 1450145)) (node (lf 2007269) (lf 725162012774154252) (lf 2007269) (lf 2007269)) (node (lf 3408159) (lf 6051207674188580175886) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 10134560903) (lf 3391789) (lf 909805197302775822) (lf 10134560903)) (node (lf 30239724216359) (lf 900819985864613942) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8855211866882985787432) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 88520215658510) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774704907479523460) (lf 3342691) (lf 9224119719063502241818) (lf 774704907479523460)) (node (lf 846773498580074636) (lf 1117024657037197379) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 7896134300734210031662) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 1125988427595989014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447049751) (lf 819734301515366416) (lf 134153975529546) (lf 47832447049751)) (node (lf 11437260579666835849238) (lf 9371657641756916432920) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1108007568553853078) (lf 9298239979323086733370) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827243630651) (lf 13556596769) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 33537051025429) (lf 1144000075715338268) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107373) (lf 8043681221830785957916) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 111059801817096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989886728896521) (lf 3506491) (lf 1107975676205760532) (lf 1188989886728896521)) (node (lf 1384489) (lf 1135009369000722467) (lf 1384489) (lf 1384489)) (node (lf 1035941177416278150) (lf 7379535391378320605224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742795) (lf 17248141326) (lf 7315742795) (lf 7315742795))) (node (node (lf 96216999387271) (lf 3342703) (lf 1098962979259252762) (lf 96216999387271)) (node (lf 3288719377) (lf 8043465042451602014224) (lf 3288719377) (lf 3288719377)) (node (lf 936862535504150670) (lf 9371765743541136310324) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69827109511223) (lf 1157560354500165658) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985488007) (lf 1116971880478433296) (lf 1126035154961088620) (lf 100615985488007)) (node (lf 1515577) (lf 8043618169236979400728) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 9298239987019668127816) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 16778535034) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915351) (lf 1080950779504255006) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 6862945487022662680606) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 1157502079175065608) (lf 761945) (lf 761945)) (node (lf 3326223) (lf 9395404812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7379382255801213173892) (lf 3539273) (lf 90170020102166) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 954876376337989667) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 8855392010868080934952) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523751471) (lf 141298384551956) (lf 8523751471) (lf 8523751471))) (node (node (lf 44531361898509) (lf 3449251) (lf 9003056033251550101540) (lf 44531361898509)) (node (lf 16174686377) (lf 6420223621556246741008) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9371864823832450269238) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 1125990077601628196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 828750302635278472) (lf 981868287690825752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 8043492070646436053020) (lf 12416622745) (lf 12416622745)) (node (lf 138003407790235) (lf 9298276018015710412876) (lf 138003407790235) (lf 138003407790235)) (node (lf 8523800671) (lf 1157560360539963508) (lf 8523800671) (lf 8523800671))) (node (node (lf 8191210140627843104918) (lf 1134999473396146216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564861) (lf 8043600158137004769310) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 17248092168) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 9076707888363561631756) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3440987) (lf 137449020801046) (lf 42333143965709)) (node (lf 12483674284) (lf 1144030862041055267) (lf 12483674284) (lf 12483674284)) (node (lf 14631403723) (lf 9371864818334892130348) (lf 14631403723) (lf 14631403723)) (node (lf 1153054011328954544) (lf 738672810918182934) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 9076897053841562697766) (lf 7674638256168252833928)) (node (lf 133053390700690) (lf 9298275985030361579536) (lf 133053390700690) (lf 133053390700690)) (node (lf 52232641372183) (lf 9150485882748046737466) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 1157562554328760358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426501148682) (lf 900805692213452828) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1532059) (lf 6862999529118679597084) (lf 1532059) (lf 1532059)) (node (lf 14832853205) (lf 9372062995410194464846) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 7305604282303086018568) (lf 2105585) (lf 2105585))) (node (node (lf 1315075283132653602) (lf 927837185984806947) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 581699) (lf 9150485867354883948574) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 738678858970333196) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 84671925010446) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1106053) (lf 3211559) (lf 738668411462385678) (lf 1106053)) (node (lf 125905692598437) (lf 1080959575597277230) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369674953) (lf 8043735266125826129950) (lf 15369674953) (lf 15369674953)) (node (lf 1108013067185733798) (lf 10805673996) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9887797121270329483274) (lf 3408225) (lf 7305649328194964455450) (lf 9887797121270329483274)) (node (lf 59927477723173) (lf 1117010363385823299) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 7600869301964008489006) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023667) (lf 909815645481811990) (lf 2023667) (lf 2023667))) (node (node (lf 46731190542357) (lf 684626312694005776) (lf 127556637229126) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 6862891440528599253016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248573974) (lf 9371873833230728282170) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812229816) (lf 13288611910) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073885339) (lf 954848888547205148) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124085) (lf 8043600157037493141532) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 9372026969911710318676) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 9076491713382424199176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 135249460641806) (lf 13355835527)) (node (lf 96218610196615) (lf 1080963973643788342) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 8855220874082240544808) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 1157509776159227918) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3342697) (lf 9224263834251578359834) (lf 1171471)) (node (lf 4228243471) (lf 1135043453861691427) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 9371873826633658515502) (lf 5302181903) (lf 5302181903)) (node (lf 136905641074869) (lf 891801247240732698) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421443301523) (lf 918813493921603600) (lf 9224480033421971603530) (lf 87421443301523)) (node (lf 12416639127) (lf 7379454317788934766616) (lf 12416639127) (lf 12416639127)) (node (lf 5973401625) (lf 8855365006862502707272) (lf 5973401625) (lf 5973401625)) (node (lf 13946306040904549089338) (lf 141300801044554) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 85837127663781805736280084) (lf 810734798842003486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 9298122869240100470812) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 9372081016405773746266) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 137448081276936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261111943) (lf 3473729) (lf 15570108436) (lf 110512261111943)) (node (lf 57727112224777) (lf 1080973869248479299) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 7896107275837910876200) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 1157559254183215118) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 113810124955783) (lf 3277173) (lf 9076545771971115532324) (lf 113810124955783)) (node (lf 3288670225) (lf 7379400270195359711248) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 9371909858729212428340) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537855774774) (lf 909817295487451172) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7896026205551489900678) (lf 1143993478645571600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639465) (lf 9371909843336049639448) (lf 3825639465) (lf 3825639465)) (node (lf 9150562459341049888920) (lf 9298086866831360507980) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792886373586534460) (lf 1157559260223012968) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882882575) (lf 1144001175226703902) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 8043555122140730982430) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 725162012505718792) (lf 1827033) (lf 1827033)) (node (lf 3522833) (lf 7305604284502109274124) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3342667) (lf 91269531746326) (lf 1006739467)) (node (lf 101716168319113) (lf 1080977167783411747) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 9150566937645734903848) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648379043382935598) (lf 2105364) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 9224480012531250675748) (lf 82209907429036952849072140)) (node (lf 12550840467) (lf 7379481334988652527632) (lf 12550840467) (lf 12550840467)) (node (lf 14027399313) (lf 8043744286519220420662) (lf 14027399313) (lf 14027399313)) (node (lf 9150697582724241866934) (lf 11141390374) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 1143997876691820568) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 9150548944137946316878) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445881521099733975230) (lf 5682227753418909384712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270365) (lf 918828887084204067) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 7527109338470707314718) (lf 1548473) (lf 1548473)) (node (lf 1892581) (lf 1157559253780561928) (lf 1892581) (lf 1892581)) (node (lf 3244315) (lf 137448349712396) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 9463472261) (lf 3326247) (lf 91268994875406) (lf 9463472261)) (node (lf 125906229502117) (lf 1144009971319988270) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295867525) (lf 8855419026968287068190) (lf 14295867525) (lf 14295867525)) (node (lf 62129453998121) (lf 88520082161676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293082253) (lf 3514795) (lf 9076536759274302636058) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 1080983764853276707) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082829) (lf 9297996778346138517550) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867061) (lf 1044923634303172630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039678521868309) (lf 756683904920084496) (lf 137452242026566) (lf 1243039678521868309)) (node (lf 16443220149) (lf 6198817661073102192664) (lf 16443220149) (lf 16443220149)) (node (lf 122609976533143) (lf 9298122885732774887482) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979499) (lf 108862456561734) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 837756402579759250) (lf 981870486714081308) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094074925) (lf 7896044218846057807900) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 9298140915524447191126) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 9076536749378697986056) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 738672804676943892) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 1144014369366392867) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 7379508369780556333096) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063144) (lf 747675612126429198) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863553039) (lf 3260781) (lf 127553684439066) (lf 43433863553039)) (node (lf 12819226791) (lf 1144052852273938467) (lf 12819226791) (lf 12819226791)) (node (lf 114912858267791) (lf 8855419035764380090414) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513076) (lf 17248239642) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100615985504407) (lf 954842291477438480) (lf 137454523727976) (lf 100615985504407)) (node (lf 12819292311) (lf 7379481339386699038744) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 9298113886230101524552) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513306) (lf 15570575464) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 990879889489084556) (lf 900806791724818462) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341815) (lf 9298140883638609985564) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 9372081032898448162936) (lf 14967038111) (lf 14967038111)) (node (lf 3260685) (lf 7305550241306580729868) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187370117) (lf 3211591) (lf 16778215444) (lf 110511187370117)) (node (lf 89464347826477860678582280) (lf 981896874993221667) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12101532535098593320968) (lf 9298077839840896450600) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68726792233005) (lf 1157562552718147598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 3252619) (lf 111061680865316) (lf 927828394321764486)) (node (lf 11879702697) (lf 9371648630159615164432) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 9372026952319524274228) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 1044925284308811812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 31337759301641) (lf 756688304778575896) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639529) (lf 6346391615862070296604) (lf 8120639529) (lf 8120639529)) (node (lf 67626072629275) (lf 9298122895628379537484) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975676) (lf 1157562558757945448) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614550798358) (lf 819747495654899752) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 8043564129339985739806) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 747686057956655112) (lf 1810649) (lf 1810649)) (node (lf 3211543) (lf 90169349013516) (lf 3211543) (lf 3211543)))) (node (node (node (lf 5033287691) (lf 3391829) (lf 8560181045397803286550) (lf 5033287691)) (node (lf 8560118009301034123428) (lf 1135020364117164099) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291233317385855918146) (lf 9372026945722454507560) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584194665) (lf 17247862804) (lf 7584194665) (lf 7584194665))) (node (node (lf 97316511015053) (lf 3375485) (lf 127554489745446) (lf 97316511015053)) (node (lf 16308986039) (lf 8043618164838932889616) (lf 16308986039) (lf 16308986039)) (node (lf 12544308438262711230484) (lf 9371927874227233570870) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440393833) (lf 91270270517286) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029725442059) (lf 756690503801831452) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845873339) (lf 9371702679952213475356) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 9150566958536455831630) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 78074452492296) (lf 1056895) (lf 1056895))) (node (node (lf 1319069) (lf 1080958476085649452) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 8043618172535514284062) (lf 1515697) (lf 1515697)) (node (lf 16443580645) (lf 725157614727577612) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 747675606019375118) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1155205) (lf 3457321) (lf 9224263827654508593166) (lf 1155205)) (node (lf 1026919682362613892) (lf 1116991671687995444) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125358017413252) (lf 9298239963929923944478) (lf 125358017413252) (lf 125358017413252)) (node (lf 1621361843598065704) (lf 1107974028415385612) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112710479093893) (lf 3228003) (lf 747682207786909722) (lf 112710479093893)) (node (lf 12684992677) (lf 1135026961187029027) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 9150485876150976970798) (lf 14027432077) (lf 14027432077)) (node (lf 1675407239156768820) (lf 1098966829831716886) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 30238650343447) (lf 783705504496336912) (lf 9224471024023693590598) (lf 30238650343447)) (node (lf 1499191) (lf 7895918115857467949080) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101206) (lf 9298140900131284402234) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727732002875) (lf 1157560357452955718) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952621714) (lf 1134992876326117404) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389107757) (lf 9297996768450533867548) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 9372026971011221946454) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 7453376393276635529224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3473719) (lf 10334978068) (lf 40134926016521)) (node (lf 1035923583082487942) (lf 981886979388424227) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044231) (lf 8855256902879259574312) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052578913616040) (lf 909815644944941070) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961593105863934074890) (lf 3244399) (lf 137449289236506) (lf 9961593105863934074890)) (node (lf 1450033) (lf 6420151563962208682000) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 9298276001523035996206) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298276040562678857908) (lf 141297579819034) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782161559) (lf 981863889644314640) (lf 135256305746036) (lf 118209782161559)) (node (lf 16577388695) (lf 8855256894083166552088) (lf 16577388695) (lf 16577388695)) (node (lf 16711885015) (lf 9298122893429356281928) (lf 16711885015) (lf 16711885015)) (node (lf 1144052310303523002) (lf 17248977012) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1302559) (lf 963857187447791646) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 9372062967922403770396) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 17247862817) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 639588120148426764) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 1126035154961088532) (lf 110512261177481)) (node (lf 92919941079177) (lf 1135019264605519939) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 8855364989270316662824) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845393964) (lf 90170758299668) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1187857) (lf 3375481) (lf 134151425392676) (lf 1187857)) (node (lf 11879686289) (lf 7600770206279531741200) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 8855337975369133785142) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 1098968479837356068) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84628054252200188107210760) (lf 954846689523949592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 7379409283991684235292) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 9150666036628746534988) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 137449758998636) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 1080956277062393896) (lf 122606218076303) (lf 122606218076303)) (node (lf 516153) (lf 6863008537417445982238) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 909815644542287880) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 8560181039900245147660) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42332338626571) (lf 3473751) (lf 10067214358) (lf 42332338626571)) (node (lf 8560118009301034107016) (lf 1080980466318344259) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 9371765739143089799212) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663492304) (lf 137449758998548) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 137450094542886) (lf 7674566190327676371080)) (node (lf 133053390700724) (lf 9371864802941729341456) (lf 133053390700724) (lf 133053390700724)) (node (lf 134155184308437) (lf 9372080996614564446262) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955257345633878072) (lf 1107976778603741222) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404368998033204142090) (lf 819740898585133084) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16845889723) (lf 8855211860285916020764) (lf 16845889723) (lf 16845889723)) (node (lf 8389369933) (lf 9298239990318203011150) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 9126969352) (lf 2105599) (lf 2105599))) (node (node (lf 319523) (lf 1144008871808360492) (lf 319523) (lf 319523)) (node (lf 2105521) (lf 9371783745845017919518) (lf 2105521) (lf 2105521)) (node (lf 16443547813) (lf 1157507577001721868) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 82472901722126) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11208302727) (lf 3457325) (lf 9224281842053018107918) (lf 11208302727)) (node (lf 1324083581899038754) (lf 927841584031490102) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468216364308684866) (lf 7379481348182792060968) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108608430249) (lf 141296773791758) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918820095555379332) (lf 3178857) (lf 108861986488346) (lf 918820095555379332)) (node (lf 1433647) (lf 1135039055815114787) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8043708253324154880046) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028069) (lf 1157562553255018518) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1252030385236410391) (lf 837748699420712976) (lf 135253487173706) (lf 1252030385236410391)) (node (lf 11437512784544570728486) (lf 6420223625954293252120) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1777753) (lf 9372026955618059157562) (lf 1777753) (lf 1777753)) (node (lf 69827243499579) (lf 13557309514) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069845) (lf 756691601501478942) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 9371864809538799108124) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 9150666044325327929434) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 127552476479496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989886728962057) (lf 3350935) (lf 11140382740) (lf 1188989886728962057)) (node (lf 22542605918217) (lf 1144016568389681187) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 8043618178033072422952) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1007723) (lf 1157552657113350158) (lf 1007723) (lf 1007723))) (node (node (lf 113809185431687) (lf 3408241) (lf 1125984577426128922) (lf 113809185431687)) (node (lf 7583703087) (lf 5829873768000938803216) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728590) (lf 8043618184630142189620) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528440148023) (lf 1125988427864424474) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6715326495144419672198) (lf 1116971880478695440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 7896107267041817853976) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 9372026963314640552008) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 17249026170) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696870927) (lf 1116979577059827742) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 7379454321087469649950) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 725157614459142152) (lf 1056857) (lf 1056857)) (node (lf 3408145) (lf 1125976880844013580) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 738672809508896790) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 954876376337989699) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638077641) (lf 8855401018067335692328) (lf 15638077641) (lf 15638077641)) (node (lf 7583948847) (lf 108862456250388) (lf 7583948847) (lf 7583948847))) (node (node (lf 26939175854089) (lf 3473785) (lf 1098968476817391652) (lf 26939175854089)) (node (lf 16174686353) (lf 6862945479326081286160) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 7896134305132256542774) (lf 14027432137) (lf 14027432137)) (node (lf 135805189939383) (lf 1157562554194542628) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972865490711134344) (lf 1080947480969371672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622837) (lf 8855148809891132719132) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051466) (lf 9372062994310682837068) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186634616894) (lf 1157562559563251828) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104910) (lf 1144006672784883747) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 8855256897381701435422) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 1044923633363648520) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 127552744914956) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3490139) (lf 9076843001849941131286) (lf 42334217707533)) (node (lf 1425580) (lf 981902372551442467) (lf 1425580) (lf 1425580)) (node (lf 14631420107) (lf 9371873825534146887724) (lf 14631420107) (lf 14631420107)) (node (lf 16577896691) (lf 1157515274254319638) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403111059) (lf 3441023) (lf 9224471006431507546150) (lf 10403111059)) (node (lf 1482805) (lf 9372080975723843518480) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 9371864826031473524794) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641238745) (lf 909835987185123398) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87421711769747) (lf 918820090991370268) (lf 87421711769747) (lf 87421711769747)) (node (lf 2056379) (lf 8043591149838238384156) (lf 2056379) (lf 2056379)) (node (lf 14832853197) (lf 9372081009808703979598) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 84671522357256) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681179164706) (lf 963865983540641827) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 614467) (lf 9298077834343338311710) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1157515273583230988) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 6125057700878335901710) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a43bc8cf700e603ac3df87c10f861e4c3ca87970fda20743ed88471116055c0e48b89013631dc32583970519072608a87790eee33dc3b685cb07f20f942bd83990b8606a41ed81c902ce07745f15277a4ce49ec93b5279a4fa1c840b052678eee1dec67a85d907f20fcc1a8928124cd49de3bb877b19ea3394294877919ee1a343be8cf324f2192466e864b18ee1db41fb83ed0dee236c3ca87c1250637849328de715da17bc16586b70d5a49dc2f5829d040618ba941c7770ef633d467285290ef233dc346876d0dee237c3cb881711b61e543e0877d19e649e43248cdd0c9631dc1fb83ed24fe49dc14e840308ca07e47a382510d6e080c61d527780e6024c57681eb24ed4a061a783511876016459d527f85920b2c61d805715d949f62ec83f907e6059293dc7770efa33cc3bc8cf70802337432492799bca11947a1527789aa03aa93ac54f1e4549ce1c98746a4e32e2404d81b4a4df0e642bd86f70e8e49b646c926b91e623c2934d26515da00cc933c165167549962ee83f907ee024c07e44ef89de482c46c52638ef21ddc67b877b19ea33943468eb8a4c3080c18a47e18f361f8273ace750dde39aa92fc8e511253ae63bb83ed0ba60fe40da8b891ce2176475c925d1676041c27b8ce4a4bb17641fc83f302c200740b24eb987e60fb475c925d001a006418a92589d7338543bb925b1d722e2292dc5d307f20fb40da4eb98206496c75c525d9d7238543bb85d307da0fe40d98b8924b7066c738525986fa0bd292bc6890702040c17e5255848231ba929c5f7230b1a0c8c24d558efa1dec6aa86491b3d49460ea8190a49f00f4402879f91ca1e7a926d1990445022e04581b4a36f203c8db8420a49700ac220524986020802923c7770b621782922c2d50406488a921c2d5040609b2920c5250ee60d141db86bf07b61bd49098844a47f172c260523d87ca172c0ef41838306003291dc1ef036148e62e1875f11f6221291bc3a503de06140d852198796089490c52358d0217b2919c53b09ed48c626c85a52452486c2f08477245f14ec20d467d8efa139433e522d8b9617341fd522b8efa19f2914c57d0afe106a72cce591cae0fea913c84307b548963378666a437136490d85e0a44709b413b85ff047548861018276a43f1b94006842d0a29487633f86e2a437114c25d46e988520032372c6e50bd61ba290cc33b242f1a1c17d52158f362242909c79511b548461ed828b1086483e479881ca4070ebc901520d83de163404d81b2a41723cc437488d8f3222342e15209885200ba435c5770c9e0a442458821111e21aa47dc8fd11f51f3e47387cea4070e1c19f83db24060c0a903c8f31059481613a802d08cd480e41688f3108548062a087088fcf233c3f351ff8be210621bbc377065a1a2417e51fd8c561c2a8fdc2d50746080c6ffcdff1bfa0fea76ecedd1dbe0fea8fcc1f123ca17641fd51f783560c1c3f7882f91ba20ba8fac6850bd947ce2ff85eca3e30e8c16a83fa82bb07c40ae41d983da07628f7ce5b1cba0fea8f6c58b0ea947ae0f681f1161d47a620185eca3cf07c42a18162a3cb07c40b151e383da0f1c0ec47b78f6e239c43051e18172477e40491dd919e1ee28edc29f23ad476647e8838a3af0dfc14151d58ee215ec1ed81ab1086474e47987eca3a323cc45f51cf919e23a28e6c4550871472e14c809ca39317dc2f651c78d0e17b28e2c5c30a062214439c8fd10e522a647288a8a387466410f4d21912a1792621c80b0fa322e43e84c418efa1de43bb8cbb196a192464d4c3d8ba6172c08185628e4300748d8471d87ee0fb400c8717802e0a7238ac7790eee1c5438b871d0e42369a38dc77d0ef6310c61e860b18811c563bc87770e36346438a8d208e371c6c3878d16a38346cc20f51bf910621528dec01b019d46ee8c58804a35f1df43bd91ae8f231e4440751b9901e108c8dbc79110ad1f960dc817d01721f948dac8e70f6d46ce42a888310191e263c48004a363004c0064cf18efa1dec307861119e146be30786111b25218e46788628eff1dfc00251ad8c721792401c791100546ae34485eca3531de43bb85e92329469e3bc87770d1246528d2c7790eee17ac8ca51a3802e124c20d51a180d2459a8b5c00522d608023e4c8e50f9105ee034819b02f5465e0fb9196a33f0074006519d856a0a0a8cdc4550c5946662f2880711ce22528cbc2a5044546561bf8730a327190431c8f26a323005c006518f821239c28c6c04704e9226644c85e4a31723943fd47a991ca1ea28c4c3ff0c7a45e23c2c8cf0f09461e076801b01a132e63608cb89afb1afc6be51858ef61de418886aea30745d423a5181910621928bfc027001945f676c82411e8d45ee3be877b0eee31cc635865d185145e623988630f0e45de3c28004a2eb45544315173a2ae21828aed15d100d45c62f2889b0f171e343c58004a2df04048b6c023001945ae3fd88e50efd45a60388289090a459e0cd8088a2cb006c006516383ee17928b0c42322bf213c8aec7830f031e04002515b8bca108c8acc89522af239c42751558f0e454e44b85e4990f1dec3bc8c8719461a3c65251519ae619746b6514f8dc2453619b8514a297233c44b514991ce201a8a3c3fd07fe3c028a2c071093e11d28a1c1f7044545063bd87790eee1b9437082e10bce1aba89fc6030dc5) (ReplayFast.packedGroup 6 0x1dec3bb8d5f0ef235843be8d5b0bb2174c1fc83f307da0a9c305860d1a4a314452c8af724fe07ac409820319860e4c0da8b9f251205945a081050cde39ba944c34b006201645a08531020a056418392070fb148162ee85d907ee0fcc0239204a50f00b413a48138eee1dec6af877d1ab60a9c3058d250c1a314452c8af70ef235842e983f907da31f43258e1100f6204a93fc7770ef6357c3be8d5b054e182c692860d18a2296457b87791ac2174c1fc83ed0d1e330c101820918fa18dc4094a598bba0fe41fb805701f90a9e3bb85d307f20fb41538a59102706d45cf42a790261ddc3bd8d5f0ef235842ec85d3054e310634684f71a990a9e943877d0ef61ddc6af8c51069e18d46dc81f9054d204e9438db90eee07e43bd8d5f0efa174c1fc83ed0d1606d45cf8a5918a218d41a782a78eee1de46b083ed0ba60fe40da8b9f073215ec0f385d907e64a2457b82a7006249fa153c77d0eee356c26a82c90ef235843b683f707ca094440988150f261e5447887c1108a1d1c07483db014e0a9c15a8c40a5131df43bb8d5b05921dec6af876d0bba0fe41fb80fd006201541288b41102e14c43cb88df0ded29663bb8a5919864a1c3bc8d610efa356c2ee83f907ee080c104826b18fa03f431b8af69b7317cc3be877b0bfe09643174a598ef61ddc6af87791ac21a3c52c92531ea5296692987770efa356c3bc8d610c8a1dec6af834b07261a3c17f92870be607e452c8a5b0eda0c14416879311b21bdc2968d250032179410b861f112a1e0c42788070ef61ddc6af87791ac21a3c6dc8393250e17cc52c8a5b0efa356c2ee83f907ee18bc316823d04d6096422180fd1dea2bdc10f82210596490421084551e254a1e3bb87791ac23d0c92992859e8e1cec941d1a71e9d224e44985e4a5032bdc93fc03319e949e63bd87771abe1de46b083f307da1a2c34783151985498e3f688f30fb1352664d80af1a9133d60b28b4099e70fcc1f6868b062933be01280fa99cb0fcc1f6831499bb003c14e463783320a14325807b014a384231ac6370bce18d266dc10306fa0bf242dc6f7089e237c35bc8c510b51ac635b85e90d61216642c88dd118131de00c801304ed30ee1fb83f304de09d40089164971307e418a41c983923394576c5d90ba613da45fc26b042907263bb877d19e61dec67a81c919b6182c29684d10ef233dc3b685d90ba60fe41f9868b187617bc31685eb0d5e2bb463b82c50c960e5c33a88bf11821e4c3ca88f111b61d1c37b857b0ade0d445c48cef167648dc93c4aed987617bc3bd87790efa072431685eb0d5e17fc31b868b0eee0fdc1f983ed2486080c018829d001e2bb493e8b3a95db01cc3bb877d19e61dec67a81c919b6182c29684d10eda0d4437b88db0f2a33740f487c11712023c57682cb01d5337603987770efa33cc3bd8cf50392336c305852d0ef233dc3b6926f24c61924576809319b949f62ec83f907e6058492e927b8202003261dc7770efa33cc3bc8cf70ef633d40e48cdb0c163d0c3248cdd0c9631dc345852d0bb20fe41f98c3b00e6024c04d8aed1712498c1a88b3b02ca499e0b08eb982021c8261dc7770efa33cc3bd8cf50392336c3058e6b0ef233dc7a1864b18ee17642e983f907ee0fcc1f6829d1c1a06d45c4819b1d6630ec59d816502c232f607f8720987707e43bb877d19e61dec67a81c919b6182c296876d06a2041437b8cbd11be080c3cb8c3b102e0b2401c825099cb1ddc3be8cf30ef633d40e48cdb0c161de467b8ce50d1a49a400b871d1d7231dc933864b1e8549a620c91ff0bea3d1a933c77d0ef61de42f786ad0bd618b20e4c7770efa33cc3bc8cf7039233743248f3489170a6405041c988021ddc3be8cf3091630ec0e480310ef233dc2ec83f907e6499c325926918ed49c6015800ca4cf1de43bb8cf70ef633d4672868d0efa33cc2458c3b0c1a3d0c7a985ef24e1122e0e480310eee17742ec85d307f20fdc1f983ed0916499c304846704ea1004202802d19ca39bc0b28b3b020e05345c48e95036249de07f800ca4cf122c9338f531e86188c20092718ef61de434186aca4cf1ddc3bd8cf50ef233dc346840119c9498e3bc877719ee0e642bd877d19e6135416581eb0ef633d43b683f90dee236446d87930f2a1fb43e088890352039c2e181670382029c91e8be289171ddc3be8cf30ef233dc3258c7724ce0724018877b19ea1db42ec85d307f20fcc1f6840119ca1a3429485730916182437b88d90f2621bc27881651676041c938448b8ef21ddc67b840119ca1dec67a868d08061df467981c90062192c63b83f707e609dc10186b70cde3d1a0e4c7770ef633d43be8cf30ef233dc1fb83f324ee18243068c3b0392379413b864b0c9217e463b8cdd0406100465e86b70d1e379a0e4c7770efa33cc3bd8cf524ee183461d877919ee49fc02c805716762bb40f484d5039233742bb864924c601cc07587bf0f2621a424552638eee1df4679877919ee1924708807d24f907263bb877d19e61dec67a92770c1a30ec02b8aed00b22cec940927f03921004201927b24c631dc03d927da4b62e22931c7770efa33cc3bd8cf50c1a30ec3bc83f707da0a7493182030d6d49ee3bc877719ee1dec67a8ce50d1a1df467983f707da384470a864b0d6e31dc146c203053907263bb877d19e613543bd8cf50a62)) (q (ReplayFast.packedGroup 6 0x182c63e4c4b8efa1ddc6258d3e9abf0fdc1f992209a4b18346924d5b8fb623744444d518f2e1f0a096c5d90b960fe41f983e5025a479400d81e09a931fcc0e84cef91fa1fca661c5f70d5d2bde1fb83ed013e0a72148c77d0ef21ddc1488af71b59326e07e8afa98fb18446374c518bee085a625c60d1895300601b8de096972d2c35f8b46973f1afc6cb4b418ef61de43bb8daf0d7e367257bc64d1909296605e80bf118732ec32f8d7e85231df43bb82908e830fdc1f983ed07ca007c01491f8854f1df43bd86350eee36ac5a48c6f1a7e184401c8de0852319243278c82826704cc677868b0c6e01cc153860905221dec3bb8d5f0efa356c3b685dd0b960fdc1f98a5924ba2d040f485310dee236c3ca87c10e82230c57b82cb09aa03ac0738031014e09b40168227098235223a0ca59054e33bc2f7877d0ef20fdc3bd83f307ca18bc2f585ff0bf61abc3a0833b05c2008c8ce474187da33bc3bd82a70bde1de43be862f0bd61ddc6ad8c510592357c304868b02661db452c925d168214c437b88db0f2a21140f4800b1ac21d043258c7d0ba60fe40e482fd04f20df464d81b1076e2e7c1cc83da94b30a9c67785ef0eee1df43bc8a590ef6357c2ec85cb07f20f940068cc30c5e17ac2fe85fb0d5e0b8c93e8103020207245a081dd0a2a30046a881170d7e3a6a661ca5905221ddc3be8d5b0ef235843a0864b18fa00341538cef0bde0fb41fb86370ef617742e983f907e61a0c08186af03620b8c04f841708ca03ec13682b1248904ce3bb8a590ef6357c1a7834b068a314466181c902663536171800c99df0a443bb87791ac229643bd8d5f0bb2174c1f983ed062a49f427b8cc316823534347918e918717741fc83f707e60104677826c905b1bdc41688f311b104ce3bd87771abe17641f98351068a2d040e48045026647923a0c29114b20a9c3a092791ea617bc460c465082d1d063a08a5924f637943bb83f707e60fb41f28e9523f22d040a68e6e8e8336c44608029004a1d02460cde505223b543bb83f707e645623a0c2a70c121df43bb8d5b0bba0fdc1fc80fb15ee0b2c3b684d50cea230c3cb888b108e23043ca88db1c8636dc3bd8d5f0ef235842e583f307da0f9474a91f903c22d04600853106a2071c0e286f70b861d041ed4db194b21ddc2ec85cb07f20f94010801d00363a540f08c0124fa2d0408c85151aa118de52c82910efa1ddc6ad87791ac20fb41fb829d18fa36c457b863724b62e7a8acc26d1de208fc6284db187ee29642ee83f901fa03e400d800d0eee496c5cf877d1ab61de46b083ed07ee0a4414e8c7d0c963844737819b02063ada52cc2a705221ddc3bc8d610efa356c3bd85d307f20fdc1f68a591b620a7463e864b1c2237940da8b9f00f62bdc024804b0c6936c652c82a70c120a443bd87771abe1de46b0877d1ab61db42ec83f907e601cc00792791bca36c40b2864b168231f42988351011a1bdc57b88e3059613540758cff8f361f1a52cc01714b133d634185ec94b300c41f983f705221ddc52c8c5104da001c3bc8d610efa356c2ee85d307f20fb414e80fd18fa2bdc3258e1100f603645cf8e4303660ac413d81810199296601887770bba17641fc83f707e6005c07e9280854f0a441fb83ed054e0a7400b877b0eee357c3be8d5b14b231443068e6b19ea0a44768800d24fa2d048ac8e9119fe053400d8de0a2b300740148de1047e3bb267fc7770ef23584148877b1abe1df46ad8a5918a2183467a800d22b23acc1be8cff071a49f45a08531069e1db42e583f907ca0784600927907661bdc1b491d911ad4566148877b0eee357c3be8d5b14b231443068ed10b960fe41f2816723a23bb411f8de1003a006c8ac51d18ef61ddc6af877d1ab62964628860d1d66172c1fc83e5005200948acce9103ba38fc0dc8c009a4b00cc6f04cf580121dec3bb8d5f0efa356c52c8c510c1a0a4415383ed07ee0a742e985cb07f20f94081810124fa39ac0d88eb31d2207745a0809f029a30048ac8de094b30a4415383ed07ee0a743bb877b1abe1df46ad85cb07f20fcc1f2827704de007c007800d14b234943058cf51d66040493e8e9103ba0174600915981da06e471f4cf585220a9c1fb83f304ee09bc00f83ed053a003c620c103001929661f683f705220a74007800d0ba60fe402b809f11eb040c0d842a785221ddc3bd8d5f0ef235843be8d5b07ee0fcc63e864b1e86182c3068d2518a209dc02b805115ee18dc5cf80a124b50a463bb877b1abe1de46b0877d1ab60a9c00a829118a2183447a8c7d042a192c2f98f4291eb0a64153448ba2b21792148c2a700e607e43bb877b1abe1de46b0877d1ab61db42458d250a5a1344305829118fa080c661868f07260d2c37b88d90b6f1e4c416830485230b143258397052219d48e8881c89171ddc2db805709162bda2dbc7770ef6357c3bc8d610bb2174c2db868b1881204e01180fa8b6f0a9c00a807303f21dec3bb8d5f0ef235842ec83f907e6122c57b85b7173e028c2bd83990406330c1a58813020a33d2409c1e723ed16de2ee83f707f203ec05382a700e607e43bb87791ac21df46ad876d0bb2174c1f983ed011e31f4162864b072e36dc6f282911036207c3ce87970fe623d40b28e6f03621d1c5a0814d02ce16dc74a81cd03aa3002245c0d7054e005424542a783f2) (q (ReplayFast.packedGroup 6 0x78460c8e231d0a3a0c1fb83f31d22024413792551cfd02463bb877b0efa36ac8c78b490a6207a403987791b5a1db40fc829919060e5c145828f0586090c1488afb18de04cc02b80911a7e2ed4222857b035207042e141c587ca03941fb82b5038903967418e85231e1df43bb8aa30b3e0a7c072927f030200542f98299042a08f410f88090f0e22dc33286391d29039605380bb0eee1dec3be8dab231e2d241a8853103d201cc5528aa30062003c076815715f6016c02e87db047a110c3ca821f0f822034072878d0992215420f459f8eee1df465a81c50aef029c3bb877b0efa36ac8c78b4906a214c40f48073006203b40ab8afb0fb60af43ca87c101c507160c0829904fd06066e48e830efa1ddc1fb83f304da39fc11f8c6e81771ddc3be918f169206040e28027004602f405f8d7901763a1424f8e8904fe024c23d40bb8eee1df40c0918f1692071405d8c19017e35e42cf80bd196a0ef4013801b004a49fc3048023014e1dec6d583510a6207a403987791b5a1db42e983f907da49e408b86b903921bd446b88d90f3a1e4c3f987ed03a2059c0d88bb50af605ac0d58d1f020a12961708cce838b1ddc3bd877d1b560d44298876d0bba172c1fc83f707ca03ec00e8021003e010c02081e1189618d460c8e911c7e49e40e281b90d723acc37a88d70f3a20e43bc87770efa36b41be8d1f071a0da20c0c7770efa0fdc1f28afb105a0604018801b003a008400f80471a7e134c25286090aee0ad465a45778eee1df42e583e507f2078460c877b1b56463c5a483510a6207a4039876d057a02ac0758e230f8249e43ca86b911b61bd2252c7770efa2bec4168181008e34fc269801f00620fdc1f9826f03f21ddc3be918f169207a403987791b5a0a64641839705860a2c075881d11e61efa0c0c82d0eee1df457d918f169247dc0c08d3f006a12946e08dd50efa1ddc2ee85cb0982129c6bc44a580161df43bd83f707e6008c0128c3b1b9209b493c85f30bf618b20c0c82d03021ddc3be8afb0ef636ac8c78b4906a214c40f487791b5a1db42e983f907e60fb49028609094a029c01180250b7635e426491d1196a031460c859f0aee0f641618c832486333c34781050dee2ed446b81b10f3a059c6a445778eee1dec3be8dab231e2d241a8853103d201cc3b683f307ca039c3e085770f2a0ee43cb51d18eee1dec3be8dab231e2d241a8853103d201cc3b683f307ca0af407387c10aee1e541db879791b6072437a86b9067516ee2528025014e20b490286090eee1df48c78b4915f606043bd8dab06a214c40f480730ef236b43b680c70192306465a83bd057a15dc07380e30b76133c0a6813303a610043f98d870f3a1a3446b86f68aef1ddc3bd877d1b560d4429881e90ef236b43b683f30f821f0c3ca879711b6211c37b83db0d1e0e5c6679243190512963bb877d231e2d2457d882d23ee17748e8923f105a1ddc3be8afb0ef636ac8c78b490a6207a403987791b5a1db46bc928d196a02bc15e8e3501ce129424f87c31c721e5c249888b026615dc2e1528d87ee0f94945c227056947de00580070efa1ddc3bd85cb07f20fdc1f983e50056009c01681e104ea09b460c85fd0be647dc3168d970dd204646bc80ad1c4520b63bb877d15f6002c003918f169207a40398c6f00660b1c41682a725161e543e080eb01c613240538d790dd24742945c2c700661ddc3bd877d1b560d4429881e90eda17742ec87db102a236c0ab81152516119c304824f0dea086c35c9278a517002c003877d0eee172c1fc83e50dd2009c6bc8dc103c202b460c482d8eee1df457d8c6f058e463c5a480330ef636ac1a8853103d201cc2ec85cb07f20f9400d801d0042078460c882d01d61f043ca87db02ae046428a8d96905b1ddc3be85dd0b9613242608d7883031ddc3be8afb030220b426784c909a604cc6bc8d3f000e002c37485dd0b96124c25c41818eee1dec3be8dab231e2d241a8853103d21db41fb83f3057a0b1c1618cb518de320c113818102b237143ef801d00421e6472988e1053249e413786b90c121bd2416c7770efa2bec003877b1b56463c5a483510a6201cc3bc8dad07ee0fcc9448031006a00cc69f8c6f240a1824945826d0302320c050882d0d1a10046c3482d8ef21ddc3be8dad072e07e43bd8dab231e2d241a8853100e61db437b88d90f262074145418180620fcc1fb87770efa00cc637928b04da07e401a8d3f240a18243bd8dab06a214c43bc8dad0eda06049218ccf0d1e20b4183528b8efa1ddc2e583f907ca009401482271c3e078465a80ab183106063bc87770efa36b42e983f907e60fb41cc8393071a2ed46678d1f0362490c0c08025044e306470f80ab19694a260f4815901d64a063ed88dd0f8149fe2ee85d907ee0fcc13a8467054d49e63be87770bb2172c1f983e50a360cec939cd9702360722922c54f1b4547de3be87770bba0fe41fb8433004210b46bc80fb1a7e2bec01a80ad1b8147463bb877d0bba0fdc1fc80fb15f6172c26484cf1af204cc24984baa31f49747a9810122b20032418c8fd106145662ec83f907e6003c0b24f5387f20fcc2ec81609dab238474cc88f0fbd30063078c009c873c3424f8f249bcb00940064db7826e47920d5c399035536c6347927298fb3bd474c83f307ca0cec7ae831b0391312e3be87771896) (ReplayFast.packedGroup 6 0xe642bd877b1b561db46d8874719e6333a093c05501221df43bb83f707da04cc14e8c83052202047084055824e0154027879310de1de43bb877d1b5a15ec3bd8dab0bb20fe41f9812f0802361c346852909e2041c9338b48825f013c3c98055025e17642e98183039b1a2c27b4183809e1e4c09988f10fda1de43bb877d1b5a0e642bd81e70eda174c2e587430e8e1c340e684850306069c0b38e630543158c23e41cd8122072e9298e1483071de43bb877d1b5a04cc1cc804f0f2623c42bd876d0e8e1d0c31d812700aa00445528aa3033601f42428afb008600342f288950f0622d40c1847b093a198a0c1ceab01fe3a22097c0110ef21ddc3be8dad0ef636ac6c3868d0a5204bc437857b09e104be3be8777020e04ba093c0550022049c0c0c5f9083104d61488132825f49f45a44127a4a62bb202ac77d0eee013c3c980dd1b0e1fb409380550eee1df41fc83f30bb205945a48105199e17741fb809101fa2bec69f82a701be080c03d8c82824f1ddc3be85dd07ee0fe404880fd15f61de46d6857b03ce06ac03e8637080234fc3bb877d0bba0fdc1fc809101fa2bec2ec83f302ca371401a8b4881bb1ddc3be886f0ef236b42bd877b1b561a3429484f10efa1ddc2ec83f907e6041c06e40df8eee1df42ee83f707f2024407e8afb0bb20fcc6de803501bb05945a440558eee1df42ee83f707f2024407e8afb009e1e4c43487ed0ef236b41cc857b03ce174c2e58401026601f426781a90912059c8d384691c361594922404f8ef21ddc3be8dad0732079c048877b1b5617741fc83f70fb2236406f8ccf009e2d24298835102ae0554018810701fa361c57d8033006a31bc69f805503f2080c641807b0586100409984cf10d501563b683f707e60fb418a82770d16182437b404f8bb20fe41f9816111b202443bb877b0efa36ac3b685dd07f20fdc09a8d970a4a013c57d80fd025e014c02a8c6f0c6a0d3c7068e6b0dea066c06e404f8eee1dec3be8dab026a365c027834f024e31ba027c7770efa037c66781351b2e1ddc3be876d11b21dec6d585250bb20fe41f983ed02ca49f4008804f062a1a2c37b412787f20fcc2ec816524ba1ddc3bd877d1b56149444387791b5a15ec0f3876d00b2013469f84d30b86167460c8127001904d63bb877d10861de46d6839903ce1dec6d5876d026204ac09b8135183207241a283b907b61ddc3be87f503ce02443bd8dab0bba17641fc83f707e605940c0818315f6014c07c812f0c6a029c7358e0d0336072a0c1c77d0eee0b1c637804d001906063be877700aa016457d82c718dd037e42187f50fb21de43bb877d1b5a0e640f380910ef636ac3b685dd07f20fdc1a580bb169206042dc85250a5a365c69f8f53026204dc60c81c907720f6c0e980a701f22bec06f877d0eee17641f983d9058e036c63781d300b2306409891e481bf1ddc3be877b1b5606042968d3f0a4a365c2dc87d901762d241a588430fea1de46d6839903ce02443b68df7026204dc60c81c907720f6c0e982c701be31bc02c8dbc825f014c02a8c4a81bb221c3fa87790eee1df46d6857b03ce02443bd8dab0eda17741fc83f70d7e07240978c190b3a170c0e680a701ba03e457d41818eee1dec3be8dab06961de46d6868f0eda236437986f70fb202ec5a485d907f20fcc0b28161009e060409581291b2e1afc0e4404f809e01346254181a4ba003205dc34b03ce14c4082815481231de43bb877d1b5a1dec6d58073231e2d240f4853106a2060466780910542024400b87770efa132460c80bb231e2d240f485d307f20fb40d881670306167c0068d1f11de06141d9879d1b461fcc2cb81ce8b3f1de43bb877d1b5a1dec6d58181199e1a3c1c9801701761db40c1800d1a3e06146d1856f0e321d0a048c77d0eee463c5a484c9183204646cb8115012217642e5878d0a2d06063bb877d002e02ec8c78b4901221e34006810105c606042cf81c88f2f39d4738478d8ef61ddc30183350d0e1b8a3c3c8c5102d16ee3bd87772439167e3bb877b0efa36ac2ec85cb1d36145c5cf457791ba1f6a264c0bb23220a8e2e583f907ca040408181dc85432ed42bd81050356498c0aa41c5908a0f6a048c0bb002e49ec3bb877d231e2d2404880bb002e00343bc8dad0ef636ac2e983f907da0604667868f038a39c4082810303622ed20e2d18f01221ddc3be8b490176005c00681810ef61de40e2828f8bea1aba0e2c77d0eee17642e583f307ca19fc19d851724e506063be87770b960fe41f282e3020607240ee81171831039677a8ed9047e379a048c3f707ca071404882b481c717c43164091817602443bb877b0efa36ac8c78b4906a214c40f4807307ee0fcc05380e50062003c076815715f6016c02e87db08ba1e5413787c10532038c1618c8281cb02ec0488181002a0a6400680e50bfa17cc2f6824385d60862072cdc91d061df43bb83f707e63a4413a80e4838b3a0c3bb877b0efa36ac8c78b4906a207a403987791b5a1db465a82a505460a847118577030207e414c8c83072e4842072c24518dd02463bb877b0efa36ac8c78b4906a214c40f487791b5a1db42ec85d3038a00c40ab87df0f32238404886090dee1a2c34684f71b0d02463bb877b0efa36ac8c78b4906a214c40f481c50062055c3ed879511121f643c9881d0fda172c1f283f901ca)))) (q (q (ReplayFast.packedGroup 6 0x24492e8b4d09fe204c3f98d4501fa481457f88179a4a31d227fc7790eee1dec6d78bb9009e13fc3f647f38eee1de4048925d169a001c5dc83f90bba17641fb88131a8a119c3f9802701f6027a409c7770ef249745a6877b1b5e0d44345804f0eda0fe42ee83f70c161fbc7358035029a2bfc4098e908ff3003c00640918eee1de43bd8daf009e02443f6cd450c163cc2048c7770ef21fb46688bb90ef636bc02783f90bba17641f984ff02ca119c5a68091002e1fcc0518d5f0fe11fce3bc8777102d13fe3bc87770ef636bc27f834f06a231d402c8b4c89ff115c018868b0ef21ddc3bd8daf009e1db42ec85cb0fe62d342988f310c1a31d402b8aff059613543fc86f30d72144c6ce84ff1ac2205e2008d89020e399a27fc1e70af201f407587c70f86213446288910fba170c27f81568ff3013c26a82cb0ef21ddc3bd8daf0a62079c46d88e111ba223c3e087df01d6056403e81071ac210046c447f58a2a36723f9c7790eee1dec6d7804f00b21fc663a860d1e611fbe268860b0a5a216a3f6c5f50ef61de417f86830d5d1f6e14280a28fb331040d847bf8dca069a3cec67f0bde1e6e2fd85ec8f33187c2f647958bba172c25f434b809e1de43bb85dd0bb20fdc1f9827708ce31d4148cc011a8904b6096813281230d2c04882910f2717d43bd87790d06040c356840f00190a4614881328f07004c22b841685230a4479a41a78ef21ddc5a081a71b3918de0f483510a62055476a86f68b3f1df43bd85fd0c5d133e22b8060890f1dec3bb8b4a834f046c74d418383aa0ad2048c77b0ef20fdc1f9848724a61a0c25285e70c0a17f435786ad04de0b9c006809103060a4420786368307174c1f683f90366013c3bd8777034e060c7a144c98cde3bc2252c5f50bd9037e06f8bb1173205cc5b240df81be2fdc0b68d18890f0a041a5d25301210a9e7068eb3033639aa146c60505690736259847e839705cc76041a98f361fe20d3ceb71c22066c7374183976e18345b7412f88ae017a06fc17102d63052048c3f707da0a72027c77d0eee174c1fc83ed0122013c0da8bb481bb115c02e404f81221ddc3be85dd07f20fdc1f983ed07ca013c08a80df01fa47e457d8b4901ba04cc03e8dbd029a37ca096c2911c21049e1fb83ed051903762ee809101ba174c24d40df81ba02442ee85d3025e037c0f387790eee1df46d6857b0732049c09681a901220fdc1f680811906494c14e40df8eee1df401880df15da361a097c49b0c6d04b63bb877d0062037c6c385d90ba607343f8879911ee1fb43c988d9110e1ddc3be812f16921de46d6857b07321dec6d5853106a20374048876d0bba174c1fb83ed0de61d1c24d813305220a740e5809101ba1df43bb85d30bba126c09986b90ef636ac0978b490a62013c08a87791b5a15ec0f3876d0bb2172c24385c309fe145c6cb4127809e04543be87770bb2172c1fc83f307ca059c0ee8c1902d605b468f81271b45037e06e804f022a1ddc3be85d30b960fe41f280df02ce077460c816d0ac2368a06fc7770ef61df46d587791b5a013c08a83990af617641fc83f301be14a40f38351020e056493181a681bb04b406e877d0eee060c6d1804f054e04543be87770bb2172c1fc83f307ca004c006801b0042078428a8c191b2e046406f42a78aba30f2096c0dd0efa1ddc0c18da30aba30f402782a71bba1df43bb80dd02ce0d2c6c3812d0ef636ac1fb83e507da0fcc027811523f22d241a885310bba0fe404880fd15f61de46d683990af6079c3b685d90b96053401981a718de1fb43c988d9094a182437b86f50d1e1ae4667851705ca49ca252d205081200321a5c7770ef61df46d583f707ca0fb41f9804f022a47e45a485310ef236b41cc857b03ce1a3408381a70fde1e5443884f0825b1ddc3be83f707ca0fb41f9804f022a47e45a485dd07f2024407e8afb0bb2172c1a5800d054e12940198c6f240a47dc30f8515025a365c08c8c18894b1ddc3be85dd07ee0fe404880fd15f636f403e84010c6d0a9e3bb877d07ee0f941f683f3022a47e45a485dd07f2024407e82a715f50d2e3bb877d07ee0f941f683f3009e04548fc8b490bba0fe404880fd15f61024153cd3f006a37720c1c54901ba06640c181030329060e1be80dc825b172c08a83e507f207843be877b0eee17640968027004a2d2428a86e124f10376027811501221df43bc87770b960fe41f281dd183203746d1816d0b2e37ec0978b49022e07240c18105199e0a9c76082e10e650a9e3bc87770efa36b438c82e11a3d060e3bb877b0efa36ac1a885310ef236b41cc857b03ce02443b685dd07f20fdc0d387ed0f261f6444381590b8600c40708c9a81bb013c08a87770efa17641fc83f301be1ddc3be83e50b96013c08a83f903ba30643bc85d90ba6046408b8d97039203742b185170dae1cc2097c04f022a3d4a093c0dd01bf05845a440dd8eee1df41f285cb009e04541fc81dd18321de46d6877b1b561db42ec85d30a620d4408c81171b2e072428b85630d721c3406e868f094903761cc857b0e8649b4379405586fe158a027c127009e1e4c048877d0eee01546fb812f0e42037406f8d87080234fa097c091020237da02ac12f0eee1df404883ed07ee015414e8c830bba0fe403d828915f639fc75c80fc825f1ddc3be8055009e1e4c47887791b5a) (ReplayFast.packedGroup 6 0x1bbc72541a5869e0942048c12700861de43bb83f90bba17642e983f701222bfc07d801108ae029627b81808123049c05284570ef21ddc1f685d307f2029400881a5036a2ee402780d701221dec6d785d907e6351402e805f0c1605841359277054d0696018804f09aa0b2c0f58127083a1de43bb877b1b5e01cc07587c7109a21740d28d450c1614b422641a588ae049a052c1a5002a0294733429180861de43bb877b1b5e0fdc1f987970f1a09d2052c7790eee01cc1488d4507f20fcc2ec8165169a035c09380910ef636bc02781a708aa029440b42918eee1de41fc83f30bb205945a6877b1b5e113c02741a58eee1de41fc83f30bb205945a681f9024e013c2e983ed036a13345dc8107020a362466885f9034a01ec03e8c851ac2080c2008c750b3e0a420d2c7790eee1dec6d7804f07e60f946de844f0066351463a840123f604b2093c0430ef21ddc1fc85dd0bb2174c1fb83f307da049c07d8aff034a05940da8b4d1772133408384f71b1113366f98dc501b2387a0e3c493013d06963bc8777099a01cc2ee83f707f2049c07d8aff0ef636bc02785d907e605945a68017089e35140d2803318ea02940e341a5824e37040d28dd4889f14c426a82cb03d6182c01a80eb089e1f1c426885c899b024400b81a6838f387c0d28e60834f0fe42e983ed0fb1049e3bc87770ef636bc02783f90bb2172c1f28031034e182c3068d4518ea0d2c02c8057169a2bfc0f483510a62135409380eb0f8623143ee8157022a078460d81190fe9029602187790eee0fcc1f68bb9020e04146c48cd108020c5410180a4824f1ddc3bc804f0ef636bc0d3860d18ea071c12b8126838f01cc02787770ef21dec6d781a70c1635143068c7500b22d3430483f707e609bc0e380430ef21ddc3bd8daf0f1a1e5a0e3c0430ef21ddc1fc85d307e60fb40da83151772041466841a7834e11940e344899cd60c541808cd08697013c3bc877705920b2c63a805715fd069e0d381c79c7e3c340d2c7790eee17742e584a70349069e3bd877d0c6a0984093c5dd0b960fdc1f28126834b13046bf40918b960f94048801f004217741fb812789820ad40d240918ef21ddc0488d4507f217742ec85cb07ee0fcc1f280fb15fe049c016802b02c607845a68c1b006a370405582b51975049e02787790eee1dec6d780911a8a182c2ee85cb034e38fc78681271e4a12ec2508d7e834f17741fb80910efa1dec2e583e50c6a130494581a58ef21ddc6bf8489009d049e3bb87790bba0fdc1fc80fb15fe013c3bd8daf0122351430580071c7e37841a580d90bf2105c2498e0c8123069c3bb8779012235fa05dc88f0f89024600580070ef21ddc027877b0bb2172c1fb83e50cbe32ec15a8741045a00a40168b4d19ee487c27f40438ef21ddc3bd8daf009e1db434580910c1202ec92e8b4d03d20d4429886f711b623743e0812700e606940218aff0596135407580350066351463a81a71afe4a3424441a78bba172c21484c080871df43bd83f90bba0fdc07d8043008218d20d2c12700e61de43bb877b1b5e1a2c05d925d169a0d4404886090eda14c437b88db11ba1f040f4804f014e039c52c8afe81cf0b2c26a80e6824f1de43bb877b1b5e1a2c05d925d169a0d4404886090eda14c437b88db11ba1f040f4804f07f2174c1f983ed036a2ee40938aff059613540d381a5014e009407380e900f601f401a8033190a35846a28c752486100435841a5809e1ddc3bc80bb024e2bfc92e8b4d0bba172c1fb83e5034a071c015802909820ad446144898cbe32ea0e3c1c701b2387c0a68e22838f37cc0a68df6834b1ddc3bc80bb024e2bfc0d3804f09aa0fb42e983f9036a2ee43bd8daf0d1649745a68351012218243b685310dee238444787df11b6237444481e90b960f946e08dbd1b8a055c0d281150b8607840e38c1a834f013c165876d0ef21ddc3bd8daf0d1602ec92e8b4d06a2024430485310dee236c46e84d50f8207a41fc85dd0b960fdc1f280310042007c00e801b01d2078426082b5183635fc0588cba824f0fe42ee83f701fa006c07c40bb812202ec2328779024e1ddc0d3927d1699069e05d877b0ef21ddc6a280310d1636bc027876d06a21fba093c01301771de43bb877b1b5e0fe41f985d902ca2d3429883510d160244304876d0dee238444787df03d2069c08a81570fda236c46e888911b223cc43485dd0ba60fdc1f6881d0c6e10046b08489036a03f45dc8aff017600cc03e8cd118ea049c0964489809e13343bc87770eda0fe42e985cb07da01cc93b81b1177215e42e1848908d215846d3854d1d5d18de3bc87770fda20743b6868b012218241fc83f30bb205945a6877b1b5e069c08a86370bea174c1f68d890836041c5dc87930361069e0d387ed103b1de43bd85f50d06102435641a78122069c409c5fd0fe717d467a41a78ef21ddc3bd83f907e617640b28b4d012217d42e585150d061abc3f881a71a9a33da3f8c77b0eee17ec37047ed8ef60fcc04885f50efa0fdc31a862d0bfe461413644ff8a36069a048c3f909fe0fb42e98091036a06c400b8c4089ff1de43bb877b1b5e013c3f684ff0ef21ddc3bd8daf009e011c3f844ff8eee1de492e8b4d0ef636bc02783f90bba17641fb88131a8a48142338c75004e349407d8afe81231de43bb877b1b5e013c1fc85dd07ee)) (q (ReplayFast.packedGroup 6 0x32c63248132826b3cac7938759026932ae3be877b07ee0fcc3908405003209b431a4c9b8c7e458a64ac20d0539324e7598f250c8601c42a78474991717742e583f707ca393c7188e35191617ec15a84c11c7e0a0c1be8e27192a152464983670c7e17ec71f83fd03ee1df43bd87770dca0c5c2f28895112e239c467884f100e23a411182210e4e1fbc32e841f192f18446ba4c958efa1ddc23f8e39093e153c8a88c9e992713e414183670c7e0ff40fb877d0ef615242f28895112e239c467884f100e23a421184210e4e1fbc32d8cb10c22087a435c7790eee21ac6854c8b9c9e392c71a83fd1c6207dc3bb85dd0b960fdc1f282b509820a0c31f875906ce322c23f8e39093e35cc1be854f1c4d322e2a48c858e4e320e8aa88e898eb456492d4c7383ee0ff48ad4c6f8efa1dec69d8d9f0c2231925d8c77d0ef62ec2264c4c9184931861fe81f724991c6e3bd8c3b10861c6c612860f0c1a33f25cfc023173d317e02681649897214431f8759119e22dc3354c459e1230e660c8f3a91871df43bb88c3193930de14f924c9863337c35e8d66985b1df43bd8d930d7a33a2615c60504120ccc1158b4b18323c225a5c8ef169619745dc4c198a023a325dcc77d1831082600685eb07ee0fcc17c823304122ee2613c33302913096477877d0ef6216c389871b1a36184467d485b8efa1dec3bc885a98471df43bc821d0cba31b43888c649837172c2ec851b0eee3c347a58e9107fa1d64280804f195a1b1c32f88d3237e108a5a6c5cb0bb2146c3be8f1b1e9e3d8c74f8501169a306662f91af1a652e662e585d90a36393c71f8e4b1c6a388c3ac8501173130565fb88ef8ef61ddc0278c4b11de183c6a14bf78eb23cea5dcc013244521561fe8223101a203c441883f10aa22f420f86670c16183c8bd4b4b8efa1dec5a54bb78c1a183c64b4bb58ef21ddc6168c2b0e2230925d8ccb1184e184464a4b9f81fe07540a44b998ef61ddc0278d9b0c1a318a5b2c0ff03aa065a5a6c66f1eb12d2e6558c230c1a32a25a4c6010bd61dec3bb85d90b961b9417e81010a292d061fe916095f71df43bd8afb19e2335c3068cd895f71df43bd8c371872182c6184aeda332088252cc011014923d66748c350c1a33aa478cc5718b2182c62248ef8ef61ddc6258c7291b71d6433541638ef61ddc0b148d98efa1dec6518ca10c16324a461cd6b0cba35920b1c16311861af435d8c8891871ddc3bd816303921afc65648c18046075406a48b591ce22d2437c60b18c121ae6c787131b21022e2f583f90ba60fcc1f683e505fa0cec01181d5001a022c0674869913a179242ec0110019022e045818e90b736a463686111a79210e2ee85d908ce20e600d91b08e331c7c38c8042905b1fd46b9881d8e2635c240bc5e7002e105a3fac7790eee340c68387111a091fc63bb8a0f0bc91fbe330865f009d1ee60fb91c28f0b324c696865d1a4d01960dc80b9000a1e143dc406380ca001c03147ed83ce041c1a681588fbf00d4161807b25111a7634e86a90bd91f661d487408ceb1dd4164860f0ce91f1e16b80f88f8b169c3b54163991632e46554045808a058a3e1c4e905be03ea3dfc3ad0ea51e5e26f857f0bc104c60f8813103c11e4e27380f88e8b1de41af86a30e0d1d060f781b48c6f05240a1801d06ba05922cfc3990e8915e6342879a8a9b004c2f888c08a5317142e4849a89ff14d42d584d90bc1113e1f783df0519113601180cc88130d4429885c31ab605520d3c53902c1029600e927a81230a7413d4047804649da021c04700861de43bb877b1b5e0fe42ee85d90ba60fdc1f983ed0026005c00c81b501fa0c540b28bb915fe33445a681051ce2371434880351b1210246a24047814a00343bb877907f20fcc04880230bb2006c0b18b4d004a011c09385f1155e2ac43be877b07ca069c18b833b0bf61a1c317862d0fe208f422184f9089a113c1a58e83029a3742227ce85029a3752226ce5d1cc20d2e8db8220834f1ddc3bc83f907e6024401185d90036058c5a68047024e1dec67b87bf0bb2172c28a40a5834e011c02187790eee1dec6d783f90bb20fcc0528e7108ca05945a6844d1b121a4466882e302020a8c67b8e53022e306a0d3c00b008e1de43bb83f90bb20fcc052846502ca2d342268d89020e069c5dc40a5808e17c402185d90ba613dc20c40478122029c3bc87770ef636bc02783f90bba17642e983ed014a11346c485291e62182c3068d4518ea119c023805700a20164018834b001a2bfc5a681eb09aa03a41a887c3118a1f740ac810711ea2ee2226c04315d90a4624d8414814b113402787790eee1dec6d782911a8a182c02185d90ba60294227444d80260064226448985620a0a148c7770ef21dec6d7804f0912183463a8457089a006402183f90bb2174c1f684ff020649f427b829103622d346c48107177113fe22b8091004e1134266c01900191226048802708ae113400c8de10ef21ddc1fc85d907e639ac0b28b4d029a49ec748444d8ef21ddc3bd8daf009e0fdc1f9827718ea183422741278efa1dec2fe80e388aa038a048c127089a11542268091024e1de43bb877b1b5e013c1fb83f3089e183463a845704ed113604887790eee1dec6d7804f1a8a182c226844f80863d1c76887790eee0fcc1f68488889b1dec093877d0bfa038a153ce471c7e) (q (ReplayFast.packedGroup 6 0x13042ff877d0ba60df42b1847f18b63cc479f8f3516922ed2614c5cb0ba6158c3be87771e7e2d248a8486f8ef621ba610c65d192d23c63be877b11e123d63be877b11e92ee62ae872e976f1c447af4bb18efa1ddc64e8b4d9952196c6564607817a029c1f283f70c0e0ad42e585dd098217ec2ec85d3234a0a0c1be856308fe316c5d885150c6e2d3452c4bb1817a181c2e585dd014e13042e991a507ca0fdc15a828306fa158c23f8c5b0bd61dec3bb86e522820b845a68c9f190e2d247af4a598b96174c2b1877d0ef632846518c9f18422d243068f4e90df2ec45db8c290c16307a303c6071e751fee3bc87770ba6172c6b58d6918c61c4c2b1837d1a0118de1fb83f304de296413a461f8ef621bc3fd46078bb2172c28980bd014e179c2ee85d307ee0f945dc91a50c0e130415a827f05060a641be871d0ac611fc24d8c190c6e0b8410b861f082d316e25184a71e01306605383e507ee0ad41f9833b183118de08080bd014e17ac1fc85d905f20bf41be923d0c6d30b618d8e8c977302f405383f707ca0ad45dc4c2b801a02543a04c1b9dfa0c6c74f4bb98bb2172c28980bd014e1df43bd83f907ee0fcc1f2828323ae0df491e8c1b062e0cec17682e10c0e2ee4221863504da0074052804d02812ee62e585d30ac6177405e80a7098211fc2f587790bce1dec3578bb91dc63c0478982a50946321a5dcc0bd094e3ba41528c3890df1dec5dc91af10dd306e2e585d90a2602f460cc163169b0a9477440bd8bd61de43bb91950179210e1fe841e8ff72ee469a860d188d121e10082098bca497c3fd40bd9c7a02f430186050bfe0ac401284870412210c199822b169a306460acc151e9530661048333062e180c30285d90b96144c2ff8c2b1835121e14180bd0c0618142ec85cb0a26086c00482ed05ce040493e8f3b02c6121c32e8759185a306478d44878eee1db4021804f0392121c15f83b703d20d0c1548829118a211c41b83db063a0e4c08d8cc6817b17ac3bc8777232a02f2045c6010ba6172c1fb83e50ac6157c1be8283056a12cc0454bf78eb207244778eed06363a425a4d2751d5d1c6e3bd8777009e36943068c688dbf174c2e5855e843b1dec3bb87590d7e369205ec21d017913263be8779009e36843898d12843b17f479886011e7e3cd43378bf7009d02f62f587790eee465464580bd0bf608741be81030992319c78d44c99e7e322c05e821d0bf63cc41be8b490dbe17ec081884318760a0c3bc85dd0b9623bc38d8c250e26196c62d84b9019613240cb4c5b98b6183c695421d843a322a633c84318763c3440e8c2498b31cec3378aa0989704d4428487f8d1a31722a8c5510ebe21fc4478900986f006410a4bb38c7e1cec8d68725239e225a264c5fb108630ec5d984c90bd6450477a8ef10cde1cec42d44c9908630ec2644bb38bf6210c3bb877b0dca0c5c31f83fd03ee30dc13f8bb308ee312a5d9c5e70e3a105a42ac1f722b5087610e8f08903b19bc788421d8b96174c2b180bd043a3cfc2fd8843187617ac2ec85cb10aa13e436f851505f2008c0068bb318ce207462c4c6780460fe42ec83f308fe032c3908165027d316631f8c731dd12ed63378d6c976709fc1068bb308fe11f404c849d0ef631646118bb5176e2ec262cceed1d6631647064c2391de2bec6118ee898b307dc0348b40976717742e583f707da12e4068808d053921562fd884318761dec3bb86e5062e0cdc62c847f08fa127442a8283053e3ba47988c390e36309438c860b18cd21563bb877b0dca0cdc18b83fd0bf617ac17091411dd207dc31f8f31186e18fc0fb83e50b960fe40ee83ed04fe2154906877b0eee2ecc637865d008623bc6d28c7f199531be3be877b0ef236846378cc91b3e31fe3478f4697672ecc4778f3097671df43bc865d0e22216c60b8bb302da3aca63ec3fd2372450a5a5cb4b1e6131661f285cb07f207742ee84b91dd231f414f881d2286203c41f88bd101a220c432863f07fa1dec61c8c930cce182c3078c5898fb17742e584b918951e163be87770f09318e3bc87771ad235ac3888d629897179c13f80d501a6001c00d9265082d2e863bc87771a7234c43888d36843b172c2e98563017a17ac2f3877b0ef21ddc2ec800902021454372831705da0b8c14186af053e13dc10e847f093a2e847748c3987fa47048a14ba18bce110c20c486b8ef21ddc43587191a221c44687421d8b96174c2b185dd09723cfc7749143101e20fc45e821d103b127c791421d8e2a1de433587f50e32207205ec0bd1e1106c61fe8c4b084504d646788b6817b3cec05e85cb020230e479f8c3d0bb2144c3bb813510d61c643ac8d10826b02f408082e70bb2174c2f587790bce1dec35784f70b96144c3bb8f3f18721d640218c7d1b021a4c66340bd817a0df463140bd9e12172c2e98563043a181c2f585e70ef61de41f983ed07ca02f423f847d01920034655840f06761ab400c812d862a0be205ec21d1e7e172c2e983f90bba0fb425c8f3b18c609e40969191000e02f40d8809c825b1ddc1fc85dd0ba60fb40d9849b026a1d6424f8c7f174204b4040813298c717ac65c421d9e12172c13f85d90a263cfc79d8ee90eb232d42f5877707e60f94011801b067630e417c81630392490c10e8c6298cf183c6334cb987e60f9414082fd0676008c65ac71d0019) (ReplayFast.packedGroup 6 0x22c2ee8683173e0a0c14082b109820a9c23f8c45187a00a419981450472003417a804d1abd0a9e386882d054e129c3fd4b9f811617742e985cb06fa0bbc2b1847f09822d361588025047523662ec85cb0a261c3404583f90bba174c25c855f11e231140148333020208ec0a48145056248f41be88d9032923c62e985cb0e1a157c3bb8c6310d6127c1be8f2b16921d646c848c3812a3ba2416c70d0ef61de43bb85d30b9636646cd87130e2234346c687f586fa158a38dc2b1004a17b4177823a89170e0c1414095812a03168d38f3e812b1dec06285e901161ddc3fa877b018a17a40458777012a1b8c37084f9062e0ff40fb863f09161c6c211448b8c7e0ff40fb848a8c3f18fc3ac8c84812b03142f4821b0bb2172c1fb83f307ca144c04a837d02060a0c17e82b515d60cea04ac5d90b96144c04a870d018a17742e9856308fe11f424e84c108063cc430f8c450202008c40ec4110019187e1fe84231742215c3c8821b03ee0fdc1f991af0c3e087c137829f040e09fa04ac77b018a17a40458777012a1fd63fa86e30dc217642e5914c8feb1c3438a40958bb203142f4877b0eee022c04a86e10b964534371471b8fde493204ac70d018a17a410d85d30b96157c04a821b103a04042e9870d0b9615945a487f518b6390c24f8f2b1c721d6461d871a8feb172c8a385dd09721de43bb8d731ae23cc438787f4903b172c2ec851b0ba61c342b285dd09721df43bb8b49188a318c6c8865b1b15060e1fb83e501fe065c0c182828feb1df43bd87771ae635bc6b6860d0cba1ee209ec7f50e3204f2062c0c5036b022c3bd87770bb2172c478413d8ef21ddc416409587f2174c1fb83f307da0f941be810305fa065c0ca833b027a075400682b504f602540da47159e2e3c3478d881d02c71d6402740c5818a1c5478440c5a34e058c2ec85cb0a26086c1fb83f307ca040c14182b518762bac19d8c45018a230a575c1d50046063c0a088d998ea0032062c5d30b96469c10d816305020a0c1f283f7056a03142af81031876176428982f5173e213c23d88d917ee305246cc5dd0bb2119c2029164909f0fdc1f680c9019600340c780951929031608185d307da065c0ca80c518551c560b18281234e3cfc10d8163234e0a0c1f283f7056a172c2e98563109e11fc06580c9093a0a7c2ec851311a21c544358c451e620404575814918760c5c3dc8c250c1e30e2427c5cb0ba6158c79f8b4909923cc420fc66f1e69058e78485cb0ba6469c1be8563011617b417782f30bb2144c10d85dd083e058c23f847d04fe1274260829f0192032c61d800d02921014622861f11b23d2a0b1c41f234e0df404585ed05d20bbc179868306ce234410d81f707ee0f9479f816316920a7c15a8c3b042618fc2f28895112e239c467880711d2087c392917d0e763cd220fc5cb0ba6469c1be8563011617b417782f311a2086c2ee8279169a239c427816308fe127491f841f1876110c7988f3f184621ba5a6d1a7112a3cfc4688c9a82c7172c2ec85130bba12e479d81630fde30a257ac3f307da17a42f985ef062a0bea575c5dd0bb2119c38e80a495d3457c20f47bd907e1ef23ddc8830f7523ae1fb83f311d61c84136448783ea121a52cc501084523c6343914f0dc523ae045877d0ef617c431748d9985a31f2468c3fd1e11230e7b18f4f183623d244ecc5f001921765ed80ad15d1203e010885c80cb01b403247f18ef61ddc3f88d7d03911fc635d86c119c51e1600f91b08c6f2f840568aea85471bbc362422397fa02b457a42018efa23c410086110c1a349a100c77d0ef635d43078d28839722e4468418983ea080205ec8b911d5022e0c481cb0bfa181404584f9017a180431b8c191e7506260c480bd014e072c30283e507ee0ad414186010bfa174c2e591a506fa158c23f8ee9054a29642518f251e5a3cac3ac8b490e35062605e80a7039618141f283f7056a09fc2fe83f90bba0fcc2138435031209bc13a8299040a03e446c4189817a029c0e5860507ca0fdc15a808b09f218042fe818903ee0a944378f4b02c60c5c11191a5101e3d3c41f863f0eb222743f841899dda3be4477875923ae3bf2045c0bd014e072c30283e507ee0ad430085fd07f217742ec85cb07e609fc1418785011609bc13a8299040a008407c800d03122ed424e82a283130fe42e583e50312077a045c785093a02f405381cb0c0a0f941fb82b50c0217f42ec85cb118610ac28b87ef094621bc792847f039618148d281010115230e3c280bd014e072c30283e507ee0ad43be87770fde2d323c2c0bd014e072c30283e507ee0ad413f86010bfa0fe42ee85d90b960fcc3c2826f04ea004414c8021001a03e45d888c3176b10ac28b812b00b92ec605e80a707ee0fe42ee860507ca0ad413f85fd07e609bc14c80f904ea0084008842711b349f402e4785817a029c0e5860507ca0fdc15a86010bfa1ddc5d888c308561e147768f4b054a329c3ac92828f0b1e143be877b11b223ba5d8c0bd014e18141f283f7056a18042fe8777084e10c430f8eed1e960a946568759234a3d3a46cc8f118422362303cc311ad50a8e5d880af01622b620e5c5d90b96181c30185130bba02f405384c10bd646945da8283045e0bf40818c3d0546040423f8c5b188a340460187fb0396358a5dad1a50b96181c2ee80bd014e))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc75683fa907b20fc41e4ccb842a08f410f4cc9803217e464d82dd082e331e270922a997714fc0b04cb985b219ea65ac6c51017072c4054ca38bfe328a656c447108532ae39f856f109532a62c2849a994f136c21e4ca384b208da650c35b04e9327618882f8993700642fc867d05ba0b6410a43138626314264bc4e30f8d32562f3843c992717f421e4c8b805a009c8074c1988ca3062643c7350e620f3c3e24c858e6e1cbc1d0875498ff0e9c3aa4c7586b21c1a463c4a1118e210a639c4f9084131be122822098d317c422a841698cf0d8c3834c638e6a1d541ee876a98bf22a44494c5b8bea105a622d18b183530ee2ff825f065608e261cc4e10cf530c626d867a985b175c28b4c2b8cde1852614c6810bde17b2613c02d17c1309600984570831308e228843c984317f422a843c983708fc0fe4c19802647fa5f0c5fd17c1305624f842298070c6c8a14bfd8fee0f6a5fbd17308e92f8622a843e976b17c400b91ff082e14cc2c285e097630d8c5d0c5370e0d2e7e2f885ec8d331bbc34c4b99862609546284b4b8bf2233a57ac58f075a1d02575c3cd03c123f606c808691e712845a048f1848e07f2475c3ab0ea923a6275841491cf03648bb87ad010d2396344810106660bf2252c681094923762fc841a91b717e400c841a91b31a241c088d182060bea467c0190431231e23884430902105a462c6812391230e22b802100b922e62428470916f1a2408082fc915b128421147df89a61f7a204c1e9081122863b8926e913f0d5490c488f83ce47523f6c52b0fd901161b08044899f004c267412f802604ba2cfc7710b3d06ae0f381aa91070d6c8f848798ef647f237bc7730ded1bd63b986f48ebf1dbc3af46f38ee61bca0fec1f503f910861fe842083ff07d40ff41fb83ea07ea075c1eb01d505660f4815882ab07a40aa415783d2055a3a1c7710e851d1e3b8874688e30ffc238447387fe11ca237c3ff08dd11d61ff847490db223c43c483f911e21b23fbc88f0fed001641f80048fab20fc3ea47b3907e1eca3d3c83f0f4d1fae44187ea8fa7220c3e947cd91061f323d8c8830f611e9644187a490532314414481f918a207a43ac8dd10e921c646e8870906b237441a483b91e620ea44dc8b9118d1fa645c87e88f9722e43e54891919e22b23d6c8cf0f59222e47388a08f43239c3d0488991ca227a2f2c89b0bc9170e44885c2910f222c2e148859112170a424c8870b85211e44285c287b721241ed478f908e0f6a002c78f000915463b885950e2215bc2a841cf83ca073a0e8c1e503a103a60f580e8844307dc110421f83ee087a211c3fd0845074e0f281d28ceb134433a41318b5e04c23e2c7770f8922763bd92008f7f1de43df47c783e61f1a3c9c1f30f25071e00b81c6834f07c40d3418180320602073c1eb01cd225e0fa9248912b0d6c921486b802a472a432c77923d903f60f980fc81ef07cc07b40f583e603d207dc1f301f503e60f980f8835f07bc0d741ad83de06b20d9c1ef036507860f681e083bb07b40ee467b8efa19ea33cc77d0cf119de3be867682cb07c40b2415f83e2057a0b0c1f102c11d563bc87548e171dec385476b8eee1daa384c77b0e111c1e3bd87068e0b1dec38247038ef61c0a0edc1ed03b5077e0f681de8ed31ddc3b447678eee1d9a3b2c7770ec91d8e3bb87628ea71de43a947518ef21d423a7c7790e9d1d363bc874c8f8707cc3e145bb811616ea42ac583246d213e1d4920c909b093c422c3db108a205646e881490970f6c2e192151095210642083da90470f6c426884a900f075406747f5804e1102393c0ed0141130e2f2914b116d12f626185c909791c5615284a700c90fe631f88da843b0a7c141413d87fa04f20c1c8fd104502568d380951e1104f60fb834a812b06d404a813d1b72172c2ee818309820fe42e983f707da0f9410e847b08fe158c61e837d05020a7404d8099031e003401481e0843b236479f413d83060f941fb82b50b96177426085d3027a11fc3fa82828307025404583f90bba0fdc10e82b1004a2d34244827f046e0bb40c18261001a033404680fc843b08742ec85cb0a260254045877d0ef6174c1f983ed07ca1c5423f8563187a0df4575828115ea0cec31785ed05ea1a0c93047158bb2172c289849d0e4e1c5479f472787e60f941be810315d60a0c140833b109e0bd238ac21d012a022c3be877b0ba6172c2b1847d0e2a0404011800d080a18b42f988ea8e2b18fc4688c4510aa3ba210ec08b0bba172c25c813d169a12243fd818387f2172c1f2886a827b3cfc2e985cb0abe177425c85d90a26234477488f10c7e07dc62285e5112a239c4038715030604f45a487ef093e450c10e8f2a8e2b225c46788e91136220c432863f06ce0df45a487270eb23cac8a28ebc840f0d9c1428280812b081c04a8ee3234e1e3438a486b86fa0ccc0ee47fb8562009406a47f186fa0a0a103c1b5040e0312303c7f10ef61ddc30342a78052309a103c5d90b96144c04583f907e6230c1038c4500520ccc0808145113a08e2103c08b1186236415385ed0bb2172c289870d0bba081c4358283187a0ac417e84c1044a0ccc3fd84a71731081e386808b0bba174c2e583f707da0df42b1847f08fa130420182b1004a2d2c13f823b040e0bb414e882d81320032153c8c311b217642e585130e1a) (ReplayFast.packedGroup 6 0x392021c18d1e6a19bc0da804301cb17c479240438816010c0c6865d1e6a19bc33980e5012a17e40da85e901161dec3bc87770eda17742e583ff08d6100c6a38c99189e357452a84bf084a032c1a786e11a9e2ffc35d85250b3607941e08edb0dea235c47188fb10461d7c14388a888d7102c021818d0cba039404a81b50efa1dec3bc85dd0b9618d42358d7b1aba31c465b8d41097e10446b380c300be300457e446b8efa1dec31a840b031a3cd433785f90ef211ac6918411081a17d49348d2f19ca1a44660446b9e6a063433785f91da207d46da83ff0816010c33880e5012a10740da91930eda14b422486b722a6469c4318f4f08de1d6c2a58886831b102c0728095083a17e42f4808b0efa1dec3bc87771b5235dc636834f031a1ae437084251a7a216c29686f511be1adc2658d590bea11aa265c4cb089106362ee81b50b961de43be840b01ca35dc25f80951e6a17e42fa81b50efa1de41fb83ed08d635640c68073090a0a747648289190106363bc877d18da1dec6d480430be206342038457084a36146ca8d350d763b6c1238dea831b17c401380430bd21de43bb885b1c1a34fc8c8818d0e5d11ae3be8779080610342f8885b1a6a3612205cf35036a17d42058f290e7646a4796440b8bea3cdc2fc8f35012a03942f885f508164a141ff81b523261df42ee85cb0e76469c76f81f522a604d4912846b004200b40138d2b097e315a235c29f01161df43bd85d90ba608dc77e824118d61a3427b8c5c881717d42f880e51e6a17e40da91930bd21de43bb866f0c923b447928f4703ea0ffc39d8f4f0e5e15248ba846e81cb025479a808b093a32cc25185f10dbe03943378cb11c7e100c6cd40e58dbe17d465987ef093a025479a85f9011621fc013843d0806102c2038457189a32942f4877d0ef21ddc3978bb708d6355465782b101ca1a346c14bb7809e1df45dc8bb71aa531363be8c4d08d63194652c18d001921fe36f85f50be232cc251849d012a17e43be877b1c5638fc723886f080e115c43f8dc08dbf32cc3f7849d012a022c3be87790086329432d8d67087a100c2058d5908d636846b9818d836a17a43bc87770ba6172c36f8561031a1cc269ac7790ef61df46d48f470d2233946664885a4262212659c7ef093a02542fc81b501161df43bc8ec91966010c652865b1ace31b421e81b50be2115c79282471bb132ce0da85f91d92127404a8f350efa1dec2f885f51e4a3ca4337886f080e115c6ec887f848e21fc635486f811610f46b3886e9963196c65844c389860fe2641c02d047127664ec8d3497731df43bd8d570d1a352a455c60f03f906d679a8bb911563cd40da866f0be23cc20dacbb90e1a010c6a181b51ac60a1479a86390efa1de45508a9f0ca21204641828108fa0d9c2a48724994b010c3be8779196632926dcc29f04fd358e79a8bb91b8a06d431c85f11e6219bc32988ab8e7617d479b41b5915645243e7877b01161ddc2f486e3062e1b8427c8d631b7206d48cb8e8d1c7a04942598027228606dc14f80d49b8b2ee479a8f3b0eb217c4027866f1e6122a631c88931a1a22a47a586570bde1cec7ae4bb997721ddc3bc85e90e5e3cfa5dccdc517723cfa6e2c5d30b96469c2b14dbd83ee46648cb4db981161dec3bb83370dc52ee62f487790eee2ee26d8c10306fa065a6d7c7bb017136b600f800c8fcb01b43f24dab892611ea6d3c05b0c4601726d2c02d087d368e14c80150429367e04585ec8403182460e82009b3b04ac0b0441f883e03126cbc6850a2d36462ee85cb056212fa6c6c01f0022095c0304d758022363260ec08b07ee0fcc21e8021250d107e221841f009e3cd431d8d970e2230746c88d750efa2a3c2f2918101163c8c6bf846f00de127471e80951b37009c21e4d99882631de00b849a983b365c20f804f0e221c343be877b183a1b7c6cf4c1d9b2e3cd43278481083e110c30486110efa105c38e8c771839365e79a863b083e110c304877d0ef2216c5508a9f112622a4328848118ed364e34386e09b231c3436f4c5f98be195a63bc41707ee0fcc63b412f804204ba6c7c241043d363612b82149b170c040ff42098412225c7354d89893a31f26c3c24103fa36068dd821e914f087c3c888a69aff0ffc8bc4d7d862e35e617f82f89aeb0ffc7914d739ace00323fcc0210ff135c62ec85cb0202145a361c6ef0d8535be0dc80b89adb46fc4214d69850a07f26b3c3f707ca009c6b2c02d0569358e3c68ee89ac30a9410f4d5f80da1e2a6adc021087d04e609c81dc9a9b002410682fa8097012c07e4d49a4d621226a2c791228532ce32d8cb297bf07dc8a94b37966e04645ef48fd80ce23f2473c06711cd350e79d87591e7d34fe7a787591e95196632c85e49a7707f469cc7fd1a6f45241104d359a4234ce44586169a63457411047a790861e9c42b4d2d803e08da437c86f0fde0802695cd2b1bc209046e84d2b847e091c7764d2986b21c22693c57d0ac9349600c84169a3f0b4c33d4d1b805a08ea68cc3d103bd344629d85330871343e2fa84f308a6005c20c4d0d8cde317c32a4d078dde184a682c4430c61340606a80cf19fb0b4407e4cfb893e11c267bce911d1e0fea679c74324d6489a678c31b0441337e2d981de99b3077406a4cd787460b341fd4cd18e6e1cc42c08c7e999f382470383fa907f)) (q (ReplayFast.packedGroup 6 0x2ee414147b788ea1edc05c4bbb855e0a0a5dcc27f176f0b541ce808a96e709642ff8632969f08cc5a4c3c305052bde149827e9313009457649498bb617340f981ed03de07c40fa81f716920024005810302022bdc7528e5b1d863a044358e01033625244b5814d023206e46e789891c5a017428a8425019d2bde1f881f303da07bc1f583f507c607c40fa8afb169e2dcc57b8e571d4238a46e681b900ba25ac4a6819b020e37fc4d98401013d2dce73d8afd1b8d2d3e57d81f303de07d45a78e7b1cf23944710886b16e637d25a7cafb03da07c40fa8af71cae3a845a78e2895fb07cc0f8801f15f92ed6700840b1be92dde752819b1cb52d265848b4903de07cc4358b7709992bde0f781f310d607c457d8af715fb004457e4b7783e607b40f781f103ee2ddc7528e5b1c02066c4a4890912d62ed4740814d0372373c00d8e2c976b001c01180a51c5a03646e74b7783e607bc0128029003e2bdc7108e511cf237d46e38b73833603644844af783e607c457b8e551b9638946fc814d01b2241257bc1ef03e22bdc6f78dbf1c3a066c0a6894895ef07b40f781b912d62bdc6dd819b1b852bde0f681f10372253457b814d1be12d2658481ed03e207d40fb8ec31cae3a845a480250052007c7148e7b1b9a2d3e0dc814d12992d2600681f516123a8472b81f71d860fc40f681ef07d60fd41f181f1000e2bec714840b1cf606e44b5894d033605346ff800f1b99102e0f681f108152c260f681ef06fa063a57ec25700b52bee0f981ed15d92bde0f981ed037203644864aed85620332339c6010ce52b9611f821f188a2012211c1ed03e2455c8a484230442046c08e8b0e8a4b0ff42924ae189b62766169922a91eb181421e48ef89ca19da454c5af03b5220e2d580948f57021c01e87a10f5521fe34482fa90f30f1c2d4818b03b921be321854f08e921761ff918290b70c4417b47ef8d120be2104c0ed001e082404f8799875248ea3cbc0fd0f2b0b4413f478d8a6e1c222e0c5bd0b7e170438983b519e51df61b188788ef70ebc19f92268ef316b41e786dd0ecd1dde141827f073a0b5c14e476d87561d4a3adc54506ca0592393c72700fa0204572472796e601fc563471d85be03f238cc683061e0bda36fc54502c1188e31187988ce700ac28884408bc3151438545d38be6084a0a3c4610c65050e0a1800b028d172e13f83c5050113fe051809f05ae03ea021c04319ad0fee0218bb487ef010c3cb43f3808613fa1f2c0432461088e0218882824f010c90d409580861782045c04307f5013e360866a8087469c111804f0086022c3be877b0ba6172c1fb83f307ca025409386870ce60ad413f82830fe20bcc2b1847f0e3a003437480210c5a09d47988d4311dd19ce02780950ba6172c259802708fe30f42b1800d06fa1c74140467186ce0a0a303c2871825049e79a80950f1a049a0b1c16d172d049e79d8f3f02c6049c79845dd991e32443888c8c8bb316841e092388b77365c2f6454b8b420f04425452d9a42222c61544c996b6045c584446b969e2f1c0b88bc4883f03b402e43ed87060a02062c64916ed013e02780c48447010c6cf420183ea45c2027c095024e013a0e4c1f715d9058e33781628267091410f404f9e621df43bc81330e322d2479a866f009e1c441be8d1c826704cc2e9870d0b96157c0e4877d0ef2005c79a866f001a013c2648da11a861cec79b82ed0b7504ce2e9870d0b96157c79185dd093604cc32183ff07ee0fcc1f683e51e6a333c035848508e6293c8ba41338bba174c24d8f230efa1de41fb83f307da0f947988f35199e121409987110cde35620e4c0950392010c045877d0ef600b4100846b086610b4316852d1dd908060e4802d004e38c42ee83f7004203ec2e583e500560784021808b0efa1dec1f9833b1df2152c219842d0c5a3074776841f040223bc57d86bd0445152e0e4802d1df20fcc1f2802b0676009c7188f230f2a128c30341c98392049c04a452583ee140418d834a8393025410d8f230bba17642e583f707e60f940158021004e47940f080fb04ea14942218429085a11ac19d81c90a96388c6e08e4b048a0c6c31bcbbb186a0464591454b87e60f9410d846b0676152c47a8637048a37ac18d8dc88c6f2f0462980ad15c1152e1f983e504360cec2ec91e507fe1dec2a586371d2a372474d863d048a1afc4ec46378636047408d8deb048a2c3a2a5c77d0ef6128c6708c330c1a338a0e4c3f307ca086c235833b0b9607843bd83f707da38fc67b8f4b0c0e0c6c0e4885d0d7618da292cf310436149423584330a5b0fdc1f9802104ea21ba292c02b0bb2172c28b80270b96022c2ee84bf0871132e377866f153911ae045877b0eee364a143cd1702d62eba0dac06d1add03968da80b680a30df414040438bf203941f9804307ee188c13b8095050e01441379205036a022c3c6827f001a36446b8844088170ccc09f42878086039431183f307ee09dc02b8051240a100c2e983ed001a2bdc081923a8413003c39340e58be203920c6d18b03fd03962fc804307ee0fcc1378277003e0fb404a80e5053a004c02181b5011617742ec85cb07e6307421f84bf01da46446ce805c81cb010c0da8095183a364413f40439e6a0634021864d0cde17e40da919301ca0ffc2f88ed103ea17d41048f4681cb3cd40c6866f036a) (q (ReplayFast.packedGroup 6 0x7c46768c0d022e2d1a67ac5ef19e9382615a91d69c0b13e40a04dff827e050c01585129bf7008c0674df78cf618c25dfc1f303da46f2593cb2702322efa6facddb088e3cba6ebd1b31085372e0f981f10026016a069c0d307e20fac1fa83e308de01a46674b0983e607b4572c0270966033a237cead0847040c58440d381a603760f981ef038d034e78f80d300de38ea069c0d307e20fac1fa83e31e3e01ac66781f303de005c04f40d383e607b406980cf093a17342ef8afb09723c7c038842303e607bc43584810b9a17540f885491d5a157c7738ecb07da1904142809908de217c06e918b1836376a211c06b07e20fac1fa83e3199d034e24081f303de152400380250036009c0118dfb01a60a041418285053e108c7548ee51bae01a4702886b15ca3b1a211c3f103e607bc1fa806b00e239e46fc8ea51b963a9c435849f0c8209b4750846f047e108c43040d387e207cc0f681ef07ea37d403580711cf237e47528dcb1d4e0274435827904da3a8475a80d3047e18f424e842310c211ba6fac1f303da07bc75480691c0a0274435828504f2034c24e83f107ea09b47728dd71dfe3a1c7638df71be937ee0058b089bef08fc21187fc98bf1cec62f4df59dca375c60d8ec69a630fc41fa8277003e09ba617c577038907462d083c103a12ed61cc874296d308e42ed85cd0c06181428d4aed850a062255dc68305f125560558e288153004c00b8dbb07c60fd41f883eb003237fc054823d047e30bc70040a98026005c6dd8df101520534003800903e207b400b8df5027e0c5c009801912920fc41fa840b176a2da413689d11a6102a600980171b760064003894907e207cc0f683f503e2255455d8b27162a09b401f87a10f0202a45768dee985f005c1f183f507e20fac00c8dff0436002400385db185e091c70585ff0be218cc11c833519ea31d2617cdf103e22c9c0a68bb496d3002400383f103da07bc1f583f507c607c400c80171bfe09b46f88dbb1c0208fc5b48bbf164e05a40a681051bf237d4617818f05c204fa6f9c68906de1cc26f5c35704712a7e26e8a9e9bcf0d6c1a982389bc315f42d185609bbb07545b280ff1bb3063c6eac5830e81374622e802108791a6e31786310a820d7c34d86870e0d37267f681b9206933ee030805b0a6a139c04a451d8c8233ea0abc3510a62055c94080e88a3314742e385189b8f14d42894dc581560ef40e94dc386aa0b3c11282749b830d443794dbf8b6a07826dac01d029136be24988169b5314ec299843e848717a41214da18b8a174425f4d9f8b06158a6cec4af096e365c04a8453087d366e259847a9b2f10946a48d250b0a0602653c67d194e48aa6cac2d315c219f447a4d93859a022a6c8c60323e9363629b870294cf169426049fd8b1e48ea4f9c239079626c61a98042934717e410b493d9b5e22ea498c01f002224c41ae835713e6085a49cc299050124c602d87931b1924a63a787550b8a16043b587369247162c3a9491b87aa16d40ef49158b021d4a487c66f14cd241606c8905124600e448740b1816226c44d1890c8163246c48a80b11251246e05589a313f9242649c8915123624244918941127a24c415f81e70732182c9204d7b852635ea6c2c28105060a5c1498d83855e022a658c5ff04b217cc1af83591962085a6bdc2970bfe09642f98279194608d400383c3042e0d4c0454aa385322a8a6bbc4db0ced35ce2f985789ae3359c3b44aa384fe0a042e58d2a94ab162c52a4a9f85a2030c07c4a3b94762a8c3898a9e9adf2a640b6899a94e31c4c38f8a96940b29c46b78a050cc2299a6b7c65d0cb627f26b3c3d307920a0a538ca711546197c5064d638a8214f40c04b4987962d226aeca890d7e28aa6acc66f14492a161e98a849aaf1ccc6aac7370d021d5268dc0190bf2346a52ac76d14aa1d4a6a9c5b1079e1d9a6a7c8dd08f5352e2d180950a6a14cc0c04d4987e616ac0c085330129237600c85f911ba11f4692853b0b4a15f426c80949a8f11ec23f843d08820fde2d183f69a8719bc32a4d418b5e34624d1c0af015a268a69fc5cb056934ae00a82991b46339469582189a7b35243a14d2f800e346e140827f042a086468d839b1a5d34ae1cd8d2a9a6b0a0413f8d2f878a34ae167808a9a4716343a04d1d8b121d0268dc21906b60852679c01104ce085a672c299002a368c1ad821891eb00b447a4ce381b200f2660c01104ae3302670c6ef1451335e2c28094998308541d18216996f14440a24cb384b217fc10a8cb1800e08e2657c02d08812a6e14b828094ab0e841404a5187360a024f9c5e7047127b626b84be93cf27b452889e70c9629524f6c9ed0c9a19244f949ed93da193c54f4a858b621daa510ca290d7a1aec5104a2994522a143608aaa944b289455186bd15353296055894499330d8409f4c91803e09741194c8f8c0a346a640c14d007d31c6315827698db08ac13f8c6b169e0b5c0454c6b85060e7413f4c6585560b6413f4c5d8b621da262bc37118a7063c627c3a9050131360fa81f700660d34422c8450491311627482df0cf530f63ac86c687ef14d41fb438387061ccc39b82810d0223aa61ac9df0c1a2aaa1b9c373050130ce4e18713138d30761cf818724753006248845301292f16302802d17892ffe13f83c3178f0d545db4bc5846e0d5414183c31773) (ReplayFast.packedGroup 6 0x7b40f783eb07ea01cc03d819b08d6056414e87dd03f21e1c0d24577869a0b1c01983db0e7a02ec2bb43d78c0e0d340f981ed02d62b6c16380330716078c2ef83f50ede0ed439e83db033602ec07584d516150c1e0f6822902d607cc56d8607029e078c0f783eb0baa0c1c46f83d706860d441a48bdd18222f4c1908c0f09aa2d7406f875d0d721b4c604859b0ebe2404446862716eb1a8c3aa475d83da07bc0b58b5d01be07cc56d84d50716176c0f1874518ea189c60987330d163d843a188f70eba22325aec5cd07c61b3c3b548df845205ac0f681ef11be0ec41d783b5179e2f7406f88c5918a2c1e2e683e3160d231611285cd07e20fac2ea83f507c61d4c3aa86f504de1dac36d88c4960f1dac583876891bf08a40b581f303da2b6c2ef83f511be0b2c585c67b181d238e3a18c1291bf08a40b581e3060e0e2c42091d911bd13c608384f091bf08a41c5814f06d520be2ef83f50c5248aa364c03509a605642bbc19b01d50c1e0f687750ee6303c1908c108453181c1f881f303da078c0f783eb0baa0fd45ae8acb07661b245d787550d1608a435186a116fe2e8c1c38349021214ac6d9873d16d60c845d582cb038a15dc4178159060e00c401a81f918e22e7239ec033058e30bc0ac42298baa0fac0f786c9175e1d4c3aa86810d1607b45ae83b303e62b2c30385df07ea2eb41a88531161648ac5d582cb09aa2e1c39e8389070e2dd45bf86ab0bda08a45b580330c1a1bdc46f83111aa20a7403980ea84530fc41fa820304de08a4141473d83de07cc56582cb0a620d443b9868b0b9a078c1f1882311c61cf25c3c1ef0d922ebc2ea83eb163335543a94b138d021cda585c5d507d61d4c3aa86810e6e1bd62e683e30f3a1daa364c1ed03de2d741d98607071a1b245d683510a621bd439c86890e692c1e34287348e7b370435c876a8deb07bc0f6814f0b9a177c1fa83e31eae1bd43b380df0e7a18249158b068e7b07b40f78b5d0b421dc40f98acb03c6221c5d582cb09aa208c42588e30e7a1bda443c5df07ea19ea37ac77103de07cc56581e30bbe1ae444386090dea238c41182c305962dd465c8baa910f053c7ab81ef0bbe0fd458546c98e7207bc303814f0bbe0fd436487331eae221c585d22b1e9a2c1e3378baa910f053c7ab81ef03e62b2c0f68b5d110e2eac3258b75147237b401a8033173a18ac5b54a39947211940f983eb07ea07c4031805d04d6337251cc01b003a39340dc8e9c910f07bc0f98acb03e20c843128b6b00c600cc6f646c98e72176c2e683f107c61b243b387070d021cd2364c73903da07bc5ae8607029e07c436486cf0d9a2e1c0a181170e6a3a720a7c5cd07c61c343b4814e910b07cc0f68ad505962fc2426c1ed03de2fcc0b68b9482c707b40f781628e8f07b40f781f1160e05b4589470f81ce066c0aa462782d615ec609460783da07bc0f88b1902d62c2a2eec77306a214c444286f48643177c1fa86272455053e2ea83eb0e1a1d4c0f681ef01be181c7558b911a2e15ec1cc8bef0b420f040f88b3d03e62bbc3b785cd03c6177c1fa867b1a26197416584d50cb617746818321097212fc053870f110e211c4258d5119de03a40a781d28e1f149c2978d0b084a33e2190c5d507d61c343a986071d56177c1fa867b1a26196c0f98aef059619743ac81ed17de07bc5c88d170af60e6438785a1078207c459e876f03c60f8c6a2868b14720ad410d8747187e089466981170686210441883208e8f0b2c019834d1046213447c866f0e8d28e60f98aef0bbe0fd433d8d13059607bc5c8839903e22cf40f68bef147225240f180a716120ac45fe8cd31d6619bc434879122863bac3ce8ef69a8b17541f5870d0ea6181c7558d0303e62bbc2ef83f50cf6344c16581ed17de07bc5c88d1707321c3c2d083c103e22cf451c876f129217340f18eaf0982029c1588bfd19a63acc39d88691a8a3bca759cf0f1eaa3bbc63e8119066e3a4a5fec11706862ff40e94eaf83da0fd41f181f109660ad4759873b1eaa39040dc8eaf1d253ace0f681f11eb639140dc8e971d5f144419c81428c0f07b40f7871f0e26181a755c1ed03de1c440b1c16317e93a7e24980171b5611f46cd83e5082d3a6e72b885710853a566d480949d230f4c15a86030ed53a36166829c9d13160c91d4dc99b9240ba3ccc5830f313a1e08081030b6607741ee83df079a0f1c742c31505ed3a0e84581b9200d39fe1b682809cf71f9c0bb4e7586ba14fc0b24e71856208da737c583036539ae04d8d229ccf0d7c353870a9cc70b5c07e4e6180da001272ec4f309ea025272bc1f70009392e320806f1c951ede25182a50f6d395621f84d90881394e23e84d708fd394600984149c9f136c9154d5b88ae356a725c3ff0946460a723c00924a1390e2da87669c7f0c4471ec6830d6938e615982ad011538d60818c5185f60d4c17e48dd88ee23725e3c3c304322f1c6284e3180e2127c60a917310dd38b622984189c5718e44494e27801e459238bc3ab0b0e162c20d88db0e2d388e2fd8b9e9c431cd439883d30f89387e1948e1b86160bda70ad153026a4892708c5fd08aa17c43184e0d851207f26fcc335190d3436686806700da37e2686cdef00d23892676c31118a119c614f867099d3018c02e801104dd302e31c8d0c968b07b40f88ce91816045c5a24b4783da)))) (q (q (ReplayFast.packedGroup 6 0x1dac3b486dd0daa1b642f687350eaa1aac17b415783e607b42ef83f502ae2b540b184d50cf62fc20b1c5df07ea19ec0aa81ed03de055c5aa816301be05bc4d6894917e21e2c32c416382aa1d1c0ce884d0a620d440d281ed03de055c5aa816f0ae226b40a789490b9a078c1f585df0baa0fd41f1819f111a238447b867b0ed62fc435c86f30d161d540b1859f0c8a45c20d1c63d22e1067e0aa819d109a07b40f7815716aa15c43a3859317da14c40f681ef16aa17341f585d507c61dac3b486b90db21b5439a85ed0eaa1aac34586a917a237045f5810509dd06760d281ed02ae05540f781a3033e06742c9859517da0f5c06f41a583da055c0f783eb0bbe17541fa87750ede1dc45f880df17ea48ac37a8754833f07b40ab81ef16aa05543a3814f0bb60fc429585270a5e2fac5f68be507ae037c0cf8885034a06ac384870b1cce1b4c3508bd117ae058c1c9810506920eec44741ab833e22140f68bf107ae068c0f98ad50b9a0fac2ef85d507ea0f8c0f886090c562ef4019834d01d61f0440a824f04a2086c0fc865d0cb62f2c5f482b5084a032425c82811aae11f414e8ded0132016a0d2c1ed03e62b540f78b5500fa10045f3419f8bbe0fd40cf41a383da07cc56a85df07ea13542698bf117ca067e312922a833b05540f681ef02ae2d542b881f315aa1d1c0f185df07ea223442485c311ee20648e9920b19fe1f840ce8bf124560c843128bbd17ca0b1c1a686c8833b05540f681ef02ae2d542b881f315aa1d1c0a785db07e20fac2ea866d0596067434587550e161c1c0b186090bf6167c324864b17ce11ac0cf8beb03462f441a486c908022f920d1c1ed03e62b541f883eb034601cc0758033062a080c5de41a387d60fd414e85f304061004318419f83da07cc56a81ef16aa0fac1fa81070d2606ac5e88073053a07e41018bbd00660d34128419d83da07bc5aa83eb0baa2ed45fa87550d4213c45f54157833a17541f58b1903e607bc0aa816d158a221c5c984d5059607b40ce80df0ede055c2cb8747029e078c0b187330ade3d5c325866f16e23d340cf884d06a214c4425888d0e7e238437b419f83e607bc5628a391bda00d40198b8b0c562d9a0cec1ef02aa05b42ef83f5033a19ec5c9419d82aa05b40f781a516f6055c0f98ac50b2e1d1c2e683eb0baa0f8c3b58769033e1ae4342884d0a62068c2b78b970eaa1a2c0ce8dc10db21b6c46b8b8f170633bc08e8dc4834b055c0aa859702da1d1c2e681ef07d617541fa83e30ed61da435c8685033e213429881a30ade2e5c3aa868b033a370436c8e910db6235c5c780a7170633bc08e81d2834705543a3853106a207cc0f7816d158a13543ba859703c60fac2ea888d11c21bcc34581a18eaa1cd20cfc5cd07c61dac0f981ef02da2b1426a82cb0eea165c3a383f103da078c1f585d507ea07c45ae83d71706050c5c7811706863a4c293866f19ee1be43aa8e971956058a0cec1ef07d617542b7856b172e2e3434e875482af07cc0f7815502da2b143a381ed07b20f040df81bb077a0ee406f8b7b1706221c5ae8b93109a13540ab8033118a2d9a0aac1a50bbe0fd418381f1034a2cf41148d150a620d442bb81ef172207cc57781ed17de0fc40f183eb0baa0fd416584d503820a1c3a987550d02067c0aa8391072a06740d08cbf18f24a243558031006630fc101889523e609da0cfc1f1167a07cc57781ed17de07bc1e081bf03760ef41dc80df02ae323466986f5006200cc6e18c3e82ab06f426a82cb10960f6c0cf81a301763a6407381b902a906f616581bc83830b2c2988351073210240dec1c3038206f41ed80bb1d321c3a204c3990af61354165853106a2212c2e181bf037633fc073819b081108a62bb81a503e22cf40f78b9103e62bbc0f68bef029e176c1f881e307d617542de8229069a0d0c1a48c3f19a632fc1908b5d1a26037c26a85a10b721d54383877d050e1ae467c857b0a5e17622dcc1f1167a07bc5c881ed17de078c34586a70d46342414385750a5634f22bbc1a50bbe0fd43ba83078cf6344a114c1a50b7e16f411481f1167a07bc5c881f315de07b45f7814f0bb60fc40f183eb0baa0fd41ed9227038a02ec74c857724d6205467c85b9187e00cc3f68d09060e1d5438582870c1218942bd859f04a2344c0fc84d50c9603ac63c8073053916e60d285bf0b7a08a40f98aef029e0c842dc84d51a2516fe0f68bef03de0f041dc80df16ba334a2dec1ef034a2e440f68bef07d617541c88399197e2dd414345b983e22cf40f78b9103e62bbc0f68bef0bb6078c1ed92271d3249ac2bb8cf90efa0c1c68485750a56041c42581bd02a915de74c80bb0a5e1b22183c68b0d420a1c2bd8742845307cc57782c7059630fc1908d12834b053c0f981ed03c607bc303822902d60e2c56d81a50b7216fc2de852b0a4e14bc2988c0718122fec608830707ae037c2bb862710460b1c1658bc3105e303a313c5db03da0d341a48bc317a61a9c3be45778bb60fc40f6890311f21d7c35c87070d161a8447143d78b9a0f8c366876a860f07b40f783af076a2f745ae80de834b07b4114816b03e62b6c1c5860707e2078c0f783eb060e2f0c01982c7069a0f5c06f8887181e1dd426a8577075e2f745ae8c110c1a189c94480eb020a1f045e99213102a1bdc0d2868b1711189e1a682c70066) (q (ReplayFast.packedGroup 6 0x3b400483d906e612e410485c708062e3620f84f189e2017a1b9c5c50ba212e204dcdab0bea026c2f8849308fa12d4256810300120dca577c247170e2bbc6c543218cce0c846c743738ac60dcc2e7884b01da119c20a4b8b8be241d2432c241048e3e421b9c103001211dc2b18583013d026e08180090bd20dcc1bf91d70502030c04d809f08ee219439a4b89866a2d325bfc00b16fd22ae4558654970f111c1238c8082270024180811296eb179c0fb8b7521812e0e1b9837f23ae196471c4b7f81da461c5bec0cf07a207725bac48905da2d325b8c10316e22dd480281f51ffa406403881a320452dee4948c8696eb00246d5849316e70f64533847c96e30ff480a409ba476026c2c1847c96cf05740b0854300bd2d8e14d8e7e96c317142e7851496bf0274050858d24752d6e2d5847e96b30a541404b57811648b45aac5db0a292d4e27c85e096a3090411f8f70969f0b6416f80a0967b17a458cc37505fa0f2c1414b0b88fe11ec2d1857f0ac52c1e1af870a960307bc0f9809c81470e941d180a307d20e941d180fb01392bbe3d2880095b711ec2d2856295ab0cd411a4ac58bce002c1738de705020e8c18a4a51874629422a5c1e50a95296639d87249473062432b89ad91221ffa498c3cb0085125642b84208147028c271809c87870f0c045448f891e12520d2c3c3126105c64d681a516a205c45e941a582e606924d6cb7d197e05b45e84931878a323a481c3a113f923ee28082a291f31404805488388fe394c441432b80520cac64c823891ef007c11c48f386ae0582471c3d103c1238616880fa91bf0f4c3b448d78c821792468c26100c1231e19a86e6918b0d8c385488f86660d2a446c1f510d2200c11f8c1b0fbe1ee2443c0710db9221631c863f205521be2aa847c90b700ac22d850b087d213640081fe909715f42c2847c909301c4002482f8636088440582a2903309fc14f821e8fdb003c8cf47e1847e306c10f87df850a36e23eec49d0bb91176010845d087d1f6e1be88d08f8314443dfc02b087d1ede36e88688f2f1e5c321863b20391e5e80f863d20550dce14d8372892b125404a477d87ee11fa0ccc5c70ac5044e089889703321f6a3bdc06f118d152e3b7854a8edb17e46ce475d8c7238523a3c1f318d91d0e32087b68d3717ac34d473f80de23ca39ec1eb189914b631c852c8e5b095c498471d8bee2f1a38bc5f91b2d1c3e1c3877a8def0f1469546f588a23002379c1f50f151b7e29787de87b3135c1ec46dd87fa395a36ac5f50e2d1b361578b4e8d93398c3cb46a9978a323a0a3c5f1028d1a8e1558af6883f003c20f469f87fa29620c9c5fb03251a760128e7084e717dc71f427184e60fbc13842438012090a32cc6831c3d19162f98cb288170404205462b80e221ba313c5f316e51896341885a8c430f4c3b5404583e20112267c021099d0c1e0148306850f040414341bd879206f230cc3a91cd5181e29e8e668bc3181465745dd8bfa37422ecc3d51c8517061ea8dbe8b7f18146d245bd86ca17822dcc4e90e39167e1b286de8af7162c3b645778bf234922b4c0291875159e2c787be84a708e411d825504a6360a295c36d061a0bda293c00d00ba03fc278c36102c113be26e80f888d70eac204c5870ea50f6e30285ec87b317442eb84d9082e10541ebc5f509ed0e6625382a518f90d461b68e388697040417c43398ad217142b34321826a2022183c603067208ea143c687066e0be2128c6830d65093e2c0875084530e84394875083c707a41a4922683870b7430c8e4e8383179c246841709b211ea0dec72d0377169c3b441ab8cde3a4a0d2c16b16fd067e30185ec833b0f8c1fa919c832717bc37c862c82af22d433240df83da07bc0c980df02ad058e3ac873b1561055e1fa83f107d60f8c41f41558c76317a0a7c29f004e033206fc1ed03de05540ab817302e2221c5af81f1160217341f1819d033e037c3b586d90f3a1b6c0a18b5b16a6046c749866f1d1d037e0cf868b033a058c0f7815502ae05cc0f981ed02e22afc4438b5f09aa0b2c3ba81f1160225b40a7894903c60fac2ea80df1aae0ed43a98f5716c619bc2b7838d0e863d3447b88f90bfe17f444688231df63c64293852f069a0d0c1a5419f833a17ac0b181ef02aa055c0b981f303da05c455f888716be1354165877503e22c040a785db07e20fac2ea8755033e2d8c39a80df0ade0e347ab83b50cde06947a685310bf61c1c5b0419d82c607bc0aa815702e607cc0f68171157e221c5af84d505961dd40f88b01029e176c1f883eb0baa06743aa8b630ade0e340cf80df0e660ed47ab866f1e9a0694293852f0a622d6c5ab8b610e0e188436585ec834b07b40f881ef1602176c0f18847109623ec1a183510ebe2d4c5b086b918e9067e2ea83eb0eaa2c1a0cec16303de05540ab817303e607b40b88abf110e2d7c26a82cb0eea07c4580814f03c61a2c0ce8b630ade0e343a188f7111a14ac293853116b22d6c5b086a707ae2d4406f83490b8106761f585d50ea61a040ce86ab0bd906762ea83eb0ea6058c0f7815502ae05cc0f68171110e2d7c6ab81ef03da2d442ea83eb0ea61a040f98abf09aa07c458085cd03c60f8c3b586b90bda1a7434f8b5916c215ac0848e6d0cde17720b1c15502ae05cc0f781ed02e217341f585d507c6164c2ca8b5b01be) (ReplayFast.packedGroup 6 0x17a42f385110dcd342e1e98c5c9a130a9405c4d038c7e44d267fc1031ff933360819092997f0a7c656c63924490c8631c8320822305340884c998e921cba646c0ed16bd317e8ae8d6097e712dc25780948a4f149c02f4bed8aba11f25e2c241178919a63ab8668898718fc2614be980d23ec25bacb9316ea475a5c7cb9323ae406c5bac28513230a7c6c349818bce002c3d3493d854a23ee31c88fa921f03b404f48fb927a48923dec7bd117923a63f4817c8f4f12cc5848d468e7f11fc2e1847a8907179c00584828b8711dc47a83f70bc113f6284843e89f70a24473448390963a52089c5f902250806223814d048a00fa089c20102264352100c113040231c2222c4810a390806089820120922fc434581f507fa179c00589910be201c427d88490efe23548c58d8b047a09048788239062e0cd447d91328403044c4c0911a8227044c5be811307fa080431e848300e211148028b7522e1111627e8609022608044c0841d014e128422281f72182319425e890e888b044c10084831d9a111427ec113171d120e0818113211108064c08113219d068e25390028227260420e81a3187e04048388caf17e6044c04d8fc3185e2fa48b44113860230fc038863d03ea0ff400484a117962ebc3bf916b1002215c43387c90512210c2388bcf088612044748112834708040d1848289f707d420e83fd195a44ac3d39046890708040fa8981083a0ff465f90450602120c04d8c991fb5120e0fa83fd17d908064c0841d07fa337431e8c5f0401111603883fd0f0246d4424886710ae18f425081b9199a1cfc4218471016a13f427d8445088e120c24281eb057a03ac67f85c28fbf040483847a7991a0c043d384a10fbd317e037806b0136317a0d1c1f5034533e62508bf711590c86337832099bb040c8544cd38bd23212666c3fd0942019265fc5f5223931966328678834701c40d14be98f6220020d1c3fd03452ef6080907496fb040482e49818bf226025b8cb7d01a1264608190b093032dc45de8fcf0206422403490d5130240145ba8be893032dc481d8bbd0206304c8448fcf033617c45b88bbd1f9e01a486a90d30cde129c5f489911aee2602659c06d1f9132be080903298e3040483b4c6da0f203fc8594bf5847a052c6384bf18bea44c25b8cbf116e230fc03481f507fa2fd43c58801020240cc6179076987f0404081905897eb2dc45f9c1010bea41e25f8cb71177a2f3e0808fc296e307d41fe8b71177a32b45f9810317ea01a43c58bc7187e07d4034877f23160c046178bf121e22f3c8114c3f87fa2ef45b88cad17e6040c0fa8bf500d22fa48244bf58d1607d40fc85e9001631b43fe880122921e2c0338ffd179e424c6c7829f0eee033474380d097e70ff45b88cad03ea179c00585f517ea44c4034828920961dfc3c58c3f23162f1c28081fd21e644dc11e8bf2995b17c40fa8c792252040c1449047215e0c04034916a9957462c6174b71977a0ff45b84c7d8b6607725b8cc8d18be07d463e8fe11f7a0c045f88fb3179e3f441208d8b0ffa45246c7829f23ae09fc5b88fe6993301a4144916a991b17c47ef4c7d8bea3f8a63cc5f50be244aa638c44300c131b68588c2f17f9317e0818fc8989b12446424c3f833601a41fe917716821eb43f3849d08fe11ec2a4848102f6081c04448ab851222aa0c2c185035d30ee08190b8985f0a2444b4c13835a0e7c6274c1185b613ba603c2d9245530062fc90dc97ff0b5414e4bfd820640da5fdd1b501692fd608190b297e70cd411c4bf18fbe01b40dc849d22ee45ac23f87e7050a1524140836702f91c561fe871497df20348a14bed894e1f7a453c66f048a229c30a4beb853e475c86d4be987fa2f9e31c91708fbf01b43ef4be5847e2f7669c81fe8fbf45ac3ef806497af01b48b84bd38e7228e25e8c21f016608f406b805e979f002c5d54bcb87fa357a5dec5f9092611f46d5841d013616940048bbc978f0904400880d178b07f43ef8d8e97870a7c6014bbd814e2dfa5dac23b06aa08da5d7c3fd1cc12eb60a580d700b905660908125068605625d5cafb0bce0ac45a6869d17fe12225cbc23704760d5413b4b918c7218fc8714b8b8e7619bc6664b87935a1952328c8910ca12dfe1ec84c096e30a1431d848686e7002c0048da681372dc43d385f506e6026c08185f121964404821909f1f32442c88383ff00e20c04577c247109b1bcc4264373820604041b98b7e8f4f2dc404d810302022e1c5bf85f502020ff40818b9103ea2bbc3d3907920b240cc7bd80710f1620046c5824717151e9e0808b9115de2e5c24f87a6972f040457783fd093e2e5a577d11d208a3e7483885f115de44625c8d0cf093e2e425d1c8031b152e7629c815e96ff2dfc2e285c70412100c5c6c0ed001600245c64b878bea12741fe809b020604041b98b9103ea2e5c5c387a720f2416481980710f1645dc4008863112e18ac1428b9320f91e9e0fa83fd02061e9c81b884910ae17c465690468f4f07d41fe81030f4e17c489590af00e221243c58867100218ac44b8b95225d2e1e82290710be244643d3c4470f4e2e1a5cbc1f502063ddc7d18f9d1efe01c4424878b10ce200431588971f4e2e561428b9386fe0a025c8c103219e42245ba8b911f190dce04d810302020dca5c8c3fd1092215c4218447171f17c486943738016))) (q (ReplayFast.packedGroup 6 0x21041a28343069f2a4c2cf895a817728dc50180e9126a09344dc80ab1b62475c0fb83cf065a2a647fd901102d602ec538424d940603a449a824d05050c8e51181f7022a040418e832305fa0d141a186b90d062a4c4ad85450e0d09360e7809d129207dc1be836d06ea478c04581df022a0cf419385b31446299418e80af106e20a415441cf877e0ec41de8a99146e26e41be891a826f027409b40e9813a475c50180e9151e04de274867a81d3197432f8a9914ca359c62e40e782d60e2c1b440bb8ace263204ec0bb126a0b7c547809d14060f8432e865f153229948eb8c5c8177027450183e9056e07dc07489d505aa0b744f58f0d151e073c4dc80ab077a0aa441580bb01ce01cc03d807f131a293c2c681b281d30f8409b80e903c2170478b8a9881d30fbc09b859d047a027450182b703ea07dc4dc80ab077a0aa44158827017620541cb8fff1eda03a412682491a5a134c304834f0c06290c44e8a928b3b00cc2d0895a872f027450181f7056e26e405583bd0552060c6d881eb07d20a4c4f586a31c5e16745118341072e21022cec9eb013a280c0fb82b7137202ac1de82a9030607ac717859d05c228441c783471081167604e827a826f08f404e8a0307d20adc0fa81f703a616747ff829313d63c340e789b91c5e04da2cec09d140602ac4dc87f1039d074e0148333046504de1cb8136839f027450183e11236077c54c85b30cc2299209bc11503d607dc05583bd055203ac415818312b61fdc42081d306821674511813714fd02761f082cd013a073c54c8b930ed11e3e863875921910e260d6898c839f0f8404e82cd05a224d416789d505a62a3c3ba805103be26e41e089eb039e04543c7895b022e1cf4511838f07122044508478f859a0b4449a82cf13aa0b4c547877500a207ac4f583ef07d20adc1cb85a10f1e0d3c2cf8a928f1f07d40fb88448b4300c401b91e71485073e2d083c1126a07ac4f583e9056e07d40fb8397039e28441a388410f1e33bc3c3881f03a6092406c828a839f0fa44f582b7126a0f04075895b072e0fbc0e7898d247606b42e78b5f001e05920e7c5a1078207ac0fa807b0516206c9078cef244e073c1a0816b144620461708a36872f0e5c1ca834d952e27f44c640eb83ea07dc019834d0e7a09241c783891022284451b883105c20c74511409d8b8a2d642e385c505a224d41698a8f09aa0b3c4ea82cd05560fbc1f480eb247624d40fa81f710d602740078f111f1503ae2e385c513d627541f783e9056e07d40d9898d00f60e541458821017603ac0188f11806605944ad4b5986fa2d647884f178b6629943308a0305a63c4e32d8a8e9e230fa41be81030e820652786c37d04f53c262d980c103b51c7638e82fa9e030f2c169808a9dfb027c26e80bf09fd3bee015850b02ca04fa77cc53311052ba62238ae89def15f429985a301293bd6729924708fd3bc61a983590d5d3bbe1fb849107e611fa776c5ab097d3ba60a28db50a7e16cc04a4cd78832105c2998cd69dcb16a40ca4ee38926105a76fc28903113b6e14f87f09db320348cb4dc5850a014204bc0971a451db62fd8dc489f707d427d4747804e1db2118c2310e8d2bf600f8afc9b8313646e04d258bd6349267cc06f19f1235e1ff88d68e2b07dc38a4ed587fa1e2a424c3ff10913a6e1fe8e9a8e8701bc3a1469b8bd21a6a39ec2c70e79390e2348e428dff17f437f48d1803e2342396c3ef0e59107e00d841e9187004c461485b8bfa216a22ec5fd08b91f0630087c0881700a4205405f801e03b400d805e9da30d6c1364ecd8a92065a765c2dd194d2e263018b889d93090469d4d45802a351269cc4e519712eae0128baa93e717cc4f948f7805a34e2130c5ff04c223da57dc0250bfe2bea763c5f30bd93ae61358011042d1fd62598b0b09661fd23d3c0270f4d312e9128c4b108535d6080906a9a0b18e48684cc1a2ae45244218d05043d2bee57d82b109121a7413f837b04be2eda57eccc115fa095c6ba82931d713b0631c91029d7b0ac48eb4eb98d9a022a75bc6331d670b7433d4e4f8c72393a4f9c5ff13e5296631d8a58833f19fc0cf479b8d0e1e6a757c63922293aae0338fc0978b45248c58bc49d3b189467683cb06aa0cea74cc1f703ea421274bc3310c491cce3a487329d270b6c07d4e918b5a1d8a682c23d1a092a8e79990d515463f82747c3d50ed53a1e31f9126913318fc44c4e718cda199a735c14d0245399e038806d2031393e320863f2249390e320863f215938fe14280a09c3f18fc3209072970f2e1c0fe478d86b21e3270ac10120cd37b63c8880317892f0e5e191d69ba316b43b44d699ad209ea3e8c06d03721f443c446ff88b61bfc31648e980da06e447487889b8b1be40c9863305ba30c26cfcef715463f4a4c2c9b3146605cc0b58a751b3e26123e8c7d10249226644c81cb839630f26e0c5d10b92137c2b184789b7f040c84e477d961212cc3be8d9a9b67040c8554da7853208626d2c6f90dc136762a7847288d71acc23586ae9b2f040c8574d8386e20a6c13d4d5f8372355e3ac89c69947379c04549f39946096410b89f3042935566f380429aa30f243b54d4595460a645804d3995f60ac43544d2b820642225ebc1f717ad349600582f104860a5c1294d178cf20a4c169827e9a2b41b407f909e98bf07d41208c5e9a27) (q (ReplayFast.packedGroup 6 0x25240458293049a098c0ae409d9446014c05d837514220cfc1218041014e25240fb81e9013a38e40458a03056e0a4c15489eb049a060c1c782dd10821dd4547409d9446014c05d837d14220cfc02080a703ea027441b88331052481c0738a0304f227ac126838f06c60c0c1828a93020a1a3c4c68903152d039e1f781f705520aec15f82bd13aa2a3c49a826909d248aa05dc37f06ea0eec1dc8a99137216d43b4409d86ea0df40fb8323063a26e408a811b03ba16bc53f4053848628445118041129207dc17b82f5051617a4343800902060a0c49c82171c720acc0d6836106c60b1c4c6895b15262a6408286bd2081010602981c500820c341214041838a288c0298041017602744a481f704ce28dc31283af068e0c2404583d107a636c44dc8a9903ca1dbc1a2895b0686045c073831c868b1dbc0f28a23146e0ebc0fb838515260d1435e831f01cf20cc418883b1082039c1c6834c870b167c2a281010e0e0d3e34382fc868f07145118267146e0ebc0298625008207d450882f705ea0cfc3448103020224e43a781ad152e26343b881e7240603a4082834e84cf071402980bb013a25241ba827901160c24126825506c2256c04e894906ea022c02981c5017609e4184824d04ce28444f5837d03ee17e437b80f5126a06b44c6807b020a3eea126c213042217a40f1c00905f1071602980bb013a25240fb83cb0536022c192830906b20d5c1aa8a111526256c4ea81c5146e0dfc13c8213042217dc00a80110e9e03d454b89350d1e00cc7c941c5813a02ec1e5894900a60a6c045835915261dcc19381c513720c241ab895b142201041c383b303c6093441d836885370db454d424386da0a5c295824305e90a2e4a482f71a4a0bd2126c9b903ca02ec1e58053008202744a4808b067a0c241ac835514222a4c0748a97049a0dfc13c82130bee1d3a126c9b91b6228dc49c816b131a08162c781b2838b0f2c0e781e103b217141be8195050224e43ec405383ea014c80240eb8bd60d2a074c1f507261a3c2db922680a7014c04e8949040a03a4192808b14a202740298949040a03a4192808b06da02ec11289d5066a0ccc0208a11068e03ac0e781d9189e0652075c36d146e0e140fa8db1137207941d980eb244e20ec073836b131a1c341d6876514e22a62075cea3037239f2074c20500a6010405d809d129207d4511824d1b6226e40f283b901d20db413c808b13d60cf41918837106620c43c3881f240e03ac508838f10820a2c1818ea300e6066c1c440eb867a0ee40fa81f706ba0d7c1ad895b1526275408b87730492092c07580310c1a24d43e18a8e81d3081412689b91b62288c0298041013a25240fa829b001604040e2808b01d208e42f586050c060bdc28c835f14fe2a4c08e86bf20c5071651181c515320b1c165ca5105ed0b1e34386890ec907161c28a3713720ee40f281f70ede0b1c508833f0e1e071441d883506d206e418e42c7946e26e46d881f505d60e941d38735058d0a6e51b8a23129207d417e82f50bd61a1c344876515320a6c04583a5074e0b1e4c68a7102d64242126ca2300a602744a481cf049a0bf417a85eb0d0e1a242ec8a9905360b0e528808a853707d41ae835f1bce256c5498029003e1af47c79063029a40f2126c053017602744a4837d06da478c68c891b011615a42e485b3153248ac7898a64840b014c05d809d0569073e081810103b104de08180db94a20bd2029c0bb03ea07dc1ba83d107960abc1e98a371b6226e47ff8e99153206e40b5905b131a22dc2b38a712191010605d809d03ea07dc020893505962a3c02980db07a20abc4dc8fff015a30c453240db808224d416389d501760b0c4f5827900a603a451b809d129207d40fb822301160ea414d898d026e0bd41128fff01b63f3209bc1f5020604040ec89b902d63fe406d8fc481d307d41ef83e706c20d6c1aa895b14220bd4081810103b226e46e481050212263453a85892475014e05d8041126a0b1c4ea809d00a60f7c12a82b480a7010449a82c313d60b1c4ea8203052e02ec13c8a3705962a3c04e894903ee022c7808d8507a20f4c17b89b91a3e30c454c86890ba229943a980ad14e24042020c0bb013a25240fb8137151e0b1416489eb13aa03a414b8203040a0a6450880f901ea17442e4804100a6029413382571882256c0ed808b036626e41e5898d1446041408b903081d302ec13c809d129207d40748225055e088c50882f505ee040c080868303b226e46e481cf00a609744ad808b020a0ea44c641cf81ea03ec04785d10bae263427b810b14e903a604e81f503ee03a407a826d112a023c1b08a11131a256c082903881d307d40fb8fff0176010402480a51882416c74c81b913720f440ec40bb940602ec15f82bd151e04dc49a40bb9406073c04e894903ea07dc0748935049a26e405582a9104e205441a80bb06da0dd4045833d0646288c1aa835713aa256c019824886470cf40fb831d063e047408b86b914fe256c1b28a930d7a2a6413ec5ad1aa102ee50181f7039e03a449a824d137202ac15488251076060c0f5809d23ae252451b80e7131a09f42b38a970ee20e34420833d0176022a13ec3a904f902ee50181cf049a26e40fb80e9126a02ac1548825107628dc073898d104e20d40c181eb23ae02ec5118323146e159c54b8771071a) (ReplayFast.packedGroup 6 0xa2c6f9834d875639fa145c283055e010419a87c5066602ec07481bb03ea0a2c17d868318a6436c1a3c34703ea0d2c1a6873b201241846af90e4869b07d482f90e11d06355a1a5d08b0e7642321a3c1f505020ea41d5899713860c9e5578a3d02d60bc63ac908e85170a0c1578041066a1f14117833307ce0aac05d80e90376040c17885ed05020ea41d583450bea06641a1828b03322e7c33c8326868b07d486d432783ea28ec19f8326868707d44e1899714f628641a0c10b1b910cfe19182a8864f437c3378c0086471a4c3468a14833315f40cc84f6855328cc3898a7c851717c438241bb929206ec15782ab04960a6c045424b86120c9414541bb8376092c0048101153624541548683062217dc3128e9d0d5e1b442f642a99536040c19c89391cde0a041498949122a00240fb82a909d6060446e85f924521e4c2b185a7060a0c8c4d589c30e2643da191c10303ee0c7c1918a31123e25e40568ffb1fde066c7d6432383ee1c4c4cb894114da05ac0568ffa863f04040fb901120d206e46df42a99536040c19c893905020a4c4a48915001207dc46e8d4f091a03e42fc92290ac6171c2d384f714fa26cc5198a7b14ba24b438980ad2021092e0dd824b05ea0bec1e585e905020a4c154889f0579092e4a4830d06120c4412582fd0bd21a1c49c8dd5050208341018043031e0f4c19c88dd1a9e48a4585848d0ac6347c2e3869b0e0e0b240fb90fd21fe43e43ac8c3514490b260fb90f519c243ba125c3091292092a0ddc9490d1206ec43f82fd0612092e1e5824c83771a244a48a9b17260a4c0dd8309062233441e9808a83770024344894905ee0f2c0458355134503a605d82830082252415880e9059206ec1258a9b1c720c7c344830386060bda18fc7570202040c00483390bf2085c1aa836305ee17ac34387f50a322884161424b84960a0a0ddc2c900820a0c05d80e9056207d40fb81bb0d120bdc86083038d12040400482b30562252454d8e3906060ca45bd41bb80820a0c05d80e90202040c00482b3056225241338a9b127238e448a8e6f060606ec182c10303ee271c51f8aaf133605ac6df90990e76425a181c6591d390b2614182b103ea07dc18290c0849348a42b140e9856225240748305063e0b24181868705fa0d4c124431f856625243448b9313620bf2164c2b303760b22182c94915360c2471c42c9938e0ac44a481f503ee294471c835306ba28bc4b3811720b6008c121c32706ba04fa074c2ad05660ac44a482f505f621fc90b82c7050203a41548327060638e44e38a3f0752063c121899a81d30acc17d82c70d0617a490b887f05ea0ac40fa81f7113e0cec1f3833d06b20d5c1278305138e2abc51f8a1b13be2aac4b381e507661dc41c680e90d1e1cf416490c521fe251451d893919e616e2182d21710fe0b7a181c1f503ee1e3a16fc1f705861d6487b42c383ee43d215fd09b0eb2427205dc283008225242d483d101760ab415c824b15360aa471c81dd061238d417a889f0bd20af600c82168577146428b853508790ae6081810103b90ade2b1857f08f50aa64a48a9b01160c2419382f481770a0c1e881cf008216a40f080e70175060e149828081cf2524199802905560bf417a85eb1bce0b0a05dc28307a20ad4166828080a71d645068ca5138d01060738283008202ec0738a9b00a6252415882b31c720c241ac835515260a044d18a11146e07dc0048d4d10fe1a0c163874f15322a5c538868f21fd039e05d80530082060c07342118d46022a0c1c37506da25241948182835b033463e80d081cf0dd41b680bb0082252407381839c722bdc04540e786fe06b45018183077e0ef4073418380a60d544ea81ad14060aec1ab895b03d20d645498773067a0b84508837f0082029c0fb82a901d2060c54b88410ace0e444c641ad80a60d64549835712b614c41aa89d5067a0b84508837f06da0df405d827913d6174c1088213002a17dc68b81ad0e9e2a3c4c68a97056e183434788a0856f192c3268a971246293a05dc0bb04cd0936021828081770104158828300a60cb4192894906da022c1be804117120ac48eb87651532280c19986610cba299454782df18fa2622029c041129207d45118053017609348eb82b71712323c5a6809d0bd60a0c13f834b06ea2edc28c876506c229fc54c895b0d82046c83142b780a6099e0fa81f7218109360298041049707d40fb824a8177014c02081f503ee02ec125c2b1218109265288e38848705ac74c41c586ea0a0a05dc053008202ec1ad894905060dd45dc40bb9446280c1db80a703ea07dc4ea82bb06820aa44138815106a092418e809d038a0d7405d41c5822a00c40fa81f702ba02ee81c814d12b50276012823280a7288c02080a7129207d40fb8053061a0c241888e391406475c1db809d0552209c40a8835017627541a0824904960c7418f80310c12045435c815d0e0a256c54981170579039e13389b8817701044a4830d061238e4101827e813b0aec15c89d5040627aa029ca230082029c4a4824300a60dd405d809d12b6071441380e7140638e413c83610499039e4a481f70552039c15b808a838b02744ad8a2300a602ec1bf8a11067e07dc41a831f0d7207141b2832315260af64dc86bd04cf176454c41c59446014c05d81f714220cfc41a831d022a02744ad83750486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc12585c705860ae451481710d1e3572000c253199208f40c0844303ee0b2c0008f911fa21eac06c900f096a1da43728210857b023418485f919e60a641f780410a9207dc106825306aa0b2c23e848d01fa06ec4a4847f1a9209a4664836307ce06cc0c183df0802242415e800b09ee171c15c80cd1f22403c06c8fd0857b0234106830904a60d5414181bb04d233241b182f90d0e13dc2e38d510421092e0fb909b19c24252108c1f721e243bc6ac90f4841b084412541bb808215240fb82cb092211f20c1c08d07ce1d3c046830907ce1a0c3a9820d17320c940f1408d929202340c181bb06da0dd404586a30ea60836020854903ee162c23e82ca837702341068a9b0e9d060e020854906fa040c2b38194811b01042a48949011a0df46d88a9b02c20f340c1808a82c3040c02085491b620df44a482f50fe20a041e88042811b0d1404689491b0902361a2808d0376171c2e485c5008215244a481f7058e0b2c23f847d05020a0c77a8a9b110624e42d984b5153e213c65c829301160f2c15e8101060a058415f82f7040604dc18f871f0e2228f215fc68705bd0af617e82f50d0e080c383869b059102364a4820d06da0dd4046420d850617dc18886831292083415e82fb15360024045829304310af6106894906da09e404582cf042508361ba83cb0c4906ee0208549129207dc1c4829305320a5c0458375038a38e468c82af07960f4c165847f08fa394c2608c3109de213c195820d041e080c0dd85ed05fa10d43008101060a2d9c15f813702da05cc4bc41bb808215240fb82cb08fe0b1c17586870d3600343748705086600840c08e7519160eb451482bd0dde06ec87d43ad83ee367c4828f948657252417b82f50bd6002c2488d490dea10fa165d0f72126153c87642c783ee43ca05dc84b1df1023604582931a6a084a020c08d1292010405d837d06fe0b2c163832b11ba349c46d435189b6347a195c57f08ee1592109c3110bee084a163c04101760df4165837f056f0adc19c408d83ea07dc04690c081630dd44a4835b06a22ee2046c2cb01760dd41be80411292023443c81df06660ac404e8b4d0bd609fc111888e811b0b1c05d837506da252405882b113120234192823101160b6c34e408d858e02c44c487fb09ba2eac15882cb01760dfc1ba836d06fa01044a4809d05b6022c13f8c911cc6023412442c7817606f402040b1859602ec1bf837506da0df41b38041129207d4058829f04f20aac045832501d60b1c227802d0472097c65383390ac61cfc2e18581093a279c84590070fca417a121c00f1b5903ae192810100520cac12180ea858f02ec165837f06fa01041638562872f06e43ac9062820f26cc4d0890d135e25344b581070dbd0e160fa900d1fea402c7b68fed0eb205344b342c78ba215fc260847b06710af651486bb0d7e28ba058c949057a1aa405842bd81760dd41b6894902020ccc014813f03a60d8415e40b1858e02c41658514858f0b2c2eb84c1070a09fa058c2cb01760dfc1be8367129207d415383270162127416384db09ba13642df839300a6402c831908f0fca06e44e3865d13750e4e54689ff0cba2a02029c1f507263fd40299064872707d42809087219a357c80042c78d521302058c327054e07d42f082c7140a3114058900111f23fd21c2ccb914090b2e02085a70b4a172405d82cb070a0fbc184825304d20e4c13c922b14090e4e16583899292346a1c2c0bb05960d161ba836d1292022c1498d1a857b2edc69a42538bf20af2108c37506da2524351808b064a0dd41b689490d46022c12a83090422179c2f582f90012085a108c37506da25241298007042217a41748d2f042e09e412a8bb8842325241b6825300160dd417c830904210b2e02085a30b4e099c16583278d0e0cd430186ea859701042d485a304ce0a9c2d285a701760dfc1be87fb03ea401484490d921b6357c82e42a782020a9a163ca61151a19844ff41bb95122a343898a3481d3218445a83f881b7010c5c940bb83ee010414180bb01d206ec06d81f52181093e1ee83df07963a1206dc041050602ec07481bb129207d415782ab01b6022c19283470596040c71a925701ce0bd434382c7049e0d741af8327068a436c1b2873b05150d160fa90d6864f010414182af0556252406d808b0596040c05d818f0b061d040398e350bd207d4551428b83ea2abc5158963154e045c14542cb85060abc155894901b6022c1928347008202ec07481bb03ea0b2c17e82f50bd61a1c34482c706be379c1958199068a093c1b2802d069614641548e89064d0aa60fa82a885970a0c15782ab1292036c0458325068e010405d80e9037607d4005810105961c340cc824f070a379c42a835f0c0618143e2851906ca0d2c19382a985521a3451490d8864f07d41934385864a0d1c0fa82f70bd60b1c11c836506c60d846e4834b067e28644b1810914f50d2e8049061037242321a3c6831c350b2e0058283055e0aac4a480db01160c9402080bb01d206ec1a2868905ee379c30187c519a10a2e35e9062826f26ac4e3896b133e253448683b50ede0e2c39e40db85060abc02080bb01d206ec145813701b60d1434482ca81b71c6452880db05ee040434382c7068d0a2e528828a85e307d41a582f1155d0c9e193899686cb30cc4d5428b85060abc02083350f8a) (ReplayFast.packedGroup 6 0x57a18fc58509ed0b0e12a83090586085c2f385e90472002c17c43138be218ca182c5ab0a2d08ae2f5822b05f10c0e41d883285e30c442fb8250837717e400c82630376018a175c60315a90b7e3018335059308e4167823a858f14fc47942c3800e002411c85eb05f10afe16d80fc857b13641f9842508ce17d40099228855317cc45f428f8a66161c04a428b87960f141ef83dd062a1a0c17e426783ba077c011814484bb316c27b424d86de21fa125d101221e153c84f42318bf20852047c08f0f8d08b62e8874084230844114c37d0911084619d837d0fe2093490b420d853209ea0fac29304c608520f1c68306221c720ddc2d7042902361ab808c83070914223852482e30d4c1e14161800e332a083c353172624c48eb40eb8d060bea06dc5fd0bd9023629c8db680a715f42d38094808308fc6c081fe80032524000868906fe0234020848923ae38e41338309060621fa020c08d000201042a4837f0d121cdc4a4805301b60bdc1e782811b260a0a06dc00123ae014c00080410a920dfc344873712920f4c06d405380a600041ef83ef1c11014e04680010d1201042a4837f0e6a252402982af0556022c1068325068e0bf417b8ac51b2224a2046c0010d1201042a4837f069a1cd2029d1d7000301040fa8001011a014c073d0890163436c2a790ce81333114068405382c20234020854908fe11f472981b3020e17ac02982b1091212d4635827f013226240ee83330162223a04cc94901260b5c731808b064a3242029c0410a9211fc0b081b3020e317430286030bfe0264729808d000207d426085c50b8e16cc153805301ce1c241f3923b2112436c82e90d9200a432c07585011369014e04c81610082152423f81070c0a394c26085b3054e17fc33b81b318ba180c046800103ea0c9411782310726014c86c4107813205840d980410a9211fc0468137020e337c153410782c2041c09bc48917561c6a083c1610082152423f8e53020e02640c1847d098200b400684050b7d041e0c180410a9202640b081b308fa11fc0468001129217142e385b30b6212d4083836d02e2022c155827f177215ec11a82e105de17b42fa813682e30c9c19280e706be0be43418229026f13dc0fa923b068604dc38890da826f07d44e38a7d14360d044cd40e783ea42240fa80e6820f02640b080410a9211fc2d88327096a16cc2e385c5030606cc729847d011a00044a481f505060a04155884f0af6041c116801f044e0bf417a80fb0d06010c1af835d02e204dc27b834b05520a2a083c0410a9211f4140857b011a213c0b082830556026423f85b1064e12d42d98183036600044a481f5001a3554083840f03760d0a0c1c0410a9202640b081b31ca611f423f80011292002c0f18283050212240c182ab0af635544258c5d064e041c0fb85c709ee1a0c14741f79d2a13020f1c0410a9202640b0847d08fe00044a481f505e617b408990cb0b7e12c437a4183801601042a4809902c206cc23e847f011a00044a4828305021224155884f0af635540e78c5d06860c9c0f18107820e171c0c1870718ea0d8c11c41838d0633d469482f6820f394c26085bf0a82123c14e83e70e1233d4383409982c206cc020854908fa11fc0468001129216ac05d80990016040415c8183020e0a0c1408489109e15ec6aa8c5d0686078c29b85170d0e0cd417b41e383ea06ee86d86b103ea0d9419f834a8307180c3028518820f01042a4847f02c206cc04c800b05da3174179836d0b560ae40808009129202ec729847d011a00040fa823b169a08e415582790982022c212833d06c60d8412e913f01f60e140b88b5f1a46041c84480eb83ea0e5c6b7409982c206cc4a481830bd61a1c04c82ef01d61aa411d80290a3103ae020854908fe16ac04681610366060c2f5809905de2d340ef836d0d0e1d9c3418949000207d4155808b01d6145c2e785370ea205c417880e7a0ba4364073900482e307d4873909120ca4034073c1b902e102660b081b30082152423f85ab03061a1c3b386830bd6252423e80bb1ca6023400081f505060a0424482ab01ce213c2bd81df0982145c01685370a72003404c80f91aaa0bd444f813706860d2c191833f130a42420d9c3751775060e020854908fe16ac0b0808d037606cc1af835306ba0bf40c18c5d016244fc0ef8dff0a2d06ce0b081bb03662524020854908fe16ac04582ab0d520a0c5dc82e103a6060c28a41bb8366252417c888f064a0cd428c808b05561aa20d9c36d14a20bea0c1c5390a6e2524020854908fe16ac0b0808d05f20bf4528837518ba44fc05881df030614643548605005a0aac65140b1856202c404e4183805204fa0b8c9a9137e1af44e341618002099a046c0410a9225246d8808d02e205841e687f1008601420b8c10306fa01042a48195011a36c400081f503ee0f7c71a835306b60c2c2f585e90fe20a0430c90c10912039c11c81e1000e17142e384f708350236081837d008215240ca8db1000225240fa81f705ea0f343f88281059a0ea4045832521810006046830900020df408182f506aa094a000c08d0612060c000868319860d8c1ac81e3062500061c4808d041a06ec163818306120f9c1ef80410a9225240fb8285053206cc2fc825319e609a41b18355059611fc23e848d1a92120400082bd04f20bdc17a8687150a)) (q (ReplayFast.packedGroup 6 0xdfc06f82fd01a6002c067849d07710ec6344838f86fe0bf21b2c0550f6e3a2a0b4c0551cf2140475d40a98b9a07cc0f685df06c90156054844302d201546ed4389900a0b068c58d8a83f701a41b7416980261d7202ac40b084605a475282c101520fd420583f1006207ec1368411084605a47528ec303e6396c02a8035020a24441d8884c80ab02a4208840b08463a942e681ed0baa07c4587816d02d62cac02a8b2483f7102c21181691d4a00c4054844303e607bc4358e011cb62ddc0348411071e3b841fe852b0f521f242bb8181090213ac0428035021d05a62118ead006202a408081ed03e207ec015813f062e0b041c78411071200d4587894f02d22042208c1f303de07c4560803516050e3e0f681f1020200ac09f840b084617341f885d507ea09b413a85fd0be646ac2b1871b01bd0e260fd82c103da07c4080802b027e0c5c018840b084617341f881f30baa0fd41c4838f15a209b413a85fd0be646ac2b180df05c22b4c0828e64871f108c2e681f30baa05a40b6816b044220341b7892100aa24da1c4c1f303da07c4483803b156a1e840b48530858302a421185cd03e607b40f785d503e20b020fdc0a9084617340f981ed03de17540f881fb058300dc01c8ab3156a05b40b58abd00aa2ae20fdcf050816108c2e685d5071e10440fd81f303de0fd420583f1006209b44358423071e09d42e685df071212ec160438981be17cc08085db0b9a07b40f8879b08fe37fc17783888823158c0cec37f033907ee0fd84230b9a07cc0f681ef0baa10445608ad102d605b456f805515c5104605481f303da07bc0f8803516062c3c0b4841110d620d40b48831071e02ac6f7819b1c3910467628831071e25520fdc0310152102c1f881ef07ea07c40fc823f04da07ec06983b1006a2c0c0b78b2a8763034c0f981ef158205bc57141fb815208fc1fa840b07e200c40fc826d03e60ec401a891103f50ec60f8894f03f70dbc0fd438f820207b40f88868858317342ea8e3b0ac23c7c70384a101b221020fdc1010bb617340f681f110022034110821f062e0a7c13f828503f60bfc1438dfe82a71e7c2954151a49e0882054c151015238ea09ec37f01bd02a609e802b020202a4006415188463ab473284110846029c686813d07e20fac1fa83e3199e0ec40f681f1020200ac09f81410f16108c2e681f303de175406c819b12162afc5598ac70a5605440a984250f3e1ea4564803d0106021426282c1090211ec2b080df15963544170856d159e1f941c7854a827b04f47824411827a3c14080802b23210ec609e81010bb617340f681f10762374c00e878b0a2605021d8c1f303e2230c6ed40a983da07c4080802b027e05040f983b1089a109421880a916121f4417782790e4e10442f64421820249c209ec1ed03e2040409e8317107e176c2e68dfe827b102c773810103da07c409e84f90282008c71d885508dd04f63ec813d047e108442b878707fa108c0f981ef0c3e38a44358d0d1cad1f6641f841d0fb121a60118e050f0d1f6608085db0b9a07b40f885130fb2376a30fc42110ae187c2374787820207b40f880230f0e0c5c09f485580da129c74d483f8202215442b878b0046108c1f883eb07ea0f8c41f861f1c75217611f81fe90ab07b419b81f118e6050a424c007083121168a191b3084120c61fe8831043d21060f981ed03de2b2456b816d15f120ee75388359cbe066c7014397906a0e5c7754837983e2b7401a8b1e87130e24763481f9dc2207c6e74835847e091476748338fd205ea418c36f101920ae1b78bee8f0f008c0f981ed089a1e1c06747e782f61f9c292475d83e607c43ae482981521c9e0f981ef0e4e2e6c578807b18f5209e3aa8c86892b0ff424a4825894e0ee2410c6410b39207e2238eea903702dc8ef821e902b08fc42648119a6e14c23fbc36f1db11fd622a91fe8fcb07cc0f780d903362b0a3ecc01d028112560028494818b03145bc47d1801217340f681ef0baa037c0c785608f1707b40f8878a8ee71dcc23843b5890a0ed23e2c1ed03e21f145998b15023a2cfa3e2c7c519aa04645ec47c58236045c5fc47b78a023ce23c9c50107711e3e59c8b350d762cea3c5c337027d1e262e685d50ac2037a3c3c29f1b111e0601c8037156d1dfe08d811d16211dd6421800510ad1dce43185248ebb007402e47518aca037a39ec3ff1e3d1c7e1fe83ff1dfd1c761b788008e370bbc2f6400180022ba2387c00111311bde00087b68dd300043e846df80022f9a35fc00111ad1af60008e608d1f00048b5465980022f2a30fc001175d17960008ed48b8300044244155800205522dbc00122e116be0008e4a8b430004715459f80021d722cec00110b914b6000852c89870004261458f800235fa2bec001181515ee000861e8a6300043c0452b80021dfa292c00122ed13be0008788891f000443443cf8002224a1e1c00122a50efe00085e487770004690400580020012032c00100c90ee60008b40876f00045d943b5800246221ccc31b0a020e621d8c1f303da37ea1d6c00111d10e5e12382451d850e4e00088e6871317342ef85fd09810e1630091c686df00043c543658972033a1a5c54906ce037a1a3c02b196d0d162f98eb886871a1c17c434185aa09d219fc68319390cf63ac86628657115c22a8274834f0d840d343238a7e) (q (ReplayFast.packedGroup 6 0x1814647812d04f2233c17485ec825b46ac20840dd823600642fc83f103e207cc46183f5062e0a8413a8215000217342ef85d507c61dac91584bb027a197409682b501ba09e458487508543046c00c85db0baa2f843fa800b067e13da08dc1f103e6230c00080550bb617341f883f507c6145c150833b04da16ec1cb811b05190a862e680550bb6000428b81f103e6230c1f881ed0bbe0fd44c48605005a16fc2f08c2704ee08e425f80dd08220a8417791e88b77173402a85db0a2e07c40f988c307e20fd41f1833b04da16ec1cbc3970be217f422a8be10c4618cc003800b0d061fd435382f8872f0e5c6ef8dcd0482373a2ddc28d03da07c431b411b8b76047408d91ea8b770a340f681f11652045c5e0419d87c617343b5828d033a2d1c32e8c88833b0f8c2e6876b03da06745e4865d17c506762ed83f10e120a340f88119033a1e3c591860d1e9104f614681ed03e204f459b8b44825b0a340f681f1025a16ea25dc28d03da07c45a3811d02362c7209ec28d03da07c45a2811d02362c6a096c28d03da07c43bf40d38bfa2e7a017c05b1a190006000802f027a034c3438e230bb60fc430183351b2212942fc812d0e161b8c0de8280827b04f4000402f8816000601791c70c0618042fd8ead0b9a17542b1800100e201a4237c3f103e607bc1f583f507c63c7c0e38cce80030a3478283fd0a6200148ab88671dce3cbc79e87151c760d9478f847f093a00044218ddb0886004c310916486cb127c315429187e20fd400c800d04a646340c0426f8c06471a017c5f9052204b4137800b000e17c42fa868700aa17341f883eb0baa158c150847f080609fc38d80c9062a0be419a84bb005d0a4639e85cd0be209bc2ed83f10bea1c2c2f3868700aa0fac1fa83e30522009c5ab87690dc10a462e685d50aca037c1b3829106de23b475685f50a9639347208e450ada2962137c5f10bb60fc42fa870b0bce1a1c2e683e30ee6037c13782ed0ed21b8a148c73d0522152c0388e3685233aa40378e2484df09bc00b8b01105a11ba137c5f107e217e41fa86870bea0fac18a82f9066a09bc18b83e3051a07cc0f781f10522230c1b287870eba3b0c77991ef1b9e2ddc180814d16091d761f585d50bea1d542fc83f103de0fd41f1875d1da63a8476e8ed71cb218ec034873b033626642db47878be20fc42fc83f504de0fac2ea85f50eaa07bc7a28f411e9a3ac46ef8e690e760e5c0cd8b6c8ebb17e41f885f507d60c5414681f11d920904144875d1cda3d440a6830116410d962f883f10bf20fd413785f507d60c5414681f10f0d0a462fc83eb07ea17c41f886870bea0c5417c833504de0c5c6e5836505211e1e6f88e0b1c0237f47098dbb060209040a68b2085230a4440e82a0852317542fa85db09ee17c41f885f907ea09bc6e583eb053a177c39e8291093620a413f80a9103e0a7c686882a8ee717342ea85628ebb36ec1448de28e4f180428b471b83e607c40318d3100b9188e2fe80550bb617341f883f50e0e145c319845d0b7e09b2154c011055118860f981f10012002c02e461f8eb22d1a2ddcbcd022e2cc2239c63b077d05d614684ef0fd205d2237c1f303de027a1a5c64108e505d60dc8175069611ba2b6ce370a9e39322a5c28d1e3e3cf4262c54f075912ee1fa83e316120ad2237c1b91cf61492208c0df0b9a07b40f785d50ac6040c0c742a18b9a1754150438f8c820ffc251877286e7200c247428d80aa3a2a105c4430301067659c811919d504b60f981ef07d60fd40e3829c81bb016c1fa83e323ae0a348eb805b07ea0f8c15a91ab06fe1a241f585d5005a0374252812d066a209a096c05505fa0bdc5b4820b158903768eb80dd06fe129434485db0b9a0fc41f585d50e16231c31087550e6103768eb837f0d12037402d83eb0baa17f43118cf50eaa04b40168df9047104b61fa83e30569037602d85cd07d6177c1fa80d30b7e181447a812d172612fc06e85f9053904b602a85db0b9a16ea069c19d00b70fc40f981ed07ea07c44c480d300362efc02d812d06e6109c674437383e607b4069801b019a0fd402d829f177e12744c483f103e2372c11e826f002201742218f3306e6087c4068805237e22244218c2b1e150dce7708eeb0c72312a096c05b01a6006c0f981ed13120fc41fa8dcb04de17e48d5405b81a6006c1f583f5025a1a146b9805b001e0a745c9412d871e01541f883e301a607cc0f6898906761a2461481f303e217b41b985f302590e3e069801b03e607b44c4805507e20f8c2f585fb00b60cec004838e825b0fc41f5812c80b707cc0f8805d0c46016a069c0d31612108c205c37f0f11083e1b78bc6835701ac31e88b881a7376c0f981ed131201541f883eb0bbe0fd41f18f0501a61a141b2820f1d02102c13a8cf7088e091491581ab1891102e20580d2841f034c107840b8d0a388a107cf051bea034c34283651e0a376c0f981ed13120fc41f585d507ea102c13a84110f8a0dfc5c9846f09760e5c6a68ced0eaa1cc436d91c70226083c43f44bb83da07c4593446f83e607c45798b3f0066311a205c0d30d0a0d9420587c5082301542e68b548817034c342836503e607b44c483f107d6177c2ea83f506fe35cc3ce826d0eaa19ec3988b5d0c690d962ed85df1c46119a069cf0506ca07cc0f6898907e20f8c02a833b0d12) (ReplayFast.packedGroup 6 0x21a62fd8da490ab143c258843a90830f8c200855908f904a62328013183204a46d6483f86fe0b9617d82e505f9082e00c85f9119e085417f823d02223204275820a8323065c0c8839f1a45186e1ac86d10c362272061c0c311c120ee26e8094906b48a404a45db8dde34cc1dd42e586a60a0c2ed828085c30b841728c868b1f190c2a7858e865f0404197837505e920c60308cbb030120b63028c8290570b6c07a482990ea23fa413c8f50b7e135c179481f9a320522226c44d0c4203523f2c28914711c7e0c8871f03290dc6140827f06f20dc43f2481d805610f2408c49f1ada1afa3f3c6391a051f96155808a8fb30b5c07a47d785ea05d414047d18666323a3e2c3ff090a05523dbc10305f638d402147958d12495c08387da8e370f5438d478f86aa022a3c5c1e103be007493b478986c209b23c3c5d70a6e16fc260477f80421e0c22b8c948ee70b4407c4771805611546108be110b616ac25583e3012a124420947678b4a12fa3aec34d0e9d1d461e987668e8f01c42a786430b391cfe2f887f523363844003836317422f8239ec5a70abd078e0f1833e8cfb0b74314867c8e4f11848ff471f878e078238dc5b503b91c5e72380468e17138c09e456f8ee215bc2ca87111a790f161cd83c501151bd62ff8cf48dd3190414484850dc319bc5c346a98cde18e461586551122228a118c019005a181411b8c8304a608c41e584948c8f001c31bc47b0c47067423e462189ba0afa30fc54109b202522efc3ff0b6d176e1e580428bab300c0dc91e08b9b05040a4853f01b9170e01181d5028116ee08985ec8adb16d41ea8b890ed5159631f8dbc81d318fc25180e908e9055e33781570775152e26b845f082d07b62f88417092e07b2297c5330a25146e2eb85c9004e008c28a44c98016034225dc5550129069617e82f9034a0e6c045421180da16da000c0010421078e00081e2892b00046aa44838002335a147c001051d11be0008f008177000405d442f8002220a15ec0010579041e000810680a70004029442380023bda0b8c00102e110460008eee8817000477441f7800207da1fdc0011a490fde00089f287eb00042e143f380021cfa1f8c00117e50fae000848287cb00045c143e3800239721d6c0011d3d0e5e00087468717000467d434f800238e218cc00107ed0bce000871685d300046bd42e780022ee2163c0011a950a860008d2e852300046a4428d8002346a111c0010de907ce0008d4683e3000435441ef8002353a021c001008507b600083fa838f00041f9419d80020f920bac0010445049e0008126812b000404a408b8002022a0b7c48d08f505a6000802708763bdc23f412984c2234409482c682b30cdc1a7413d8126398a096c1d71a01041607c87c70f29037e0a080dd86ae0592054c727087902262fe91cc80b7179c213841680ab17c42fe8455087211dc20b402f8bf230da000c42301ba3c1475685cd0baa00bc02d85650002037406f828d0f6e0d9c38f854b0112016c06e871f0b9a175401785650002176c02a851b07c6037c1b3854b051a1edc1f881f303da07bc0f8856d13120cec05484c9170902a602d80dd0e3e17342ea802f0aca00042ed80550a360f8c06f83670a9615b4054801b03e607b44c48ee707e20cec14687b703e205bc0b6813d17b62c5c56c8035063637a2044c3e3005e17342ea805b0aca037c00085db00aa037428d828d07e207cc0f681ef03e22d0c6048ba5022e339c19d82e1131233140828e1c80b7000479c81ef03e6071c044805b0002176c02a85cd01ba146c14681ed03de07c441d894b12da04644c5405b80b603740f781f3038e0224701806906de037401780891e3211cc7874089851a016c280812d077212741fe836f03de07cc0e3802f08fe11ec2a4848102b200bc2ea83eb0ea614943d6836f0002176c02a85cd01ba146c0f781691cee3d5c0cd8089174e191c1df4169805e17541f5875306de05a42398e6c82d317341f18001005e1d9c2ed805501ba146c0f7819b0fce2ea43898ba682b338642398e0e825b07bc0f981c700d2381a02dc1ef03e6071c2e683e3000200bc3b385db00aa037428d828d07e207b475f8ea702d2016c68689890676187a02dc0dd1d4e0ff40178ebf06de11cc75a402f9d5a016c0f781f30816071c01780010bb601542e680dd0a360a340f68e3b037206740ac812d106a25b2096c0010bb601542e680dd0a36102c0f781f3038e00bc71d819d025a056614681b908d21c341fe850102ea14c41dc84950dd21f3c24e831908fe15241d68159033611ba0acc38b03da07cc56c81f1162e00d4297828d02b21f5c8ec836a833b07bc0f9840b038e00bc00080dd1e2a0ff470b8e491ce6066c0ba413d851a1edc24a412d81ba3a9c41d81751c65046e21c91e908f5037608d85f901ba17b408d80190bb61754341868909ee10443fa82e905e60034016829081bb03740f881f31186000402a85db0b9a0fc42ef83f507c618142fe833b04ea48ac09e87891612145c15a812c827b046c2fc801907e207c40f988c30c0a0fd42fe8275042e07bc2ef85d505ce04f4435849b001a10bc2bb413d823617e400c83f103e207cc461860507ea17f413a821705ce177c91583e30002015419d80dd16120ad40068437025b067409e40dd800201542ed85cd0a2e0c5c08d85f901ba)))) (q (q (ReplayFast.packedGroup 6 0x333487990f121da0c041ff807115de3e4422b824f087a3f4424e885f03550b8e10889810016179c2f889bf0bea2dd43ae82e307fe44748908c5922350b8e5ba87e71355093e2f384571ab62e3429c841e841f01c41ff820e8423073c00585e70be226fc12785f10bea08443f39025201e408c810875d205219bc39d8ded1542123a127c1cf0016179c2f889bf0bea093c3ae810102060fac3f3866705c642cc4d389b321e50b8e2f8866705c6333485890b704820a94337873b15421ee2171c06d05c63854638907d18b2317a171c06d03721d2c82482e321e11d2e33789bd182e1cec62f90f68ccf44a483a90af225e31e40dc806d0e7627142db43eb9152076c2d98440849f073c108c5f50bf217a48eb8b9306fe0b3412782b4839f002c2f385f1137e17d42fc85e917562b140f882ab055e0fac08081cf0cce1d74108874b0bea17c44b389a7060232bc82489d5208d269e8958bf113aa41e24b3c5f11426269c0dc8bbd0cde31c23a5c5f50be2259c81242118bea17a42fc8ac503e20aac15786670eba2eac08083eb053e002c2f385f1137e1d2c1088967a04640847f8902906022e2a108c7e7042123ae1b08dea82af18e40ab474b8bea41e48128065093a128c41b911c8ccf2e4c1bf82f7064a0cd4643808b0e9623aa1f5cbfd0206199c5d585f90bea2b140f8829f07d6002c2f385f1137e42c418081030bce002c3378a130b42167c8c5849d12ce10f422b8f7e8ccf17c46cb43eb8016179c2f889bf0bea30ec4f385f50bce002c4ef86390cde000c1ff8a1318da412c67f8cdd022a05bc41b84b1093a0fac33388fb14ee22ec08487d312be271c18b811d0472069c54149e78bea040c85e49df8bea179c005859f093a10f422184570a5a091c0818f8493ab19bc0dc89bc934301a44d049c7822a179c005814b024613e421f8d5b08a6057a4e1c49110dd26fe4778d77087926ee1698678937319bc88341d98be2044c2f38a1303b219bc0dc906e936b136c23d49b380da083a1c4c3c505010b8e15282410712363a0ecc00b134e0b8c0ec83d1047526c614f81f086d3040c004827f06d22d7a4d7c64107fe26ae6f6848e8bbf18f403885de93530ffc1b786be85c70b8c4d383cd03b1268e1ff863d091d2686144868e933f01bc1b748378bce002c21e85e70016110423f831908f51fee23f87fb10f212223c0c2451ac118b675b862c8d6b20dc3c08ae700662cba357c6af0d6a14f469447998f320bf24cdc02b1df605223b4c7690d0a1daa09cc3cd0271265e167822504d9263616682d116bd26260918c43228526160168605002625e66ad845712d6177421e496b87b2308a4b3c24703fd20c60098830889b008c22649638b021d523bac3fd0ee9247e320891e8f0f01c42c745418a821e1a074c06f01d1175603685d482d312cc0b4412d8b9204b2262c3ff09891db62f7876c858f004c163495b80e236723b8c5f10ee124c61ad893092ab040c92c48698cfe21a242ac02b10a9170e07f85c28a9717c42a5494d802e3b8a0fac01103e90e961d083a482b304040ac45b58b6a3a3a37bc3fd0ded251637385ad0dc504ae2f38021087e003402e812b034d228627380571d251c5e00580090df317f438b4193882e17ec45081930df2172475983128ceb002c00480d5019e19d44a28cfc91732324211485989ce03da33ac00b117234021d7c48d0d910e1e1448c1a86d30b4469f431d89a2183c33a885908910c0e1d78387063a0c0c1b4438b87160172367d2330d9e108a4a4c50901290e2e04a853901f203dc16d838a8d9f3784246841684cf0f542a286cf04cd2516271841692830ffc88f41df8b520f1c0c581de92731cd42d38730926b359c3b5493185aa48822bfc57f0b460252496c5a50aaa12ac04a49238c72350a163c463030214fc02e429183de123424882c7052211fa48fc49f17ee30523dbc37d0fe21edc140430b86160c3c0454915801600242ee843e921b138465c49098cde110c47789d70a592416031835d1975240e0e083e3083523fe081868706fa0b9247cc53d0e4d0a8e18b82a291e71c2c15f84e7082d23b61b0815c8e7f00b430282368dff17f422a85f10c5a1bfc37d853d0e7d1d263a4849a8e2f115438b48e987fa16da395c289090a23f22b7c4d30add0e963958914812f0e9404b43f780320fda464c5c90bae145234cc3010d3209045d188c883db005c0f648e7895e009c228843a91c3123404a48419b563b8c8d184d9108123761208bdc91af14f43038d2905f12356152859e91a30ff41df416f895605ba467c33f1a520bc2463c6e70dc60f246e84799859208ec6f383c489fb124424684b10446180427e8094813f027c3cc80a090bf217c3d49168917f00643fa46b38bce17ac35948b989b2139c06748a18832064c27083e28d4b17a42f386e70d4a0be23e7c4ad08f51c5e2f8843f087a152c2f885dc860b10fc182843c873f16cc06588e283d31c5c5b2839f0e81079e089800c83cb008c8c840c389ba030a098c1e903ce07ac0f280fb156604c455f42a385fe2aea090c5310f9e0482092c2a3024a1f563ea88d485870c94161489f8612010a44cc06f0bc9224e03380d917f614c2447c689107d220e31f83be8adb15b448d4171873605c22eec5ab090511762f8801308ba30643c185dd0a6616142d5854b0129) (q (ReplayFast.packedGroup 6 0x1a1420887490a310f5e1fe83ff22020f5c1f5c29121950f5e1fe910907fe440433082bd00061b0c40087b10fca3f5414486cf07ae146434283eb190a427c2d188b90a2a2102367c3ff07fa270c88043d7857a19841eb868919090f5e367809b07ad1b3e1ff83fd2202157415e86cf08360c6420c43d787fa0ffc880855d213e168c88486c30ffa1f947ea828910021ec43d080030be2441c1eb919f1f32091c3f68535108310542408817a2ce410a3f6c3fd07fe440404a88e10f9e105480a844319c51f961ff83fd220236ac249886f038e105420b83d78a660f5a361c3ff07fa44043618dab092616ac23e886f038e105420b81ed1172108c04d87ed220e13747cc8e3f11e11b0e1fe82bd22161f948844661857a0ffc1fe85e309f21d5c2d6866122024424297910b221a144c6e385190302173c29b90cb0e9217c488386ef0d86292446688cb1122462c40b84150902124c4558fd4902f0ff400b87e59faa30bc821474987fa060486583ff2202000c8d1841908263f5400984810512410c7cc8c2f10021ec48b388fd213e40542ae81e88e67002404d84188db30e8c1f646b3833625b2330c6d923ea133604d888e89770ffc1fe9100857b17d434085ed057a1b642d6893487db3a3414142bd87fe0ff41f691010bea0af400b8840857b0ff41f684a50d023f5424584bb099a1a041f683ff07fa44042528fd509162754289879d057a11ea27ac661140d0af634081c7057a3262266c68107da0ffc1fe9101094a3f5424585f52212410c25d8bed0826275484f84f50a260f8c0cd81af08f61e7426d91070cde264a25dc3ff07fa440447085a316b5122e1fe85f52212178c29a85370a66104c35686b30302120439c82ff0fca432a1f6c68107da175c29a85370a66122c2fa8d0f0d5a1d24209448b87da343c24584310949122e29985370a6a1a042fa81810d5a11fc1d2828310be0a0207ecb7101fa33f41f08cd887db0dfc1f644378cde257a1f6c3ed0b462c4a1f6c68106fe17d425d88170e66174424b8737246a158430084370e62122c1f6851710be03fc2664733812a15fc39944bb8e6e05bc25d4a058bc60a241208b86940717f461448e1892223824ffc66f0336264a40bc5f50f061a0425280d307b610ac3008431086e205c2098577082e002446b49fd88f624b423e47038c121bbc3818aac93e71d644a349eb93be241a4c8ce6b2089235e13883ff1fb6433c88c90ed0482274c4e888d713b6182c4eb85b91222277c03f899101a1241e0a6890693cf279c03d807d13d1279e4bf807f12e1277e1ff8fdb1f3a036480c49d58b4611e62d584788fab066c4b942d192ca1c444b4412382461f54362404b8dde2652023c0471182033c168804a938f00ac2598855091a10ec285809485c30e9c170445b8bfa395422d843e8c33186414046298c523b2a1cdc2fd07360be2405c57f08fd1b1e18d8cf110161b1a30ac2450c29116e22d8094863f106418f8416936704044474389813622a444785628567212c29d809480870ab41598043071126ae038806f1f5502461ee83e106ea02424d4c2ab06da022a0abc75902ad269e28785a52495267e321848e840b0cdc10248d98c7e3faa1c0c3ff133d0d1e04d80111b59081604d83470b7a344a0cac56717da081204bc009070223645f6855d012e06524cbc2e706ea12224c0c7791aa611024b3c09b0ff124c618b8d7903fd1c7638e8c1a91f700a419987989153026c2f48b3d0f6d1e6604d85e90bce1e6417c444f844e10e401385fd0042113c13a40a98bae172405488c8878b0d6c1e240938126325a42fc3ab1d1920de1aa89968fdf138c07b425185fe0c04128910a8e9736ac25681128a2b14d428a42e387c20b8a39ec93105f11bce2f38335034917667c690050cde3f3c07b80d912761b7a1f5cbed0aba31320d2c02d0592026c2f481a51bce0be21b4c4a70d3d093612687ef049f0c940454211893e1a7a0e7c5d9031e065c2c1873c8257026c1d6410f801600243d887cd010a2eb408741138136468c4a68dab01e3212c29d84b50129026e078809b0bf22df2078c09b0bf234ac0b381cf013617c42fc90d30de6433c1ff807106d240145d590c101e23e341b78245101a11cc5f5821e81e3044c08a85f90016093c108812b019a31ac13f80f1053904ae08981150bce002c0048457087a3c2409543698226059c37985f90136433c03881b90016179c08a80a707d617e404d90cf0be2434c0e785e7001626fc33784a311f6476c1b446f38be217e404d90d30226073c4c08837200a127403681b911f60a7c15281f12181044e04d85f90226432a1b4c33901ce303a0ecc0711351073e04d85f921a9026e0e781132086026c0e7811302a70404836409b839e17d4089910b039e044c88486f3039e17e408986390cde054c3a58fd50136029c0ec8b63050a0da23a5c2890de6073c08981d9912e1ffc44886530e7643ac5ba910e82a71bcc3378301022a054c0b381cf0bea17c42fc811317563194562901503b201b40dc868f17aa0a148f182808de7073c2f88113220d054e0818113039e427a01fc153007d199e03686f28bbf124c20a42e385b606b2108c5e70016002422b824f087a2a7c095c12b025d073e2f882111302040c0e79129215e177c88c41cf820208444c081cf0bea179c00582e3207e) (ReplayFast.packedGroup 6 0x142616e867d1862324c33c44378c9a19244fb8ab105aa0eac3a786d50ea510b63378a04885701f44c9434d8cb626f219ec1b301150af6558864914b50a3e003841683db06e435941e191a61f4c73540af806a251a022c23d01760ffc1fe84f922424404022845d08aa3e74057911f1d221d640f0828f002e07b437c850f005a41c436390ec851f277c415894683c31154526845d0e2e17f40139191087a188425789470d8600d43ad8968815f0ffc1fe9101008a11747ce84550bfa446c05d91210a2241c482281a7029a02bc013843d0df21db42578019223a1b0c867873b06021bf44b2834d062a254a057c04507fe0ff488084550a1a07b4288845d1f3a277c41581e0808b0ffc1fe910122320114057842d085618a40f1c3ff223e446c05d8509224102be1ff8045223e446488d80bb224202bc88e8d8d0e761bbc554874d0b0e1d3c0c083e7051d02be02283ff22320ff4880823d0bea02bc21b833d03c616ac21982bd0a2e0d8425785cf0a6636620f1c3ff07fa440421e88f5000e002c0f18270857b0ffc7ce83fd220216ac2198361057a15840f0433d847a0ffc88c8045015e10dc88f911b07fa440405d91210056143c21e8361093a005c00c8fdb219e38343fe88b50bc619bc19e443787fe011488f911922360ff488080bb224218141388e91199210da057c5f507fe447c88d83fd220202ec89084f9002626143c190ed015e143c24184e10a133a4421bc66f0eb22a92057c3ff223e41c43ac86c6808b0ffc1fe91010c0214442868509015e011421b845700260d8221bc3ff07fa4404288850d0a1202bc02290710c02446488d8f9d208a069c4df814d086d174633f858b0d5a1bb430b88a50a371e94640904486c317d44b58482857b20ac16d801712d603ea0f0c3ff20e241140d38906822f19bc49d40458bea0ffc83883fd2202001c010842d004e011424184171f3a138c24b89eb208902be1ff83fd2202142428685110c02446c05d9121223a1cec462811703c200b42198021004e09d480c83e9059e0b6c3a78a0b128602bc53741e181760ffc1fe91010c0214442868509118a045c88d9121223a1cec88c89bf0cde2a74550874d0e9e17441d381e114250a3e2c5874f1ca20fa413b41e187fe0ff488086d9223602ec890873b0d220784147860b1542161c53b428f9496161c52041e187fe0ff4880851120e2143422b91e71f3a0af44ab828f12c9045e1ff911b2242447439d907122320ff488083df07de0f9c1aa83610e9e28b44b28aa9022e27140f08027194e2a843058a4b08ae3e7415ec14d208909f691589d905ba1cfa05dc3ff02f60af488c80bb04fa00b4302911b137e19bc28d8c2309ba12bc49d896b0ac3005c00989de8a3702ec13e85610de602ec2b0851104fa26140bd83ff1f3a41c415e9119223619bc05d827d005a18144df9045173a05344af42bd817609f4016860502f60af42f88c210b5610bc57d84be885f17442eb842e84fb09f41ff817b21da446c05d85610a1a146c0038021085a3e7424185f10bf2446433b82710cde09144eb456181760af42b085fd0be21b0c22a8ba107de0d8c6fb456187fe05ec88f911b057a447488c8d8d0cee132a28dc68507fe05ec05d851b01a6446228dc17b07fe02ec30091db0d0a43b488d85ed07fe026c2fc9191219e3f6c1448d8684fb0ffc0bd90ed017617442eb845104fa144428d82a52032009c1f880a88a370ffc0bd80bb04fa144483886850c02446c2f184f90ac2008428d8f9d2032177c88c866f0f020914406880510121f4c44481350c26199437687570dc60c5c4c845df81a602ea2b0c0bb04fa1444300817b08a2175c2e883ff22360af4054849d09ae15dc86783210bbe446213ec5d70ba202ec15e827d0ac217f42efc5f1085f13dc217456187fe05ec88f911b057a447488c8d8d0cde1bbc330427d87fe05ec05d85d70b92145c01585d1057a0a7c152901907e2230461185610bd609f22d1c5a3153a292430789da8b47168c4e8860b13ad168e308860d148d10be22884190826001c26b8c22882329e450b8693155109f6642827d18c505ee0bd80bb02de10bc05d817b0b4610440b786d9057a1a3436185350a6614e439987490aaa005c2ef45558cee03dc2aa8735148e257c49d80351f4a1bbc7d14555a25640847ef8f9f01b215523a4c02123611cd6367866f0dde44c22d1c16f004e073425987a71b361df40b485a30aba36ac2f389c7184a03f2208c0bb02f61a340b786c30cee2a7420880950b5616b4535865b1559104605d816f02f61a343618677153a1b6436784f90a6a14cc29c850b0e660604524896108220eb461280f7127e00d47d0866f1f3d104639a907521a640843a4802d004243bc7cf823f08211d260069047002605347cf47358cde183c5f89077105e43c4016800d2092004c0a68fa08db314344a446cfa26619bc89646c38bfa11542f8862c8d1b05bc29b842f812a168c2174661941226ec54e4555925e1a44346891918fe250a208cd61063632d20bdc689017615540bd872f0e6a09f430083d7899a17b20bdc5550b1611f205dc2bd07fe0ff4880910922160f5c00b80191faa410c8658289185e0c0440087eb0d9e02ec2a4855d213e06bc0cd817b12ea25c41b386d881770ff488482bd22161b3c1ff91010cc23214669847d0176))) (q (ReplayFast.packedGroup 6 0x3e7c86982a50607036411f881a84fb03dc138827d1f42408c8788fe101b20914488427d80061764337886513ad096e0d084b111c2135c207853d081a13cc00686c3086a35dc13e91c704b509f60d0840f001a10d420691aa84bb2ab4504865d153906860a384770962088c470849100161c5c39984fd087e35dc29e84f30bd6096c642876b07ba0f240d0425ba26a44bc89d84cb227109464c5899d0d7626520e3c71f03b506960d28aa0828f123424880af038e0c6423f40bb815e0c6405d8491038e11fa05dc4bb015e10942008403184a14d4221808301760ffc0a386730a1a1b64470858b1f3a4464890911b20e205e44ee85d10e7644720bcc247048a433c11890ec828f02bc212831908fe051c057848107fe44640f1827d19360c0a0a3c3ff0926446433b81e2815f020c1ff81470a6610342078585012a17740578251092612ec47a86d90a1e4464876911f20e20c6c33b85a31a52289c50e860f139d018600e806082470ff4883825d0b46301c10a40af828e161429980950b5a103420785dd0846120404180bb09f2096c47a845d0bfa384436c850f062619b462286ed08fe0ffc2f19121223643b47ce911f20e20c6c09186c502f202bc46687110ca1096e1ff83fd04a2124c8804251828e1614206840f0bba108c23f849a84930e843a9414787fe0ff4124814704a247fc0038c21220109460a382490302120412888f504b60c0a1a4c00709050c0e1ff90cf22364464876842d1fb5096e124825111ea051c0c083ff09f2005c24c84190db2179c2fa843d103a0084867911921da447c88e907110ca20ba128c4bb028f124c12481810902020c05d83fd0bc6096c2f891ff000e3084821910f2212432c7ea8289101614dc0a382510bd6122c51c873b2215096e248849304920604240825b101509761fe825c84b7020c1fe853704b6097688483032195096e29c8537010602ec47a86d9099e3a4433b85a3225e3e7c869912d21de1d6411f89e08493060404183fd0b560924470853704b6432c21884330d8626fc2d190d284b716ac470853704b614e424884930902020c05d825d060610c421986d90a16133c4df8e910b4644bc7cf912d20ea1d64823814d12d10c0e1fe85e31faa441c14485a30cda301c5c389e50c2227c212ec537010602ec1fe81470c6a10c42fd890d221e3f548868e9105121d644fb425b81060ff4884843108661b0c4df85a3225109262d581810902020c1ff83fd0bc6433c880911b086210cc12485f506c2005c63b8fdb0b160a2412d81890ffe224432a866d1c2219bc88c425b85fe38f2124c3ff07fa4404218911b017644840c090cf0b56020c88e873b049202543a68537028e27745258aa90c224462124c48107fe178c24c8fdb051228e418090448123024417341a787c20b3c17341a59562196c5374179926e00d452240af815e2932098c64913dd020e0228179052205bc75981a5010611ec23f83f30afe108c37f8c2504e1020e0d2804502f205bc75980830b56069c28b86ff0261069e212843302de1b6427e884b082504c60bc8045033e05bc0d284250bba004c148827103e20b3c13b835b06c60f9c1578083034e02ec2d58d710966304428b85cf0a3e14cc3a9874108261ac42aa899502620fd45248aad15522a54208893f142e0e442b741a582f2011414885e7013617c41248433001a004c13881f11b860692124c1f307e60084138419f8256005c00684331b5505e60228291008a0ff411e90cb2212020c28c8b610176000c47f909f161616ac2b1847d0902124c7ea8e0d051220043d8881681671a1c66d4083808a0ff404180b3049244240cf83fd219643ac011811502f2427c68a81d5232220e422682cf106e1e2409f4179847a000c1fe916f002e004c7ea90431c1a0a240cd87fd100245243d887eb043e459c14f84810506113423e8367036e15240bc424981060114285850f0966238423d40b38106008c022819f01661d2c8c840b3856202ca0cfc2910089020e1fe825d0492067c87580290105067e1fe804505223f54884823d219638343fe9149043e0a7c059c27f18d62ffa041c25d07fa09247ea90152212045411e80030436067c09483f704b63e6441590cb01b2383414489130ffa200414e87a1236a1ec45288c6b073a00ec0418919053e20dc4908349016624740b58302833f09741fe804507d609741fe91070a1209247ea91090176443c022823d0bc6383414487fd0ffe222c448866f124630ac329848108861cec4ea84132216067c297450984ba0ff41248fd5221202ec887823d0bc617d42f885f92216441c865873b1c1a0a243ff88910cde194a23cc029003a09c2124c045049200a400e84790be217e413844798926191c4a64249808a005c24980bb001a49dc04d894d1142092404f84788493005c249824908f9097605d80450a16144428788e1005614242c38e9104ba10da314c09b0019097612e802b0a12177c3ac866084bb00ac28490270d9e184c7f2825d0c523e9212ec25d14a51986015912f0cde294c3098fe70cc2097600984570efe3944608825d0b1210ae215893a8cc33f9c8148fa70c5320ac06c893a8bbf44cc3ac9134886f142452d8aa5086e408c89485df0bea1e0c7d0861310563f8406c89468c2704ac8c845dfa2661c0c89845878a2217f407187711761) (q (ReplayFast.packedGroup 6 0x1b2457280c7034a038435c8601023619fc085902320521cec812410b821604e4091892a82731dbc1fe81eb027229a452f84d50ae614848e240e181c2042209cc0ad0699042e4998a63015a26da070c10b01c229a2085c10b0247196c49d410b815a03844de4109a0521d6481340e18d9e196c53186c10d76287c6948a6a818f29cc55289c9128e02b4060d0230cde408205ec4390876179c424409791c2088c21c843b0bce001c716403189260ff48848fd502ba0ff401880970aba2954887855b2212051c24085e3208602f43f8837d11fe040c886875105ca1a0c885873b0cae2a2c5588999115e1aec44d869502161a5a05ec1870c31025e1fe909f006215248848491092600740a384810bc6025c38682b714aa169c2d480c10cae27d44e288af109e02f44cc816b0e4903061fe909f1faa000c82181af0336459c4ce87af0e2620ca04bc3fd0a923f541ff80030bc6443c4d9837f111e41b40c290430336459c4c1898b12f61ebc3d885990fd222c40bb86570caa0ecc0dc838d098e0dac41e84a8806311fc00ec493003a12d42d985b10b8e16442e2816308ee051c1fe8097032206bc7ea90152086427c0cd896d133a262c4c781b9037e05cc4bd80310e1a03041d08755018e1ae412886c10e8a1a844bb8975130e34a41ac8109183205944a540c787fa0382018c19b12da263c0b9897b133a0ff48878759049200c204bc493003a12d42d985b10b8e16442e2816308ee135c0a383fd2212405404b816701fe34541c1810514aa443c0918401018e30648838d770cde2a440d08aa0818f0ff48218f9902be031a091c3fd02ce345407f90430016002439985271f320c8c063c14d05a1025e1fe90431faa026c84f81af033625b44ce898b131e06e40df817312f6025c38680c107421ca43aa85ed018e038628388290ebd031e4c5899d0136002412886c10d4225dc30d84188183066c4c5899d0e5e00c4342868104a21b0463a8976812f0ff484f819b133a443c3ac8a550063066c1ff896d133a263c4cc81bf0aa100760b1847709ae051c24083fd0926124447091091faa025c01891070282007486581511f32004c23180c100360474006853f0e6503060b184d70981007628f85f90032358c06084630302048c29f8263023a03e43c582c707ba002c00e8741038d03061fe91071faa3c1c78191091f32130406580c1018e35dc12e800d0cde2a445418aa51276165435d80e1221a140c37288730272211c0bf8571132505060b1814709ae11dc24988e107fa00c488380971faa442428f848107fe05047cc81512196358c26080a71aee19bc5488a83154a26f454e859507821aec281855110f621b455081a9120207443af816d0e1a159c4c941518bc60a2412386e08283058c23b8493092223841fe8fd50026118c0a0800d003a006c0a8906c82830504470403189ae058c47084610062004c60c853f0982006c08e81410019047606080c700b900c60a381630926124447083fd08c2410c30480971faa442428f849d09023e6401881b7023a021c80a80cb03aa41b40a6826706ae1514476863486af257c4b4865d12a1099e486827e810f000c1fe80d9016a1ed43d4808702bb0a14144828d219504761fe8f9920863f5484f81af0336262c4ce897d0b36047428288770d6e099c224411d822a05340ee894b07be0572018c8e108c2051c23b8163092612440a08031032204720a0c49109260f84399411d87fa3e64821814d022a3f5484f81af0336262c4b6894b023a05741ab8976812f058c24983fd028e11dc24888e11faa0f2404b814120da410c0c8909f035e066c4c5896d023204740dc894b12ee40541ab883902b907b60cd904282a340548218191213e06bc0f6414387fa090412390eb0f0a3e620a0c3fd1faa135c08a8031220e19dc1ea83fd0886118c2a18f990282050c0118029062e405487580d9048a05421eac3fd022a00c48838fd52086064484f81af033625f44c9860b0c1e26544b78d630a8a11e40a0403187fa3f5428f860908c2410c0c8909f035e066c4c5898f12fa164c28288770d6e112c224803104cf134426989930b72242a04bc16309ae130413383d50792031c62e80970019099e1ea83c9028e135c0b188e107fa246c38d8023019616d43b4830704ce388c41c800d220e19dc00c840504e2168a1e4c1630926051c23b849111c20f241f083d505710f860b1814702060ff4821853f1faa427c0d7819b1296262c4b6811902a50f2604d800907fa147c3938419220e118c30f85431f32410c1f0816707910f861ff83fd1a2a05344ac895d12ae25842c9856b0aa621f4438887509da1bbc28143c987fa3f5484f81af0336252c0a6815285a30b444ae439d8dde25821b0c0d9120d058e258814702c6088c2df41638962058c47041a18e222a920b1c5cf03421c3425984b109ae12740a384930446096c6bb836101ee0c4c2fc81811ac613cc3a6838502c50e4649d89250c1624fa0b1c70d0ec60e740b18fdf1f3e44b406c89f282c7168c11e870d073a0e4487a90f302c643c21ced0252046058c81343918bc60a946b08809026a19ac65685de86c31d24399853f099e3044461425b97c21b0c00388f8834312cc25884d7028e124c11185bf0342096c0c08749062647fc18cc00717c10c4e24e80031aee09f48108fdf21de) (ReplayFast.packedGroup 6 0x74029811b08f6136c08e843f0cee17c4209842308f904762fe86768237014c0778013002e0064004800701be007408d8c21087a179c2f5860111ae104a08dc11b1861014e0778013002e16e400380df053e0ffc1fe805321d20a9480980d1019a136c070c5b30971014e0708c3100a5038607780190026005c06f82d901c103be00e80ef082e17c433c811b85b236e2077c0ef022f115447740ef803a139406f88ef1a7219ec2a6802f169e03861fe90eb22123f547cc90cb051208fc4e540df853e007406f80ef01c2001c11b85ff022d0386077829f01be007408d80e1046e17fc47740e1803a03bc08d80e1080e009431b411b882e17c408bcd7708f503be14f80df0e7e12ea070c41b0be223ba06fc01d0cfa15dc16e829f0cf217c412f8417002e024205dc5c50b8e13da05ac0090136105a057c4530f06008472885e71b5102a63c185e71ab502263c18457099e17d42de85a280f7007423e4053803a11ea022c0450b7e09c2025cc9b0aed00f606f8148803b0ffc1fe801d0096440480c807b007a309c87682a5003a0ffc1fe9101007a01ec5f080070fea16140578089009612fc2e385b100a6250443484f680a701ec00e83ff07fa440401e8089015e012c25f85b10ece2f8400387f50b0a17f422a87bf20e2309c876849d2032300c2ea8809215204d41fc8383224100f6057807b07fe0074025901907fa440401e80131ab6115c01085e70c0a180420c80531b4243b488f82a50152450c601831720e2040420540a9803a0ffc1fe910100f600f422b80531ab6012c30290ed20320a9424e9119101204d4656911a807b00741ff9119007a126488d80a9016a02ec13880c78bf2351205dc23d00f60ffc00e804b20320ff488085bf0bc2110c09388a1093a16cc615866f114624ec4de8135015632b205ac01d07fe446c7ce83fd220205e433789d6815302bc33b403d87fe00747ce911900961fbc4ef80a9007a0b7466340a9803a0ffc1fe80a9220100f602587ef00f600744ef8933017610044978521080a100c221893b07fe3f6c7ce911920323c8478e83fd22021204001823d007a1eac3d187a5058a1eb48ee88a5010a185c2ba8395018e178424e819d016a02dc49b8597077a05b42a9888110fa208c43886f109d9031e11e801d07fe110c7ce804b13be00f43d2880d000612047ed87ab050a206487640bb80961fbc00e89df12760ffc88c807b07fa44042df89250722183c488827106c617e400c818104ea181c16a8218815f01ec00e83ff07fa440402584d7092e137c27084e30112014c88d911913be045a03dc01d07fe0ff4880804b010601ec24b84e109c6384409791191f3a277c054c179122101ee05d8455015d012e05484d7003a0ffc1fe9101004e12dc03d80af0b7e2f8421f90ed2232179c300911f0096031c04a80ef0302309407090cf04e219b443285a30eb6253a077c3ff07c614f429f839d223903861ff911907fa44040c08c25219e09c4432867713ad031e00e848107fe12642c2911b1fb606043378a05219d012e06383ff003a02a41fe910100f6009c26b80af208a2f8488c814b0b8642a402584990b1a446c33b89ff1fb5012e00e83ff07fa440401380a909ae01ec0578be1223216fc876814b00963e7412280c70b8642a425b9045012a03841f18d0f03023f6c0d78271033625ba070c14b018e00741ff83fd2202009c03d80a909ae02bc21f860117c2447407087330a8e05141ac870481c300741ff83fd2202009c05484d700f602bc5f09119087e180488f86ef0b7e43b40a5804b1f3a091482284eb0a7a1a6452489db219e00d449f8621027a03bc6508b4a809700741ff80c70152135c03d80af0b8642a41fe9101096e009c21f85e7208a180488f8be12232309420f858507c63f6c04a81af223a066c29e804a818f00741ff83fd2202009c03d80a909ae02bc21f8601223e179c5f09119096e41c40638013184a16141f18095223a14fc29e86ef023a2a1c4b081191381031e1ff801d00f60ff488080a909ae02bc2df90ed20e2009c21f8601223e0c6c8228be1223212747ce8245029a31bc40688090f4a1f4c09a803b023e035c0db911b197e033203dc01d07fe02a41fe910109ae1204229845708aa0fc47ce91190932163488d86771fb619bc4c9807b047a05e203dc66f08862424354862100f624ea054c01d07fe0ff4880802718424464054844309be115c05d8f9d0bc211048768601048a447c063907119e2146c40640c7803a0ffc1fe9101004e02a4202916e815300741ff83fd2202308421d80a90a2200741ff9119017613840f140a9803a0ffc1fe9101184210ec05480ba815b008c4034097804e10ea029c021087500c63378a06803b00740a38493091a00c40448677012e100421c843b0c020084013847f01ee038447080530b52156408d80ad154a031c08440ad8d9e03040568a730eb2177c091c66f225d02b632d80ad1391046e495893b0cb6251a070c4390876008401380f70056180404485c709e614fc29e893501c2042e83a90211f3e3f7c1b0904681c310ec01380210872180404486770bc209f42d1828d0526113c12e873514d213d455240bd839a16a405e40c794d226f4056893a817b19d48bf40978062051c00e80bd08ae025c2e38591091a022433b849308fe169c2d4855914aa))))) (q (q (q (ReplayFast.packedGroup 6 0x191c6d74033803a11ec01c8033003a05bc02a8007001600b42148c690aee105c20a831308fa17a442584ff183a0bf202ac05b096200e4019801d02de01545f0808d0c2601fc3028c8f059216fc6ca8d0b08a6025403d827707ce0d8c372847d086e160474680cd0bbd0236019882d00ff01ec02d8be1007205bc309831280b700e4019801d02de014c041819f084a0bcc41683131c221b0c1a88cb90eb627ec48b86b513c601fc7b54039803a004c3bf80210152016c0418119025d00ce00e816f00aa014c01c8033011a005c27f8c69226a159c8978677019a19bc50383cb059a3594309408d803a00e402a80331f4e40a40b780531fce03dc06c8917011a0894068408d803a00e402a803302de3e9c8148fe701b244d402980f7122e347c7088123127500e60098783004218a2019c0c300aa00e401686050216184c4c080f70066089411880ef1a3e3844046878d01b90236046893b128e1d6436740ef844a08c4302802d130216fc2f08c2708a62b8469480dd011a24cc49f893b128e244430686bb225903760938f9f13c22a943068aac811b037406c90210212023480240dd9fca3f7c7e78759011b091c4f0403380721814016810b0c2603dc06180551302014c5da8033141e245c2df8c271402042409380d9113a3f9435d8a08807300740f780c300720f2c15a83ef059a0cec140802b05de184c08f403980a600cc06e85e70bfa0eb40b7827101ee273448b80ef023a03647e882451fbd00ce061805500a6020c0cf8779011a27345078951024e00cc01c891710b227e2093c7591f49030e300833501860344097807b01ba067c36b811f803a11ec069816f0625037606180d100f604bc00e811f18d203741e5847b056a05bc18982950141047e003801702162f84189844081bb030c029891701a2273403d812f003a31a408e8037006627e44a8845301b904767c88f9f04823e32061c01d011e020c1aa88a105b602a42bb826c811f007408c80210186023c0b780f68187030c23d408f8232014c4e68dab00421f0c0298a07033e28040038055003a0ff425584291dfa27e404785670a46033418e41198c26042c3b987c7005e1dda085c4ab1845015600e847b023612ac02a817b003a236c0548be10c260c4c2df845313f9015600e8bed02f611ec23e884b095612c449682b30a7a14fc08c8d190236116c0fb86770bce16fc00e80a9129a02d402a80c30b9a168c085411b8016223a08cc01d08fa11ec496853f0a7a12c425582b310962fb40bd805313f228244a881190236001c0108efd183a0a0a08dc17b003a2fb423d884b095612c402982b313f211f4496853d141214fc4a886130233014c500811b005600840ed80f7134a245c08c80351ef5046e029845b03ee046c7ef90af035e1f54823411b80a6182c3088a070386273204fc017013d044e1d08408819b007408d80cd0c96193c52940cd803a295c3268aa08157137423d408987460c541f7829c80f700740f74053811200741ff83fd220201ec0f7805280f701ec04483fd07fe44040899109053e007480a847b050616940de81df09821374055865d0579014e04483fd219601ec2a4805322120a7c00e85e3019a002c012801b004643ac7cc906d047e0a0c13f8367050a306c69d87ff062e0c6c8e7910d111e0dd41a1910f02ea1c944eb864913a5033604483ff07fa440400e87cf219601ec2a4829f00060474875828304fe03041b382850eee03340db818b213e05f43f187eb23162f1c60d91070a9a3e6208ec08907fe0ff4880801d0f9e432c03d80530226442414f80c11faa0a2408d828318d61ddc14e80cd05aa074c43c411b803a27d409889e880f702241fe83ff00f64402089c08907fe0ff4880829f003a037e23e83a50505030608991908113030402980df1c2200741ff811b01124462060c01d1b360074060819f00a6037c708829f0e7e07bc23d816f0eee04bc18940c1803a366c054805301be384414f873f0182275c0f7847b08fa0a0c077816f04fe0c4c0ef829501f602aa08dc05301be38441ff80e122323e7408bc17913ad03be8078f6f048a4082060c05301be384414f873f003a03846cd80c1054a43c433790ee81c30ffc88c866f2235037e4d880de8103279c493890b0102244a055c053127602ac4de40df87fe037c01380e101a3020c00e8055815203440f7847d00aa09c206fc01d010602a45f0827103de007404180a917c209c42bb84510bf2037c16d82bf19ca0caa06fc01d010602a4068800d053e0ffc06f84c901c343b4152901881bf007404180a917c209c41ff90ed054a00742bb842707fe037c1cb901881bf007446d805307fe162488c911b10d619bc7ed842b14a50346003801917c209c2029c01d01be014c041867d0aee034405482710be20a3c5f040d1803a014c33e857701be0a7c1ff83fd01c243a4152901301de136c27480d1000e006c20b85f104e103be759805281c30074029867d016a15dc16e808301be0ff433c847b08fa17c42a684db0b4a105c209878904da001c1f1835506b6442c7cc90cb20860514180906d029a254a029c0df01de001c00b8013003216e402984e5022e03841fe8f99219643ac1fe8fd5053e007411f847d13a62444635807d1baa25ba070c29f07fe0ff487482a52026034407080cc822f045c029c0ef000e) (ReplayFast.packedGroup 6 0x5c687815f165a23bc33b8497082d07ae431814483c7009c37c41e1804e3082030c46500c1077e04a80de83b71a1c46382fc838f04040e341d1820e20320e5c28902ed072609c8bc5027d071e28883370d4a0e12001c003133d070e001871c807f000c01f41578006055a0dfc0030ccd06f6001884c835f000c46a41a9800626820d2c0031105068600183b6833f000c44941978006176a0cac0030ac9064600184728317000c0fd418780061c3a0c2c00318bd05fe0018bd682fb000c27d417b80061b7a0bcc0030d7905de001868e82ab000c0aa4175800616820b9c0030b3d05b6001852c82d7000c261416380062f7a0aec0030af9056e001857a82a3000c72b4149800614c20a3c0030a55051600185248287000c27741418006123a09fc003079d04f600183c28277000c1df413980060eea002c003000904ce001839280cb000c03241318006121a07dd0af01c20dfc18b80fb242d048e34285bb01ee038206fd093216a000c844812101be1fcc85490b7215e42cc4cf82410261037e00190a9216e190c09180df213e267c401800321660efc8c083bb22ae17c41088c3f02663dfc009877b22ca3ff2099c23f024d037e0018123216e42a432185f10d06427c06f8f7f00260eec1df915723021dec7fe9165042230fa06fc643022e037c18d8c3e8247000c85b90a90c8611740918f7f216608fc4cf81319006049e6c5903682471c5c22e8683022e3dfa071ce1101c61bfc63341218d120f5a08fc013004225e208cc0031029045e001848f100608fc49880de8217000c446410780060dba07dc2ff11b903de1bf810705f503be120808081c30ec404d91aa81bf08fc04040dd827e35040a240d1904e15da066c6030dc61b9c4a288df060e08ec46485150691032e0e588528193078461e40c38de609ba057c68301d60be435783670e721c8a055c0030e7e20b414f831709861c3c24e8b528133004c300845700420262030c01300c202a60ad831e81431804004800b013310fc4b5850d090502562f8879a811f11543e0408d840a0e12043c5d70935020e0018373070d020600181c880ff000c11f83bb079e45248c582210546217203ec0030fed01ee2f780da80bb14fc29d805c80b7033c5b8813b00190156001812080a713c402e404b80061ee2022cdd9032d00e62d88762806713641594031888e375c099401d8b6e000e018804b000619f445080328007007400183ff07fa44040418039015215dc022403380060ffc00e83fd2202012c0418039223202a47ce803100a601542b089df014200cc142829921da433c88d85e111e212743fe88b51959015600183ff003a0ff4880804b010600e4070893a80970ffc001804b1f3a00c41fe910100a6007402a87c300b631a4003856118420d4448b405b80060ffc02a83fd2202014c88c867902f20b4c4e6405580060ffc1fe91011c2244640708116809700c400183ff07fa440400e877f015202bc0978da10b5620ea01cc31918d100ce0018053003a0ffc05082850532361c867403180060ffc1fe9101004e014c2f1803300622f846108083093a39c4708403180060ffc88c803307fa4404029801d22360384656849d0efe3e7401c82ad056200c48768245114e275c221857704e100e600183ff07fa440488c803300a6446c656849d004e026401c403380060ffc1fe910100a6007445988bd23161e44019803900aa446447b90ed1b1e012c867405580060ffc1fe9101004e007422a871717c230842f88577082646442d59045095e433c1f18fdb223630bc88e403980060ffc1fe9101004e014c503803908aa17f45f085f1010618c201cc00301c100ce00183ff07fa4404029801d055a0ac4876821f047a00c4708911902f2363c7ce90cf08ae15da018c00307fe0ff488080271a3e12bc61086788007015401c803104f200cc1fe910900b60b347ea801d08f611f40f7849d0b4a0d4454f90cb053a0f741d4807b213e155c00180090026063c7cc81b70196405406c80871286192449d4003803a0f6404a8003013648bc05a4003893a00e401983fd00623f540298003001a063c06488e30f1640540148f99060643aa03dc05b00660ff48848039003a11ec1a88055059a00c40f7829d075201ec0f68fd480f700744bf89930c92266202dc03900aa0b34018801d075607bc14e405580660ff40188fd500aa016c57a803307fa00e400e9109019a0d4423d405b803a020202ac0390062007454f847a807309fc00e80390a9a014c0188055122e00741fe80330062014c7ea89fb00fa25cc1d4822d221232e45038649032a282a02ac0ab1cc500e601983fd221200cc1fe80311faa014c00e8039140e012c865828913c626d46034039803a014c4fd864901be282a018cdab007200cc1fe80312212005c02984db0a9626e4503403980660ff40189109002e014c00e8dab03de127426c83510a96432c05a9107064200340a1866f21d6089c4eb4031803a11f41fe8033002e014c00e80550072105c88485f11b56441c33b85a50982032401840558066007402a80c100f500e6019803900b601ee2608daa80b7007402ac5a508f500e61fe8033003a009400d90eb1f3200e425a847a8073110c1fe8033002e014c88488a7220e17c42308834806700746cd801d02de00e401980f701f60b6c04786130bce)) (q (ReplayFast.packedGroup 6 0xfbc38342d980e2083a169ccdb0f6e0f2c3f842238c56256c24e848105a5083e08381a4813302644474201895e308a05ac0d70991026602780990382433a02ec00b0012017204cc201009e07045be8103044601c42e0810710ae219c40681c10206088c038809b009e02d4865809917864362100c201009e40ea100c201009e3e32100c04f16fa091404d804f0382040c1118071020e051c406879f19e2320410090d908860284865405f83aa315c6ee403b829a00ea027c1c1111e040c111820f00be013c16c8b752232411c8eb8fdf00e22e4c14f8107050a20044068897180644ac1f2912c85b3070444781030446017c03481470f522dd488c904722d244a2107c05f0382223c5de8c3f041e1f7a023c0470575098e8df91810169017602e8b8c84a3001442b88670169017e447805f03821a24081837f23ae2e4c111829f050a01c413140b5893e147405a884280bf223c04d85790382447c44781c1009e0b643ef9045223a0c0404d857906362f945ee823d1f3a1a24232805f04a10b66447809b038215e4501910105b2411408091d71f3a447c838829f0a020c6c0a6898885b307044478a032202026c2bc800b001204048eb8b93223e41c414f82850a020c6c69d898917ea2112023c1d5008d0b167cc8e271fa90af60138be0855b06dc766404f8382013c11bc7950445061644c880c809f0704027823700e20af40e0888f009e08dc038818509460a940328bbc846f2e3c03681852231013e44781c1055a08dc038804f000a0b1211bd019009f0b6404d81010d1201b40a487150c8208dc027907a85b3040438a9070855b223c34482ad0136036c80a42ad911e070416c809b02020ab483682a50946019216cc00b00120b6437c901285b301b4074806d001600240838145101a477437c8f971aea11940dc82a517a10b4e634800718410496280831b02490b464b18730859309040f642c5a032268c81141fb83f604ea027c2a50942455c8a488b5115a013c8cb42bf80e2190437b42378bf6196445d806d0292129c15282370772330418b84f90cda19a437542bd845a4082156c5fd23550a8e1bf887e84c301c40368be8838309840e04275888e1852130c27504c2048212ec5fd0f4d070612e81c102410a760dc84a7127903b61228f8c80bb03b402e428fa0f21e7483d40c19f461e747d2409f802e124c6d583d908fa027c06042758d12048413a825084c7041c4069143062e098c17b41af894e06ba13ec639010509de2eb85cf0d861a3412d425d843609720bad18b02e902fe00b84930c6e253204fc0bf013d067600b84931b5611f42f8819d082d09d62f5837f17260fb452883ab1be609b636d82f684bb0dfc5c991d7059a0972133c22d02f64442131c2ff02ed03c607881c084c3005c07841c18bce36bc00b84930c4636aa078c5e71b5e468c6d581c101e1097e31c810a84bb0ad41ee83ec84a30dfc5c991d710be388211bc06d00f90886144824103fa1ffc448892283a307441104131851204c2074c23f03a23582057c06d045902a6035859c80930a940744003a152190411180a90092422485790b70006127c05790930c0642d43ac813d026a198c33790b0815f26bc8574003815242bc8448223216e0124854909f046e180412090b500061e4467890590202427c84480a9215e012411b82412152088c85b8601216a000c320813d239e200c3ac85e703fe40dc17f8301015e42ca11cc5eb045e0abc18582f6846f424c302909e845b041c5e34223809242a411190890bd619041bf8b9323ae0a14849822f05ee0bfc098422384462dd48444223815242ba07bc4471021037e17f831711b902d62408443016902a602485ff212601242fd90a9015242d406f8e43211242dc07b8ffd027e04ec09c918b237e45243f082231efe004c8b740f7893e179c15283f9026a22ec4288809230235843bd823f00263dfa06fc5fd213d02a62fd90b50bf617f405490a90c820dfc2f5813b237e088c08080f7116d02a62f590a9214a190409c9149107e2f0c68a4059854a0fe2024c0df009201640548121019b0cd4066801f0f3209ba066c3350d0e049c005809b05be08e4066836304ed049e19a868706860bf40ed835f06ea26a417382ea8153037c116805981be012402bc5f104dd012612881270242037c8548049216a015c11b909e80af00a447d8333020208ec11c82c9055e037447589a904ee022c38c801300b202a2024c0250d3a2eac5a682b106660cb417181ad172e012402b80ed01e6105c654841884a3049c06f822d824208b48548e4301f63ff2124c8eb04ed08b6016869d17560ac408f8b970fa20b8a093c0df024e037c09090a9213e08b485a82379c8604e48ab8223893e088a116c0290ad20ccc080823b04720abc4d487d684471a7c82c420587020692093c02d1842309c2d588f7097e049c61641fba37e46043bd41f7804a4642093c101024d077e0ad813f06ce462c6b44127805a15a442d83330fa209840b280dc824718f407dc06f0039037e84981df01be42a484480fb02be42bc859909f0482048c09341ed854a012a040c3170101057e2fa91c681f7037c0ef90892152057c85790b3048203ec093ce43027e462c09340fb81f6026c8fa415f8bea071c08f90af04e2219482c85f5023e3dfc81b814d215e42c433786e91f92) (q (ReplayFast.packedGroup 6 0x3b405b404d81961814026837f0d1203842f680c302b1013606590db009a433c47b82052009013606588f7200a00b430280e7009a07c40f980c32112417414f849d21b20fe43de81b481b71a2426680da82d31a2426683da82b3026c1928c87049a0bec1f486ab0629049e0f58222809b00ac080800d0c0a07c41f9833301ba12c4416804d020200ac0f8833301ba3464475899a817b0df40818687242e336c71a8331017904562f582d281db0df408182e50bd61e9a073c0e5005a181408181f1036601440f982ab092a0e7c4aa8c57049d03961be810306661f4441682af0fad0236047808c819700c486540bd861e0c2c1a782951e1902de0818196807300e404d88388163181422b82eb0f0902b62fa83ac8153304c0cd8b6a812f12cc3d381cd1b362c2c2f382b7012e10048d184050179026614f849d01c9024600b8b7f1b5500e622b8c2502de05a201ac16f18421dc4047885b05b900a616985eb0fe201441be81b300520ccc24a82f4806300c404d8009083a040c5be8035000600e425e81a3219e401432082cd037206d417e829f2182475c058833919f2301427c85010ada0c9c86c4039820600d40018b7d219e127c320807104c6203401c90c1012243642ce8099016102460248beb180500e6867807105622e248eb90d90162140448f403596fa040c04d841d211200d480284a700da1c543c990c104de436201ac103211211a4080809b00161d2c7e7839303ce062c8608209053e20343cd8c0321b100c644790db0062433c01a905d0072401404890c107320c1c86c80030d0e336c18b8185232d024620e8039097a00d4093905d219e127c86d841d21b2146428087591c6235ac001837d039d00e601a905d219e436c01c800306ca46040c890d48073436c24f80392182012447f90d88093140418d80cb0d3d00e65c481f721b23f3c2808372806b433c24f90db083a00d425e900500724304152804921b21a1c19b828702b2336c0738339193e07e4711872118aa03b4869404980b2012445d854901ce1eec6d881b705f900e601490cf093e1c840068f8d002e067c7e74035a19e127c0f28fcf0722433c86d863f01ce02a2018d0db0c7e10742348035007240140488031218217c41cc879b21b102460d98127200a129c08a90db083a436428c87650a021d640d8829f05061fc48f190890372303201cc035022a11a486d863f083a0e5401890c10be21e6c86c80378a020d6201ac46921b618fc20e905d0e423e340488031218217c43cd90d9006a40140ce84a7054a01647e788bb00ce03643dd80b6806b436c31f841d08d2024401885f10f3643643ac905d0e423e3401180ad03ca068401c84ad1f9e40ec36483912112304c0c58069033622ec56783f9053e09fc3ba8037006a2dbc58682d50f11024682e87211f1a00a48c8838f1f9e0244802819f80ce0ee4153819e81230ccc1588b4d03a608ac1ad8090872b07dc1c9c489056200941be81e687230df402f438f8f0a127425381a10ff63fd21c6c7f11d1a01421bbc1b306660b4c3f88051005225542f5849483431274056837703420e2e34182d28133026c6c885790131068624e84a708f611fc8069009090215240d09006870f226435f4099a1a6026486040ad8046079439080ad06ed0e0e1ee83e9056a31aa072c06701c906860d0820702a90dde23f8b0b056e171c2d4803c815b11ec1d780ac8347127c0d1405f83ca017a1b9c06b07710dbe23d847f0ab623821b5c49f0e8d06c628081b08193140406442a7836e13e415340e581b203940a442cda3ba46d442888610ef50a7637d831e80b3129c02c41278c06049a104c2091a0a00c2104c2090061050e03481428413082431c90c2841307045c84125837204920f3c2830eee0dd40d6419780a21fc416682b516920a2c4aa4031a18200c486590d3032e40140d790d4832f434c08188391f1a111c12288ff21b20b4c0cb868321ad00c686790cb2182422486981e7200a129c15280311f1a004c03680a521aa0a7482e41e7a1a60dac7c6801b0026079c1b78493234608242c4890e86df42241a68fce86d7111c122816d21a905f6242817c831f2d940ea89a70abe160c0c742db83b2000a15dc06f071d014e0098457004213cc02984e305b5060600984570042356c0c0843c83af259c4c241818b560c142eb8180819f02b422080cf03ae0aea0c0c5390b9e0e2a079c6392235016e2fc8457030215dc2c280130042351424d8529095e239c079805a86cf026402790d286c3041c40088f081930c6c06443598636061a1abc24500950d4600a8da68403009c100434d80d200720b9d0bb02e642fa1a4d07f02e642021a0c06700390cee255845911e90cae152863f00950c8e0f881f3053e12740b5431d86360652189c17902810c1e0dc854f0e850b6e07c83ef05b632ec2674303842e0d0410c42fd80de128c684403f829a00fa170c63d0c8644f2126c325065a0934170808a84630df46d8829b1bb1034611880d1047a110c0b642f9894618aa179c7a9028d088e321822284730aac11c40a18136028212dc5d704b50bbe1f4898c85d7026c48a40e38bfa038a126c37704990b9e2e38540838f0d1c57e40f1802e03c2046c1c701190b8e03589aa83f30b3c1e2404f83f2013a0c9c5ef03250b7e2f3890285bb17f407186c31862) (ReplayFast.packedGroup 6 0xcbc040800b01f902061ba823d1c9e02020b9c5f9003203b40da8173036503f608180fc836b175c22f831e836717e400c81b3054200320d9c30d01da17e400c818f04360a4c44a808b16321a6c61c8d39082d05ce0058103020203f60c1841d0972393c07e817281db031c72780ec834306847ef41af9192145424140ed827a218c0d781b122323f7c0769128836304e48ab813f1112111c1ab82750cbe210a0d7cf9d1ed603b47d041a1a23244ac89787c5225106766b18b06832f173c29e875304e503e601080110bf205bc22b8039184a0c7c163853f037603e20c8c30919e5063e2f9830904d2085a05dc5fd0bf200640f18455117e31a418f80bb13da34420c2c0610125060e05d85290835060668e8d23083505f61498265042505e642a83e2812709ac154834508ca153460c8093120905ce09486f682d318f431d912082cb42dc31d90b081e303c47ea416185c23a1a0acc141025200120abc293042a0b3c13d412984c20b8c85440cb869e032c13f4123a2163e8c83c9137030644aa08ec06f00d63ed2084c68506f61d8407dc2d10e6d037606e863d0c864452078cfdf1fc206bc7d940e7831e0682072c5c7096a0dba070c0690ded0376881863b220903668bf8e2708cd033e7d08f6b1f463e9c3e28f9c819b09ac232801b106101862fc826b00c1020604082f481970a0c14983790115030e14f8160817f01ac1da40558bf6015202fc0ff00bd016e01c805a8163009c0674091806a047203ec103046101963a580be803f1cb400f4057a18200d6065801e805b0c7c3658318803f007c02640298716442a00fc02d0052107400f8013188200d402b90291ffa06948c083652032024403e8fb280af00d43f3801f0026310402b80b10005015e3f3801f0026310420e8091031e007201ac41d025200d400f8013188203c40018e67019a01942f380f306fe2394344801300ae41dc838815904860ec443f8fc3190e0bfc144848517a5015e0bc885710ce1dec0d8911e805300b420e802901e6030c80c80cd00ae40a481388d1237e460410883651fee0ddc00140cda032127c20e837f0f2a239400180571fee399c3c99026818703cc20e8057018622a4066837720ee3dec838817d036a3f0a066c8a901e6050409d80cd0f6646fc8c08fa52266447c395877b002e3f92066c13b237e0da2061c00301e602c6733801c805300b420e80f101221f9c01480b11f660d347fe4029820600a41be80510fe23a345288c57075225547728aea81631074048818f01331f9c00e40578d0e388c01ac3350c060384066402d80ae40540168035016100b602b816901b2030c01686050132037444290230212409c81090291ede19bc0ab824706460a7c09c81df203222d4236866281bb18140eb818081b3221400e4065894a072a02bc06500ae061407d405781ba015c06e85ff00ca07340d9876519ea443c886910b025202443ac81a51f323f540df91090eba036484f873b15fe1f6402840dd81ba01940e686030199037606e8065039a443c880910d094616bc0b58edb0495037603281cd0122037400f8013188206441078eaf0039037604880dd0c7e00740a0806d00ce200c7eb8fc71ed2371447840dd9f363f64889819d222902c637a819680cb030c03240ab850a3c32032c065005a073472780ab01620072055ce4f01ba02ac09f8141047a462c0bc81ff03fa000c17f828512aa089478640dda242048c89a40b180da01bc0338db323223f7204cc02d0c0a1f4408080e5066623ec15580dd105a2614124406580ca00d619d802d0c0a17c46108455018600d418282e70c5901960e680e7018601940b78605005a07cc058849d03e20a7c073816501320d220b2c02d0c0a04041998164813300b4309809902f601b47554099805a1814191908280cb05bc302802d03e602c424e81f1053e184c032817306463f2c04c8f86839b03c40b48185028205e411b41cb8d120dfc8d580e1190e026c1968929074e21fa078c1cb0d1204841bf80f123ae2e4c044822f05ed072e090837f0472475a0dcc63911b106d600b81fa8363140441241a386d640a20d0cffd00d23eca0b2c23b01ba23ac0b285c70a72207a0cfc06b039503ee07d91008123124c6d5847d0b4a024204cc605005a02620cec06705120d8204cc1f1013207ca0cbc02d0c0a17c46138c21085e3bb205fc09b017d0646033806d1f8d063e0338cb281e7190407940cb9d7a032a0c2c6411d81056612887de826f0bfc76f40b5853e02d2076c49f0355036e887912120fa44ec24f80710f25032e012804d05620a0c13f82ed050a027411e81fd23161f9c09f40b38b4a04b2012c2b1004a08a405981370bd617fc244827f18d60dd40d682d701160c94648873d046502ce158833303a62d34115835b132d01f603485e480ab175c37d84610c5900f62e285cf0a2600f2026c0cb009a430402a80db06cd015686d80ed219e015416c908880ab03b486790db009a430402a9005094601bc152838100fa22ec18b83f90165015608a837d019640ec08180ed219e436c31f804d2182063c82e802706fa040c41c91911f1a3f3c0a6806b000a0524433914900aa434c1228c6f19e20c5c059c0b321b101560358027057a308427c849d00aa0ab423a40eda1b618fc02680cb016e42240768313200903b601c8096816f)))) (q (q (ReplayFast.packedGroup 6 0x1f488c40c5809e020403880c504a2443a062c08100e2099c1b58080808f013404080470e2e076488f9119063603ba040c0b10206424c00d8003020602c4849801b2112013c85b903700ca42c47e48c1305120204859875d06021cec0bb80d501fa19b403c80c501122e02040c103216202c4849801b211201947e482890136002434185ed01021204090879b044242ba090c01b2112013c85b90b502ba0c6c857818700f6140484f406180fa0182058c00b006a1a8c16183fb0536022c1ba832d055e1b3417b820304f5011e04d8384804f009c058812d087a110427380468233006c18a4117996218ba086c06d0039042624f8775028a110c43184450aed035e8338085a07e066c0348143028a052402187cb0f5a1e84142808501ae2d2c10582ff1f2204340a588c321d6179408490ea822735147e841119e1a22a4237863080fb01f40e440ef80fa03ba03fc07d00fd042e03e8116821301f446840ff80fa05fa07ec07d147103ee03e816281f301f409e40f380fa11c2078c07d0cd5003e007805104fe0a042e582ef06da323415a40ed80fa0502050c069014103ae034801c81cb046c8c840e380fa1bda070c29f01bf01f463040dd8036203c7c840d580fa194c4d6818881a701f409c40cfa316033603e813e819701f409d40c380fa042a05dc07d01c1028603e88e8803b01f400e409d8bae172447081ee80fb007c3f3807d01e5007e01a86a305360b0c19e401184ae0d1c0e38011042e007c1a982b1013901f603e809980360702047c01b0061020e04c808300ea01843f3902900de0b2489140838fce020c04780a100ea018405d80bf80721e9c08a8096817702ec7f482c91f7102ee1a0902d20560c0409840a18fce01842fa808f00a6042c34182d3012e3e240bf8f74811f01843f380750256005c8bf87f9011e07b4814408380ea01843f390510482414c337808320aa04e409f816d2292222c8c584431ac2341c7068ff320ae3efc01380a12321020e2fa80830042184c029408380ea018482890530fce3de405d8ff3004e184c0418fbe81770a941908d87093a0a246d58fbe811f090411f8fa880eb204c03a402d805a02ca03ac0bb011e1174030904f22723e9c83e8301047e053408c8d8b0ffa20043d087cd0076044408684eb00ea1fd400b8fe6817717c42fe842f0167038c361867b07de1c1c5d0825a814b1f6c06f8cda804703fc0f28022812711f4533847a810f2b6c23e408188f611f42d282de805b18040af816f08aa034c2f886c304ee00b203ec63921e100f60e88d7d0379008e01181d5007a07a4059855e80c7013c030c01b0099014e0b78783184a115c01c817900a5016e154826b068a30642328cb90d4e18d2017c26b068a1194017835f06ba18d4622806280970a3414b81ef01ca032c47082691ac6118431a404380d20bcc8d0401b80360dfc14d80430bee0c44075862523ae00241e581570f1e33b2021c01b0d120a6c1bf80fb0096010c3b589291271010e00d80430241012e1e991d680870dfc344829b1726475c07d8109113e09b2017c061005d006e10d801b0d0617dc2f6829b062217dc341804300fa002467682190c3a11aa021c3110d06012c0218009067e03ac02d86d105e2044c6614043862217dc341804280fb05f418885f70d060cfc075837506da022c778870102260bc202dc31101d60cfc2fb86830d5e044c3a985cf119d012e18886830bee00440fa819104320a5c235808b032e0dd474b870880872d2c129830306c611aa017c0cd0125006e2fc802f003607d40c8829b01160dd414082851a8a01f40258d6716920d3c00880a5053e0a4407c809300861f9c0f784811a8a04e40a091490f6603c405f805b2342412c82690471fe20494819405ba16a300c82c40438d0e020200dcd45005e006c0c28011014a010c008808700fa006c0fa805a810f115c3c18c25063e1614043405b8306086c0d7805b0d0e0ad446f837507960206372819d05ed016e0ac816902ca387c0b0879701ba44c40929128808706440fa829b01d9006e0c8829b069e004403e805b0306006c8b2804301aa0ae41e3828280fb07d41be807d05361fc414083d1113e33cc045404b853603f413f404387b212e2017c0c7005e0a6c00c828d0526010c0c7808b06ea0a0c1a783d10fce01f4073801c808707bc240828d050a020400c85f90436010c1298303047a0d544aa80bb05060a7c025821f037205940c5880c817717e40f78481051a0a1404080430436006418183df04a60d544aa870b04f202ec05f809701ce026205fd10f2212055488540bb92aa0a143f38141017604048b680e702a102ee3f380bb001600740d680e681771f9c20e8081068606c4091912f02aa44a2021c28d05260a140f7848105360c24045837505060a7c02187e702820d5c3d98fdf11fa4082040cfa31f4205547d3402f8bf202040178d45003217e405d9101221203747ea8173017e0a1412581411e1a31043c880c2805f031c04080190bf2086c0c1802f04a62d2c181823d11e60a141ef835502e610844aa81dd1c9e05640a7804a805f086c18480cf005e069c6504173a20244248858fd50f8a443a067ce4f061a0c241428293019e022c1ba81a1043a0d5a07ec29301db071404540818bf235142fc801901da06d40c7817304a62d2c13282970116) (q (ReplayFast.packedGroup 6 0x6404c801d003e003c00090a6801f001c04c8019003a006c0269017054a002400f9117060201047cd9115043601b40d48177001e3f6200fc0070032026400e9017071603fc853400f850a003a00ec0070036013400c80cd01a6462c8a487e1202a065418b802501fe428400e809d026e007a00ec0070036013400c80092142007461790a2804b001c10d8383003601443f8838d12aa0a5404b82b4803b006400e8fc6803f001c00d804d0032086c1c5809d1f8e3df417f8aed001d0066003801b0062107400f8027000200740038fe102f6097c0124001915200640004027803e0024003801b006201cc000802680573e146178f82804f02840134001800e006c10d805106fa0e3404483dd07ce0e0c4aa805f0001009e85890b31956033200fc02700ba0e2c003801b006201fc05d80e3003e3dfa013c05d0716001c00d803100fe038c012cf6b003f026c073401d892636ac00b809f16e500664a684931b56468c06b8647096a00ca00ac5fb06521bf406440098012411c04a904d000e006c026804f209e002482380fb002204d47bb80151fe20a9402c816b0fba410a00ac01101363dda008c0c3000d00260308007803a001c01a8007003e00240088bab018e04a2008c0070d4600440e38019002a368c1a880d5001a028c113808b06ea083200cc0070012007c012812880230b0c0034009800e1a8c00485ff04b217cc6d18011052e0ba400c808b055e08d41e68044803317cc0498cb11a72189a008c0070012096435185d30c8a05c41404009800e0b0c0038371000e08a4003829900221a8c33c8297050a007c07a80090032019c7ed4019a0363ec480e866f02ba01e403b8acd003217e40c0400980d601bc08e8fb71eca03dc0688fae800f007c876800700ae002406c80db05fe3f440cf90f0801343dc0048683004e0b4c8494027803e0b648764009803e43b400481d921250026879800700ae03b4401903f1b8a225a003c007003e00e48764007803e43b4013800701ae3f4424290f0800f009c240801f21da00248758057000e00ac0108c8b023631a48338f9100de43dc8778865007e424c262820706c100fe00f90ed00de22a420b8443007e40fa013c01f21da43ac01382bb1915009e02a90f701ae3f4400f90ed004e403c0218f91002631040414043803e43b40358133028a371443182cb0695009e87b800900ae035c7e890eb0136010c01340838f0e424a013c01f21da3f4403581450f0e218c84980f3022a009a021c01f21da1a1c878819f0f0e0bfc3ed9092801343ac81f80091fa2007c876806b0032019480780050946219c0d590f08013007c8768299002a0024032800d201e00ac037814720ce1e7c3e4820a805f033c44b401f803e00bc7e8804300bb01541c585f500b9010e00f802f1fa2124c23e85491b56127400b80d7018e015c81f805521ee021c0218199013e43d420a8083011a115c904402f803e00bc81f40098012037206dc00901c9036600482a2807b002401e40458012011206bc00923210096004802481ab00246f240cb80120b12064c00903b501fe004807e818b002408540b580120e6a058c009068502760048aba8137002441c40018012000204bc0090515016e0048e26809700246da404780124592006c009001900be00f90f1012e015c02380eb212607bc146809d050a24340ae90ef0096403c0998f9100b600ba04bc01f012e021e00f90f102ea021a04bc0eb2125024e12a85ff022d021e028838b050a225c8794083801203946d5849308fa169400b91a3082a17c445483891b82173c06c809280c7018c04140538bea014a042c01b000502060048c5080cb00248bf405da346124c4258086804f127401340558012223a021c16b0ce2056a01dd0cb003643aa01cc0c71fa201ac084403785820332005c18d019900260058037009e00240808c3f020603b407f8ff70076054c01c809702a201c48384039801200ec0a98101001600dc0278c3f01fe3fdc83e809b007241c43c384810f0500ee0048101001600dc0278c3f20fa06948c080bb06ca2f3c0329070806f00240588e1480170024058810120ce006c5be40098086006c0268009008600ec040806500a9002604d803b0f36002412e803b0102002c00e806500d23f52005c03b0086006c0e0808100ca02ec7f280371fcd002601d80430102040c005800900ca1be407380e301fe405202ac01d00fa01a47ef40438076019405890f101623f4402a8057207e020414480430076026c004848108f611f41ec85a5082e0acc20d405580760204058809b1a8a3f440428047890207ba01dc0b10076006c87890ed0102040404d81130036121406b403b810202c401d90ed00e2015c81f81010136011c38b90ef00aa115c3c18c25090213ac15d900f00ba3f440cd810f019501564328107100206940fe8b9521ed011e04080b1007643b4038825121d500ee0268047018a00ec88080b51f3a032488f846500a903260278037224102d601d804f2242411488080c5047e032488f80b50886015205ad04519021e840694055813601540048193063d00ee06a808100e2036c0a487a1020e203402781032086092c7cc85af104208fc01d9015093a02d410f40db810201c4062804f01aa443c2c784810a990356062804f01020dac040810101361e6c06d40c5818a) (ReplayFast.packedGroup 5 0x17c4003801b009a0024032809b002e003200ac0070036013400480550032019404d8017003a003422a85fd057a0804059862d002a1b4c05a81190161003600d801f00e20034010c091006e3e8a00ec01900ca005c04d80070012006c026816700aa0ce410d801d04e2007c03880211f4e3dac048854f015100860068006803f44647ed824100d200f200ec065002e026c003801b009a11542fe807503c2080425b83e3082612043c38f9d1fb609f488d4019800e006c02680051cce018c80c8021024e4082002c01b009a029c031806d000a219c05780e905f2446422e8f9c8027001c02a801b00260064026801d0d16000400f80031cce1b7445e8025004602bc88c836b225d00960d190188047041c406814523ba129c1528715232e209405c80f1062e13e40db80e90d820304025828e803f1a0c3ed8cdb05fe0c5c003801b0046013200ec019003a0024003801b009a007c000802f050a014485480ff2031007e000911c803b0064009800908d2001c00d804d070e4094076802f050a0144443801e8033007400380190025007604d801c8047001c07680df10060a7c0558188803f0214003401d8026008c00e800100263e7400380e300d63daa00ec0011f3a00043438007003600741948024803b0004003801b003a1a1c00380bd0fb6336c08c831701c2360a00cc0c30031004e003821b0076013c887801f221a00a411f8f990026011c80a80ff213e32f418e906c8053007c0039043043600ec027910f006e0cac885901500fe008a00fc007043600ec0009101005219fc015801f220d00ae3ce8029800e086c01d904322160c0400580072086442c01485f10bf6086c01d823d047e3e640098465053a18ca014c21b0076441c013c241006d008e0038001004e015404d801b1f4e3e647d2849f06d6012400180231ef5009e04d8f9c804b336c16d401f800e11a400d802100e2007a010c22d000d007e0528002803b0afc0014019811e001a007c2850221003611f803c8003001c00d804d0002002400c80070036086c05b800f001a0074341807b00fe01f47c0401d800e03b440187910fc200ac7b3400d8042004c00640198002001c04c80bf0002059c007816f000e043408280190d06014c03d8b5101da030c4018f651c1a3dca00cc00102de001c0049025018600dc11e8241025e00b47b8400f800e026405684931b56035c00b847d0852066420a40018032001c00d804d0002003c884801d003e016c7ea401f800e030c7cc401d800e0a2403481c301363e62007c01922120004003801b009a0064004800f213e0064014400f800e00dc076823f100630bc0654001800e))) (q (ReplayFast.packedGroup 2 0x24400540118036013408f821b085e04641f4867b1da238440628020801b001c00d804d00120454454811f0d060144142802f00223e8a002c013000e015400d8009009a00142f585e90d06047c07c801110c63e747d382230041001600380090036013400280150be217d40069025004e4082006c0150bea) (q (ReplayFast.packedGroup 1 0x1c000801b000a000c0068cdb0fb60bfc1be8081022a001c00d804d001222a408f8011061e005422a8115019a002c8c5823d001e062200ac01b018a) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38474 : (runProg 6 (evenMask 217) (s38474,get4 s38474 0) p38474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h41 h50 h51 h55 h57 h69 h74 h85 h89 h98 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38474 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3495,Z7086,(R u1 Z13 1)⟩,⟨(R (R Z908 u2 2) u50 50),Z4399,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1749 98),Z5284,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2615 113),Z6050,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3741,(R Z7390 u118 118),Z267⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4677,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z5504,Z1924,Z1924⟩,⟨(R u113 Z2924 113),Z6242,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3885,(R (R Z7769 u41 41) u105 105),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1327,Z4904,Z1327,Z1327⟩,⟨Z2209,Z5726,Z2209,Z2209⟩,⟨Z3093,Z6572,Z3093,Z3093⟩⟩,⟨⟨Z647,Z4157,Z647,Z647⟩,⟨(R u89 Z1511 89),Z5125,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2377 112),Z5842,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z6787,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,(R (R Z7152 u41 41) u105 105),(R u65 Z118 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4489,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5332,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2668,Z6106,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u69 69),Z3794,(R Z7456 u118 118),(R Z296 u69 69)⟩,⟨(R u55 Z1155 55),Z4715,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1990,Z5562,Z1990,Z1990⟩,⟨Z2984,Z6294,Z2984,Z2984⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4007,(R (R Z7802 u41 41) u105 105),(R (R Z534 u3 3) u9 9)⟩,⟨Z1385,Z4939,Z1385,Z1385⟩,⟨(R u48 Z2243 48),Z5752,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3125,(R (R Z6603 u41 41) u105 105),Z3125,Z3125⟩⟩,⟨⟨Z679,Z4193,Z679,Z679⟩,⟨(R u96 Z1549 96),Z5171,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),Z5864,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,(R (R (R Z6864 u41 41) u105 105) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3614,(R Z7225 u74 74),Z173⟩,⟨Z993,Z4563,Z993,Z993⟩,⟨(R Z1817 u97 97),Z5369,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z6150 u118 118),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z335,Z3828,(R (R Z7494 u41 41) u105 105),Z335⟩,⟨(R u32 Z1212 32),Z4752,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2028 u119 119),Z5615,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3018,Z6348,Z3018,Z3018⟩⟩,⟨⟨Z560,Z4041,Z560,Z560⟩,⟨(R u32 Z1418 32),Z5028,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2285 112),Z5786,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3177,(R Z6654 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z739,Z4243,Z739,Z739⟩,⟨(R u32 Z1582 32),Z5202,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2467 48),Z5960,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3394,Z6917,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z191,Z3663,Z7317,Z191⟩,⟨Z1025,Z4625,Z1025,Z1025⟩,⟨(R u98 Z1858 98),Z5405,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u55 Z2807 55),(R Z6200 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z366,Z3863,(R Z7559 u118 118),Z366⟩,⟨(R u89 Z1281 89),Z4793,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),Z5683,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3046,Z6414,Z3046,Z3046⟩⟩,⟨⟨(R Z614 u74 74),Z4111,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1456 96),Z5070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2343 u105 105),Z5816,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3250,Z6710,Z3250,Z3250⟩⟩,⟨⟨Z775,Z4311,Z775,Z775⟩,⟨(R u96 Z1645 96),Z5255,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),Z6008,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3439,(R (R (R Z7017 u41 41) u105 105) u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7092,(R u65 Z21 65)⟩,⟨Z923,Z4411,Z923,Z923⟩,⟨(R u98 Z1753 98),Z5298,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2628,(R (R Z6076 u41 41) u105 105),Z2628,Z2628⟩⟩,⟨⟨(R Z272 u2 2),Z3760,(R (R Z7404 u41 41) u105 105),(R Z272 u2 2)⟩,⟨Z1114,Z4685,Z1114,Z1114⟩,⟨(R Z1946 u34 34),Z5526,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6264,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z475,Z3977,(R (R (R Z7777 u41 41) u105 105) u118 118),Z475⟩,⟨(R u89 Z1335 89),Z4915,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2223,Z5733,Z2223,Z2223⟩,⟨Z3103,(R (R Z6576 u41 41) u105 105),Z3103,Z3103⟩⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,⟨(R u32 Z1521 32),Z5137,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),Z5852,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,Z6792,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R (R Z7157 u41 41) u105 105),(R u65 Z128 65)⟩,⟨Z969,Z4501,Z969,Z969⟩,⟨Z1798,Z5337,Z1798,Z1798⟩,⟨Z2673,Z6114,Z2673,Z2673⟩⟩,⟨⟨Z302,Z3810,(R (R Z7461 u41 41) u105 105),Z302⟩,⟨(R Z1169 u21 21),Z4723,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1999,Z5573,Z1999,Z1999⟩,⟨Z2989,Z6318,Z2989,Z2989⟩⟩,⟨⟨Z541,Z4017,(R (R (R Z7818 u41 41) u105 105) u118 118),Z541⟩,⟨(R u89 Z1390 89),Z4946,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2254 48),Z5765,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3138,Z6620,Z3138,Z3138⟩⟩,⟨⟨Z695,Z4205,Z695,Z695⟩,⟨(R u96 Z1559 96),Z5182,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z5869,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,Z6873,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z179,Z3618,(R (R (R (R Z7273 u41 41) u74 74) u105 105) u118 118),Z179⟩,⟨Z1010,Z4579,Z1010,Z1010⟩,⟨(R Z1839 u34 34),Z5378,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2748,Z6162,Z2748,Z2748⟩⟩,⟨⟨Z345,Z3849,Z7500,Z345⟩,⟨(R u32 Z1219 32),Z4760,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5643,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3026,Z6372,Z3026,Z3026⟩⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,⟨(R u32 Z1425 32),Z5053,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,Z5795,Z2295,Z2295⟩,⟨Z3190,Z6666,Z3190,Z3190⟩⟩,⟨⟨Z743,Z4251,Z743,Z743⟩,⟨(R u96 Z1602 96),Z5223,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),Z5968,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3412,(R (R Z6939 u41 41) u105 105),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3672,Z7331,(R u1 Z199 1)⟩,⟨Z1030,Z4635,Z1030,Z1030⟩,⟨Z1871,Z5411,Z1871,Z1871⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z6210 u74 74),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨Z378,Z3869,Z7597,Z378⟩,⟨(R u89 Z1287 89),Z4843,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2076 112),Z5694,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3050,(R (R Z6424 u41 41) u105 105),Z3050,Z3050⟩⟩,⟨⟨Z620,Z4119,Z620,Z620⟩,⟨(R (R Z1487 u21 21) u25 25),Z5078,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2347 u105 105),Z5826,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3261 u119 119),Z6722,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4335,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5260,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2508 113),Z6022,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3446,Z7026,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3508,Z7106,(R u65 Z64 65)⟩,⟨(R Z930 u81 81),Z4449,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u98 Z1757 98),Z5304,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2648,(R Z6084 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z288,Z3764,Z7410,Z288⟩,⟨Z1121,Z4695,Z1121,Z1121⟩,⟨(R u98 Z1955 98),Z5541,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2962,Z6272,Z2962,Z2962⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3987,(R Z7782 u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1342 89),Z4923,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2235,Z5742,Z2235,Z2235⟩,⟨Z3108,(R Z6584 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z666 u69 69),Z4173,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1531 32),Z5143,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨Z3328,(R (R Z6811 u41 41) u105 105),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7175 u74 74),Z141⟩,⟨Z982,Z4521,Z982,Z982⟩,⟨Z1808,Z5353,Z1808,Z1808⟩,⟨Z2677,Z6120,Z2677,Z2677⟩⟩,⟨⟨Z320,Z3816,(R (R (R Z7469 u41 41) u105 105) u118 118),Z320⟩,⟨(R u85 Z1186 85),Z4731,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2014,Z5581,Z2014,Z2014⟩,⟨Z2995,Z6326,Z2995,Z2995⟩⟩,⟨⟨Z545,Z4025,(R (R (R Z7824 u41 41) u105 105) u118 118),Z545⟩,⟨(R u89 Z1399 89),Z4973,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2261 48),Z5774,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u117 117),(R (R Z6632 u41 41) u105 105),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z720 u74 74),Z4221,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1574 32),Z5186,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),Z5874,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z183,Z3645,(R Z7282 u74 74),Z183⟩,⟨Z1015,Z4605,Z1015,Z1015⟩,⟨(R u98 Z1845 98),Z5389,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2755 u50 50),(R Z6170 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u69 69),Z3855,(R Z7541 u118 118),(R Z349 u69 69)⟩,⟨(R u96 Z1235 96),Z4768,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5652,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3034,Z6380,Z3034,Z3034⟩⟩,⟨⟨Z579,Z4067,Z579,Z579⟩,⟨(R u32 Z1432 32),Z5060,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2316 u41 41),Z5806,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3207,(R Z6678 u118 118),Z3207,Z3207⟩⟩,⟨⟨Z748,Z4275,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5236,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),Z5980,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,(R (R Z6964 u41 41) u105 105),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3710,(R (R Z7370 u41 41) u105 105),(R u1 Z212 1)⟩,⟨Z1038,Z4645,Z1038,Z1038⟩,⟨Z1894,Z5415,Z1894,Z1894⟩,⟨(R u55 Z2843 55),(R Z6224 u74 74),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z385,Z3874,(R (R (R Z7613 u41 41) u105 105) u118 118),Z385⟩,⟨(R u89 Z1296 89),Z4859,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2162 u34 34),Z5702,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3067,(R Z6432 u118 118),Z3067,Z3067⟩⟩,⟨⟨Z628,Z4131,Z628,Z628⟩,⟨(R u85 Z1500 85),Z5091,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2352 48),Z5830,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6742,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4359,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5264,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6034 u74 74),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3456,(R (R (R Z7046 u41 41) u74 74) u105 105),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3514,(R (R Z7145 u41 41) u105 105),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z934 u81 81),Z4461,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5309,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2661,Z6098,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3771,Z7420,Z292⟩,⟨(R u85 Z1127 85),Z4705,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z1968 98),Z5557,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6284,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z3999,(R (R Z7797 u41 41) u105 105),Z519⟩,⟨Z1379,Z4932,Z1379,Z1379⟩,⟨(R Z2239 u105 105),Z5746,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3115,Z6598,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4183,Z671,Z671⟩,⟨(R u32 Z1535 32),Z5147,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z5860,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R (R Z6849 u41 41) u105 105),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3589,(R Z7202 u74 74),Z161⟩,⟨(R Z986 u81 81),Z4535,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1812 u97 97),Z5360,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6140,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨(R Z326 u3 3),Z3823,Z7476,(R Z326 u3 3)⟩,⟨(R u32 Z1203 32),Z4740,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2024 u119 119),Z5585,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2999,Z6340,Z2999,Z2999⟩⟩,⟨⟨Z550,Z4033,(R (R Z7831 u41 41) u105 105),Z550⟩,⟨Z1406,Z4999,Z1406,Z1406⟩,⟨(R u112 Z2275 112),Z5778,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z6646 u41 41) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z735,Z4233,Z735,Z735⟩,⟨(R u32 Z1578 32),Z5192,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),Z5942,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z187,Z3654,(R (R Z7300 u41 41) u105 105),Z187⟩,⟨Z1019,Z4617,Z1019,Z1019⟩,⟨Z1850,Z5394,Z1850,Z1850⟩,⟨(R u55 Z2789 55),(R Z6180 u74 74),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z354,Z3859,(R (R Z7550 u41 41) u105 105),Z354⟩,⟨(R u96 Z1242 96),Z4778,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5669,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3042,Z6392,Z3042,Z3042⟩⟩,⟨⟨Z591,Z4099,Z591,Z591⟩,⟨(R u96 Z1446 96),Z5066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,Z5812,Z2335,Z2335⟩,⟨(R u55 Z3222 55),(R Z6688 u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z771,Z4301,Z771,Z771⟩,⟨(R u32 Z1629 32),Z5248,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),Z6000,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,Z7008,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z256,Z3722,(R (R Z7380 u41 41) u105 105),Z256⟩,⟨(R u85 Z1070 85),Z4663,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5459,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6234,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z403,Z3879,Z7620,Z403⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4878,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨Z3080,Z6444,Z3080,Z3080⟩⟩,⟨⟨Z642,Z4145,Z642,Z642⟩,⟨(R u85 Z1506 85),Z5100,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2363 48),Z5834,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6763 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z4383,Z883,Z883⟩,⟨(R u96 Z1657 96),Z5271,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6042,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3467,Z7068,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3496,Z7087,(R u1 Z14 1)⟩,⟨Z920,Z4401,Z920,Z920⟩,⟨(R u98 Z1750 98),Z5286,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u2 2),Z3756,(R Z7391 u118 118),(R Z268 u2 2)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4679,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1932,Z5505,Z1932,Z1932⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6244,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3886,(R Z7771 u118 118),(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1328 u25 25),Z4905,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2210 u41 41),Z5727,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3099,(R (R Z6573 u41 41) u105 105),Z3099,Z3099⟩⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,⟨(R u85 Z1512 85),Z5127,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2378 112),Z5843,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R Z6788 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R (R (R Z7153 u41 41) u105 105) u118 118),(R u65 Z125 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4493,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5334,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2670,Z6108,Z2670,Z2670⟩⟩,⟨⟨(R Z298 u69 69),Z3795,Z7458,(R Z298 u69 69)⟩,⟨(R u55 Z1166 55),Z4717,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u55 Z1993 55),Z5563,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2985,Z6295,Z2985,Z2985⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4009,Z7807,(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1386 u25 25),Z4940,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u48 Z2247 48),Z5759,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3127 u57 57),(R (R Z6604 u41 41) u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z680,Z4197,Z680,Z680⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),Z5865,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3353,(R (R Z6866 u41 41) u105 105),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z174,Z3615,(R (R (R Z7258 u41 41) u74 74) u105 105),Z174⟩,⟨Z996,Z4569,Z996,Z996⟩,⟨Z1818,Z5370,Z1818,Z1818⟩,⟨(R u49 Z2698 49),(R Z6152 u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z336,Z3829,(R Z7496 u118 118),Z336⟩,⟨(R u32 Z1215 32),Z4755,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2029 u119 119),Z5624,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6350,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z561,Z4043,Z561,Z561⟩,⟨(R u32 Z1419 32),Z5042,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),Z5787,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,(R Z6656 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z740,Z4245,Z740,Z740⟩,⟨(R u96 Z1599 96),Z5203,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R Z5962 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3395,(R (R Z6925 u41 41) u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z192,Z3665,Z7318,Z192⟩,⟨Z1027,Z4627,Z1027,Z1027⟩,⟨(R u98 Z1859 98),Z5407,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z6204 u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z374,Z3864,(R Z7560 u118 118),Z374⟩,⟨(R u89 Z1283 89),Z4794,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2071 112),Z5684,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3047,Z6416,Z3047,Z3047⟩⟩,⟨⟨Z616,Z4113,Z616,Z616⟩,⟨(R u96 Z1457 96),Z5071,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2344 u105 105),Z5823,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R Z3258 u119 119),Z6712,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z777,Z4315,Z777,Z777⟩,⟨(R u96 Z1646 96),Z5257,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2500 49),(R Z6010 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3441,(R (R Z7019 u41 41) u105 105),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7093,(R u65 Z25 65)⟩,⟨Z924,Z4415,Z924,Z924⟩,⟨(R u98 Z1754 98),Z5299,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2645,Z6078,Z2645,Z2645⟩⟩,⟨⟨Z284,Z3761,(R Z7406 u118 118),Z284⟩,⟨(R Z1116 u21 21),Z4687,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1950 u34 34),Z5529,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2946,(R (R Z6266 u41 41) u105 105),Z2946,Z2946⟩⟩,⟨⟨Z478,Z3979,(R (R Z7779 u41 41) u105 105),Z478⟩,⟨(R u89 Z1337 89),Z4916,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨Z3104,Z6578,Z3104,Z3104⟩⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,⟨(R u32 Z1522 32),Z5138,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),Z5853,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,Z6793,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R Z7166 u118 118),(R u65 Z129 65)⟩,⟨Z971,Z4505,Z971,Z971⟩,⟨Z1799,Z5338,Z1799,Z1799⟩,⟨Z2674,Z6116,Z2674,Z2674⟩⟩,⟨⟨Z308,Z3811,Z7466,Z308⟩,⟨(R u85 Z1175 85),Z4725,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2004,Z5574,Z2004,Z2004⟩,⟨Z2990,Z6320,Z2990,Z2990⟩⟩,⟨⟨Z542,Z4019,(R (R Z7820 u41 41) u105 105),Z542⟩,⟨Z1394,Z4947,Z1394,Z1394⟩,⟨(R u48 Z2255 48),Z5766,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z6624,Z3141,Z3141⟩⟩,⟨⟨Z697,Z4209,Z697,Z697⟩,⟨(R u96 Z1560 96),Z5183,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z5870,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z180,Z3619,(R (R (R Z7275 u41 41) u74 74) u105 105),Z180⟩,⟨Z1011,Z4583,Z1011,Z1011⟩,⟨(R Z1842 u34 34),Z5381,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2749,Z6164,Z2749,Z2749⟩⟩,⟨⟨Z346,Z3850,(R (R Z7532 u41 41) u105 105),Z346⟩,⟨(R u32 Z1221 32),Z4763,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z5646,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3028,(R (R Z6374 u41 41) u105 105),Z3028,Z3028⟩⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,⟨(R u32 Z1426 32),Z5055,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2303,Z5798,Z2303,Z2303⟩,⟨Z3194,Z6668,Z3194,Z3194⟩⟩,⟨⟨Z745,Z4255,Z745,Z745⟩,⟨(R u96 Z1603 96),Z5224,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),Z5970,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3417,Z6944,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3677,Z7362,(R u1 Z201 1)⟩,⟨Z1031,Z4639,Z1031,Z1031⟩,⟨Z1873,Z5412,Z1873,Z1873⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z6212 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z379,Z3870,(R (R Z7598 u41 41) u105 105),Z379⟩,⟨(R u89 Z1290 89),Z4846,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2136,Z5695,Z2136,Z2136⟩,⟨Z3051,Z6426,Z3051,Z3051⟩⟩,⟨⟨Z621,Z4121,Z621,Z621⟩,⟨(R (R Z1488 u21 21) u25 25),Z5083,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2349 48),Z5827,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),(R (R Z6724 u41 41) u105 105),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4349,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5261,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2512 113),Z6024,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3447,(R Z7030 u118 118),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3509,Z7137,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z931 u81 81),Z4455,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5305,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6090,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z289,Z3765,(R (R Z7416 u41 41) u105 105),Z289⟩,⟨(R u85 Z1122 85),Z4697,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1957 98),Z5543,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2965,(R Z6274 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3991,Z7786,(R (R Z484 u2 2) u9 9)⟩,⟨Z1348,Z4926,Z1348,Z1348⟩,⟨(R Z2236 u105 105),Z5743,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3109,Z6592,Z3109,Z3109⟩⟩,⟨⟨(R Z668 u69 69),Z4175,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z5144,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),Z5857,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z6815,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3574,(R (R (R Z7181 u41 41) u74 74) u105 105),Z158⟩,⟨(R Z983 u81 81),Z4525,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1809,Z5355,Z1809,Z1809⟩,⟨Z2678,Z6134,Z2678,Z2678⟩⟩,⟨⟨(R Z321 u3 3),Z3818,(R (R Z7471 u41 41) u105 105),(R Z321 u3 3)⟩,⟨(R u85 Z1188 85),Z4733,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2016,Z5582,Z2016,Z2016⟩,⟨Z2996,Z6328,Z2996,Z2996⟩⟩,⟨⟨Z546,Z4027,(R (R (R Z7825 u41 41) u105 105) u118 118),Z546⟩,⟨(R u89 Z1400 89),Z4992,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2269 112),Z5775,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),(R (R (R Z6634 u41 41) u105 105) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z721,Z4225,Z721,Z721⟩,⟨(R u32 Z1575 32),Z5188,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z5887 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3380,(R (R Z6894 u41 41) u105 105),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z184,Z3647,(R (R Z7286 u74 74) u118 118),Z184⟩,⟨Z1016,Z4607,Z1016,Z1016⟩,⟨(R u98 Z1846 98),Z5391,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2756 u50 50),(R Z6172 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z350 u69 69),Z3856,(R (R Z7546 u41 41) u105 105),(R Z350 u69 69)⟩,⟨(R u96 Z1236 96),Z4771,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5658,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,(R Z6382 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z580,Z4071,Z580,Z580⟩,⟨(R u96 Z1440 96),Z5061,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2317 u41 41),Z5807,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨(R Z3208 u118 118),(R Z6680 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z749,Z4279,Z749,Z749⟩,⟨(R u96 Z1607 96),Z5242,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z5994,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,Z6969,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z247,Z3716,Z7376,Z247⟩,⟨Z1039,Z4647,Z1039,Z1039⟩,⟨Z1896,Z5416,Z1896,Z1896⟩,⟨(R u55 Z2844 55),(R Z6226 u74 74),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z386,Z3875,(R (R Z7615 u41 41) u105 105),Z386⟩,⟨(R u89 Z1299 89),Z4862,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u98 Z2176 98),Z5704,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3075,Z6438,Z3075,Z3075⟩⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,⟨(R u85 Z1501 85),Z5092,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2360 48),Z5831,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6743 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4361,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5265,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2552 113),(R Z6036 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R Z7052 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3527,Z7146,(R u65 Z115 65)⟩,⟨Z936,Z4465,Z936,Z936⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5312,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2662,Z6100,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3773,Z7421,Z293⟩,⟨(R u85 Z1129 85),Z4709,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1974 u118 118),Z5558,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2976,Z6288,Z2976,Z2976⟩⟩,⟨⟨Z522,Z4001,(R (R (R Z7798 u41 41) u105 105) u118 118),Z522⟩,⟨Z1380,Z4933,Z1380,Z1380⟩,⟨Z2240,Z5747,Z2240,Z2240⟩,⟨Z3119,Z6600,Z3119,Z3119⟩⟩,⟨⟨Z676,Z4185,Z676,Z676⟩,⟨(R u96 Z1546 96),Z5148,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z5861,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z6855,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3591,(R (R (R Z7208 u41 41) u74 74) u105 105),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z988 u81 81),Z4537,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1813 u97 97),Z5362,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2686 49),(R (R Z6142 u41 41) u105 105),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z331,Z3824,Z7478,Z331⟩,⟨(R u32 Z1206 32),Z4741,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,Z5586,Z2025,Z2025⟩,⟨Z3005,Z6342,Z3005,Z3005⟩⟩,⟨⟨Z551,Z4035,(R (R Z7832 u41 41) u105 105),Z551⟩,⟨Z1411,Z5001,Z1411,Z1411⟩,⟨(R u112 Z2279 112),Z5779,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R (R Z6648 u41 41) u105 105),Z3163,Z3163⟩⟩,⟨⟨Z736,Z4237,Z736,Z736⟩,⟨(R u32 Z1579 32),Z5196,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),Z5954,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3388,(R Z6904 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z188,Z3656,Z7307,Z188⟩,⟨Z1022,Z4619,Z1022,Z1022⟩,⟨Z1852,Z5395,Z1852,Z1852⟩,⟨(R u55 Z2795 55),(R Z6182 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z356,Z3860,(R (R Z7551 u41 41) u105 105),Z356⟩,⟨(R u96 Z1244 96),Z4779,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z5671,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3043,Z6396,Z3043,Z3043⟩⟩,⟨⟨Z600,Z4101,Z600,Z600⟩,⟨(R u96 Z1450 96),Z5067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,Z5813,Z2336,Z2336⟩,⟨(R u55 Z3225 55),Z6702,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z772,Z4303,Z772,Z772⟩,⟨(R u32 Z1642 32),Z5252,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z6002 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,(R (R Z7009 u41 41) u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3724,(R (R Z7381 u41 41) u105 105),Z261⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4665,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5464,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6238,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z404,Z3880,Z7622,Z404⟩,⟨(R u89 (R Z1305 u81 81) 89),Z4900,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2198,Z5713,Z2198,Z2198⟩,⟨Z3086,Z6446,Z3086,Z3086⟩⟩,⟨⟨(R Z643 u9 9),Z4147,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u85 Z1507 85),Z5104,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2364 48),Z5835,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6772 u41 41) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z905 u50 50),Z4387,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1658 96),Z5272,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2603 113),Z6044,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,Z7069,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3498,(R (R Z7088 u41 41) u105 105),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z921,Z4405,Z921,Z921⟩,⟨(R u98 Z1751 98),Z5287,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2617 113),Z6070,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u2 2),Z3758,Z7398,(R Z269 u2 2)⟩,⟨Z1095,Z4681,Z1095,Z1095⟩,⟨Z1934,Z5508,Z1934,Z1934⟩,⟨(R u113 Z2930 113),Z6260,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z471,Z3973,Z7775,Z471⟩,⟨(R Z1329 u25 25),Z4908,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2211 u41 41),Z5730,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3100,(R (R Z6574 u41 41) u105 105),Z3100,Z3100⟩⟩,⟨⟨Z651,Z4161,Z651,Z651⟩,⟨Z1519,Z5132,Z1519,Z1519⟩,⟨(R u112 Z2385 112),Z5848,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,Z6790,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R (R Z7155 u41 41) u105 105),(R u65 Z126 65)⟩,⟨Z967,Z4497,Z967,Z967⟩,⟨Z1796,Z5335,Z1796,Z1796⟩,⟨Z2671,Z6110,Z2671,Z2671⟩⟩,⟨⟨Z299,Z3799,Z7459,Z299⟩,⟨(R u55 Z1167 55),Z4719,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1994 55),Z5564,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2987,Z6298,Z2987,Z2987⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4011,(R Z7811 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z4941,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2248 48),Z5760,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3130 u57 57),Z6608,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z689,Z4199,Z689,Z689⟩,⟨(R u96 Z1557 96),Z5178,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),Z5867,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3357,(R (R Z6867 u41 41) u105 105),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3616,(R (R (R Z7265 u41 41) u74 74) u105 105),Z175⟩,⟨Z999,Z4571,Z999,Z999⟩,⟨Z1824,Z5374,Z1824,Z1824⟩,⟨Z2736,Z6158,Z2736,Z2736⟩⟩,⟨⟨Z343,Z3830,Z7498,Z343⟩,⟨(R u32 Z1216 32),Z4757,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5638,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6366,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z562,Z4045,Z562,Z562⟩,⟨(R u32 Z1420 32),Z5043,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),Z5788,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,Z6662,Z3182,Z3182⟩⟩,⟨⟨Z741,Z4247,Z741,Z741⟩,⟨(R u96 Z1600 96),Z5211,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R Z5964 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3397,Z6932,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z193,Z3668,Z7319,Z193⟩,⟨Z1028,Z4629,Z1028,Z1028⟩,⟨(R u98 Z1860 98),Z5408,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R (R Z6206 u41 41) u74 74) u105 105),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z375,Z3866,Z7564,Z375⟩,⟨(R u89 Z1284 89),Z4803,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2073 112),Z5692,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3048,Z6418,Z3048,Z3048⟩⟩,⟨⟨(R Z617 u74 74),Z4115,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1458 96),Z5072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2345,Z5824,Z2345,Z2345⟩,⟨(R Z3259 u119 119),Z6713,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4331,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5258,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6012 u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3443,(R (R Z7020 u41 41) u105 105),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3505,Z7094,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z926,Z4417,Z926,Z926⟩,⟨(R u98 Z1755 98),Z5302,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2646,Z6080,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3762,Z7408,Z285⟩,⟨(R Z1119 u21 21),Z4689,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1951 98),Z5537,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2958,(R (R Z6268 u41 41) u105 105),Z2958,Z2958⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3981,(R (R Z7780 u41 41) u105 105),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1338 89),Z4920,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2232,Z5740,Z2232,Z2232⟩,⟨Z3105,Z6580,Z3105,Z3105⟩⟩,⟨⟨Z663,Z4169,Z663,Z663⟩,⟨(R u32 Z1523 32),Z5141,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),Z5854,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R (R Z6799 u41 41) u105 105),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,Z7171,(R u65 Z130 65)⟩,⟨Z979,Z4507,Z979,Z979⟩,⟨Z1800,Z5339,Z1800,Z1800⟩,⟨Z2675,Z6118,Z2675,Z2675⟩⟩,⟨⟨Z309,Z3813,Z7467,Z309⟩,⟨(R u85 Z1177 85),Z4727,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2007,Z5576,Z2007,Z2007⟩,⟨Z2993,(R (R Z6322 u41 41) u105 105),Z2993,Z2993⟩⟩,⟨⟨Z543,Z4021,(R (R Z7821 u41 41) u105 105),Z543⟩,⟨(R u89 Z1397 89),Z4948,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2259 48),Z5767,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,Z6628,Z3147,Z3147⟩⟩,⟨⟨(R Z718 u74 74),Z4211,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1561 96),Z5184,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),Z5871,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z181,Z3620,(R (R (R Z7276 u41 41) u74 74) u105 105),Z181⟩,⟨Z1012,Z4587,Z1012,Z1012⟩,⟨Z1843,Z5386,Z1843,Z1843⟩,⟨Z2750,Z6166,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u69 69),Z3853,Z7538,(R Z347 u69 69)⟩,⟨(R u96 Z1229 96),Z4764,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z5648,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,(R (R Z6375 u41 41) u105 105),Z3031,Z3031⟩⟩,⟨⟨Z567,Z4053,Z567,Z567⟩,⟨(R u32 Z1430 32),Z5056,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2310,Z5801,Z2310,Z2310⟩,⟨(R Z3205 u118 118),Z6670,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z746,Z4259,Z746,Z746⟩,⟨(R u96 Z1604 96),Z5229,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),Z5974,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3418,Z6946,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3686,(R (R Z7363 u41 41) u105 105),(R u1 Z205 1)⟩,⟨Z1036,Z4641,Z1036,Z1036⟩,⟨Z1886,Z5413,Z1886,Z1886⟩,⟨Z2840,(R (R Z6214 u74 74) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z380,Z3871,(R (R Z7605 u41 41) u105 105),Z380⟩,⟨(R u89 Z1292 89),Z4848,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2157 u34 34) u41 41),Z5697,(R (R Z2157 u34 34) u41 41),(R (R Z2157 u34 34) u41 41)⟩,⟨Z3052,Z6428,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5086,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2350 48),Z5828,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z6734,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4353,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5262,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6026,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3452,(R Z7039 u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3510,(R (R Z7138 u41 41) u105 105),(R u65 Z67 65)⟩,⟨(R Z932 u81 81),Z4457,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5306,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6092,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z290,Z3767,Z7417,Z290⟩,⟨(R u85 Z1124 85),Z4699,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1959,Z5547,Z1959,Z1959⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6276 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z3993,(R Z7790 u118 118),Z512⟩,⟨(R Z1359 u74 74),Z4927,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2237 u105 105),Z5744,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3113,Z6594,Z3113,Z3113⟩⟩,⟨⟨(R Z669 u69 69),Z4179,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1533 32),Z5145,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),Z5858,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,Z6816,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3575,(R Z7188 u74 74),Z159⟩,⟨(R Z984 u81 81),Z4529,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1810,Z5357,Z1810,Z1810⟩,⟨Z2679,Z6136,Z2679,Z2679⟩⟩,⟨⟨(R Z322 u3 3),Z3820,(R (R Z7472 u41 41) u105 105),(R Z322 u3 3)⟩,⟨(R Z1199 u119 119),Z4734,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2018,Z5583,Z2018,Z2018⟩,⟨Z2997,(R Z6330 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z547,Z4029,(R (R (R Z7826 u41 41) u105 105) u118 118),Z547⟩,⟨(R u89 Z1401 89),Z4996,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2273 112),Z5776,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u117 117),(R (R (R Z6636 u41 41) u105 105) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4229,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1576 32),Z5189,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),Z5930,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z185,Z3649,(R Z7291 u74 74),Z185⟩,⟨Z1017,Z4613,Z1017,Z1017⟩,⟨(R u98 Z1847 98),Z5392,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2757 u50 50),(R Z6174 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z352 u69 69),Z3857,(R (R (R Z7547 u41 41) u105 105) u118 118),(R Z352 u69 69)⟩,⟨(R u96 Z1238 96),Z4773,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5666,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3037,(R Z6384 u118 118),Z3037,Z3037⟩⟩,⟨⟨Z588,Z4083,Z588,Z588⟩,⟨(R u96 Z1444 96),Z5062,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,Z5808,Z2329,Z2329⟩,⟨(R Z3210 u118 118),(R Z6682 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z761,Z4293,Z761,Z761⟩,⟨(R u96 Z1608 96),Z5243,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),Z5996,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3430,(R (R Z7002 u41 41) u105 105),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z249,Z3719,(R (R Z7377 u41 41) u105 105),Z249⟩,⟨Z1040,Z4653,Z1040,Z1040⟩,⟨Z1897,Z5417,Z1897,Z1897⟩,⟨Z2866,(R Z6228 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z400,Z3877,(R (R Z7616 u41 41) u105 105),Z400⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4865,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u98 Z2179 98),Z5706,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3077,Z6440,Z3077,Z3077⟩⟩,⟨⟨(R Z639 u9 9),Z4139,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5097,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2361 48),Z5832,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6747,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4363,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1655 96),Z5266,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6038,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3462,Z7054,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3528,(R Z7147 u118 118),(R u65 Z116 65)⟩,⟨Z941,Z4475,Z941,Z941⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨Z2663,(R Z6102 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R Z294 u69 69),Z3774,Z7422,(R Z294 u69 69)⟩,⟨(R Z1147 u118 118),Z4711,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,Z5560,Z1977,Z1977⟩,⟨Z2978,Z6290,Z2978,Z2978⟩⟩,⟨⟨Z531,Z4003,(R (R Z7800 u41 41) u105 105),Z531⟩,⟨(R Z1381 u25 25),Z4936,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2241 u105 105),Z5748,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3120,(R (R Z6601 u41 41) u105 105),Z3120,Z3120⟩⟩,⟨⟨Z677,Z4187,Z677,Z677⟩,⟨(R u96 Z1547 96),Z5152,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),Z5862,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,(R (R Z6856 u41 41) u105 105),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3595,(R Z7213 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z989,Z4545,Z989,Z989⟩,⟨(R Z1814 u97 97),Z5363,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2687 49),(R (R Z6144 u41 41) u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z332,Z3825,(R Z7480 u118 118),Z332⟩,⟨(R u32 Z1209 32),Z4746,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2026 u119 119),Z5597,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3006,Z6344,Z3006,Z3006⟩⟩,⟨⟨Z555,Z4037,(R Z7848 u118 118),Z555⟩,⟨Z1413,Z5007,Z1413,Z1413⟩,⟨(R u112 Z2280 112),Z5784,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,(R (R Z6650 u41 41) u105 105),Z3175,Z3175⟩⟩,⟨⟨Z737,Z4239,Z737,Z737⟩,⟨(R u32 Z1580 32),Z5197,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),Z5956,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3390,(R (R (R Z6910 u41 41) u74 74) u105 105),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z189,Z3660,(R (R Z7313 u41 41) u105 105),Z189⟩,⟨Z1023,Z4621,Z1023,Z1023⟩,⟨Z1854,Z5399,Z1854,Z1854⟩,⟨(R u55 Z2796 55),(R Z6184 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z357,Z3861,Z7554,Z357⟩,⟨(R u96 Z1245 96),Z4785,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5679,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,Z6398,Z3044,Z3044⟩⟩,⟨⟨(R Z612 u74 74),Z4103,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1451 96),Z5068,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2341,Z5814,Z2341,Z2341⟩,⟨(R u55 Z3228 55),Z6704,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z773,Z4307,Z773,Z773⟩,⟨(R u96 Z1643 96),Z5253,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R (R Z6004 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,Z7014,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3737,(R (R Z7382 u41 41) u105 105),Z262⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4669,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5480,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2892 u118 118),Z6239,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z405,Z3881,Z7630,Z405⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4901,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2207,Z5714,Z2207,Z2207⟩,⟨Z3087,Z6448,Z3087,Z3087⟩⟩,⟨⟨(R Z644 u9 9),Z4151,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5116,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2375 112),Z5836,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6784,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4389,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5274,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6046,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R (R Z7075 u41 41) u105 105),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7090 u118 118),(R u65 Z19 65)⟩,⟨Z922,Z4407,Z922,Z922⟩,⟨(R u98 Z1752 98),Z5293,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2626 u119 119),(R (R Z6074 u41 41) u105 105),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R Z270 u2 2),Z3759,Z7402,(R Z270 u2 2)⟩,⟨Z1113,Z4683,Z1113,Z1113⟩,⟨Z1940,Z5513,Z1940,Z1940⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6262,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z472,Z3975,(R (R Z7776 u41 41) u105 105),Z472⟩,⟨Z1333,Z4910,Z1333,Z1333⟩,⟨(R Z2215 u41 41),Z5731,(R Z2215 u41 41),(R Z2215 u41 41)⟩,⟨Z3101,(R (R Z6575 u41 41) u105 105),Z3101,Z3101⟩⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,⟨(R u32 Z1520 32),Z5133,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),Z5849,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z6791,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R (R Z7156 u41 41) u105 105),(R u65 Z127 65)⟩,⟨Z968,Z4499,Z968,Z968⟩,⟨Z1797,Z5336,Z1797,Z1797⟩,⟨Z2672,Z6112,Z2672,Z2672⟩⟩,⟨⟨Z300,Z3800,Z7460,Z300⟩,⟨(R u55 Z1168 55),Z4721,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1996 55),Z5565,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2988,Z6314,Z2988,Z2988⟩⟩,⟨⟨Z539,Z4015,Z7817,Z539⟩,⟨(R u89 Z1389 89),Z4942,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2249 48),Z5764,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3131 u57 57),(R Z6612 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z694,Z4203,Z694,Z694⟩,⟨(R u96 Z1558 96),Z5181,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),Z5868,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,(R (R Z6868 u41 41) u105 105),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z177,Z3617,(R (R (R Z7272 u41 41) u74 74) u105 105),Z177⟩,⟨Z1005,Z4575,Z1005,Z1005⟩,⟨Z1828,Z5376,Z1828,Z1828⟩,⟨Z2743,Z6160,Z2743,Z2743⟩⟩,⟨⟨Z344,Z3847,Z7499,Z344⟩,⟨(R u32 Z1218 32),Z4758,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5642,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6370,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z563,Z4047,Z563,Z563⟩,⟨(R u32 Z1424 32),Z5046,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2292,Z5794,Z2292,Z2292⟩,⟨Z3184,Z6664,Z3184,Z3184⟩⟩,⟨⟨Z742,Z4249,Z742,Z742⟩,⟨(R u96 Z1601 96),Z5217,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),Z5966,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3399,Z6937,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3670,(R (R Z7325 u41 41) u105 105),(R u1 Z195 1)⟩,⟨Z1029,Z4633,Z1029,Z1029⟩,⟨Z1869,Z5409,Z1869,Z1869⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R (R Z6208 u41 41) u74 74) u105 105),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z377,Z3868,Z7566,Z377⟩,⟨(R u89 Z1286 89),Z4816,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2074 112),Z5693,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3049,(R (R Z6422 u41 41) u105 105),Z3049,Z3049⟩⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,⟨Z1466,Z5077,Z1466,Z1466⟩,⟨(R Z2346 u105 105),Z5825,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3260,Z6716,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4333,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5259,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2506 113),Z6020,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3445,(R (R Z7021 u41 41) u105 105),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3506,(R (R Z7100 u41 41) u105 105),(R u65 Z62 65)⟩,⟨Z927,Z4419,Z927,Z927⟩,⟨(R u98 Z1756 98),Z5303,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2647,(R Z6082 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z287,Z3763,Z7409,Z287⟩,⟨(R Z1120 u21 21),Z4693,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1954,Z5540,Z1954,Z1954⟩,⟨Z2959,Z6270,Z2959,Z2959⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3985,(R (R Z7781 u41 41) u105 105),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1340 89),Z4921,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2233,Z5741,Z2233,Z2233⟩,⟨Z3107,(R Z6582 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R Z665 u69 69),Z4171,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1530 32),Z5142,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),Z5855,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z6804,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R Z7174 u74 74),Z139⟩,⟨Z980,Z4509,Z980,Z980⟩,⟨Z1801,Z5342,Z1801,Z1801⟩,⟨Z2676,Z6119,Z2676,Z2676⟩⟩,⟨⟨Z310,Z3814,(R (R Z7468 u41 41) u105 105),Z310⟩,⟨(R u85 Z1185 85),Z4729,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2010,Z5577,Z2010,Z2010⟩,⟨Z2994,(R (R Z6324 u41 41) u105 105),Z2994,Z2994⟩⟩,⟨⟨Z544,Z4023,(R (R Z7822 u41 41) u105 105),Z544⟩,⟨(R u89 Z1398 89),Z4969,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2260 48),Z5772,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u117 117),(R (R Z6630 u41 41) u105 105),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z719 u74 74),Z4213,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1573 32),Z5185,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),Z5872,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z182,Z3644,(R (R (R Z7277 u41 41) u74 74) u105 105),Z182⟩,⟨Z1014,Z4601,Z1014,Z1014⟩,⟨(R Z1844 u34 34),Z5388,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2754,Z6168,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u69 69),Z3854,(R (R Z7539 u41 41) u105 105),(R Z348 u69 69)⟩,⟨(R u96 Z1232 96),Z4767,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z5649,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,Z6378,Z3032,Z3032⟩⟩,⟨⟨Z573,Z4059,Z573,Z573⟩,⟨(R u32 Z1431 32),Z5058,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2315,Z5805,Z2315,Z2315⟩,⟨(R Z3206 u118 118),Z6672,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z747,Z4267,Z747,Z747⟩,⟨(R u96 Z1605 96),Z5230,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),Z5978,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3424,(R (R Z6952 u41 41) u105 105),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3708,Z7364,(R u1 Z207 1)⟩,⟨Z1037,Z4643,Z1037,Z1037⟩,⟨Z1892,Z5414,Z1892,Z1892⟩,⟨(R u55 Z2841 55),(R (R Z6216 u74 74) u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z382,Z3873,(R (R Z7612 u41 41) u105 105),Z382⟩,⟨(R u89 Z1293 89),Z4854,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2159 u41 41),Z5701,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3054,(R Z6430 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z627,Z4127,Z627,Z627⟩,⟨(R u89 Z1499 89),Z5087,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2351 48),Z5829,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6741 u41 41) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4355,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5263,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2550 113),Z6030,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R Z7040 u74 74),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3512,Z7144,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z933 u81 81),Z4459,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5308,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6094,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3769,(R Z7418 u118 118),Z291⟩,⟨(R u85 Z1126 85),Z4701,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z1963 98),Z5548,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6282,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z3995,Z7795,Z518⟩,⟨Z1360,Z4931,Z1360,Z1360⟩,⟨(R Z2238 u105 105),Z5745,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3114,Z6596,Z3114,Z3114⟩⟩,⟨⟨(R Z670 u69 69),Z4181,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1534 32),Z5146,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z5859,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z6848,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3577,(R (R (R Z7195 u41 41) u74 74) u105 105),Z160⟩,⟨(R Z985 u81 81),Z4533,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1811,Z5359,Z1811,Z1811⟩,⟨Z2680,Z6138,Z2680,Z2680⟩⟩,⟨⟨(R Z323 u3 3),Z3821,(R (R Z7473 u41 41) u105 105),(R Z323 u3 3)⟩,⟨Z1201,Z4737,Z1201,Z1201⟩,⟨Z2021,Z5584,Z2021,Z2021⟩,⟨Z2998,(R Z6332 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z548,Z4031,(R (R Z7830 u41 41) u105 105),Z548⟩,⟨(R u89 Z1402 89),Z4998,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2274 112),Z5777,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u117 117),(R (R Z6644 u41 41) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z724,Z4231,Z724,Z724⟩,⟨(R u32 Z1577 32),Z5191,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R Z5934 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,(R Z6896 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z186,Z3651,(R Z7292 u74 74),Z186⟩,⟨Z1018,Z4615,Z1018,Z1018⟩,⟨(R u98 Z1848 98),Z5393,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2759 u50 50),(R Z6178 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z353,Z3858,(R (R Z7549 u41 41) u105 105),Z353⟩,⟨(R u96 Z1241 96),Z4776,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5668,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,Z6390,Z3041,Z3041⟩⟩,⟨⟨Z590,Z4095,Z590,Z590⟩,⟨(R u96 Z1445 96),Z5063,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2330,Z5811,Z2330,Z2330⟩,⟨Z3211,(R Z6686 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z765,Z4299,Z765,Z765⟩,⟨(R u32 Z1628 32),Z5247,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z5998,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,Z7003,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z251,Z3721,(R (R (R Z7378 u41 41) u105 105) u118 118),Z251⟩,⟨Z1041,Z4659,Z1041,Z1041⟩,⟨Z1899,Z5453,Z1899,Z1899⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6230 u74 74),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z401,Z3878,(R (R Z7617 u41 41) u105 105),Z401⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4875,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2185 u74 74) u105 105),Z5707,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3078,Z6442,Z3078,Z3078⟩⟩,⟨⟨(R Z640 u9 9),Z4143,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1505 89),Z5098,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2362 48),Z5833,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6757 u41 41) u74 74) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4367,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1656 96),Z5267,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2557 113),Z6040,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R (R Z7061 u41 41) u105 105),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3531,Z7151,(R u65 Z117 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4483,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5330,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2664,(R Z6104 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R Z295 u69 69),Z3793,(R (R Z7454 u41 41) u105 105),(R Z295 u69 69)⟩,⟨Z1148,Z4713,Z1148,Z1148⟩,⟨(R u55 Z1989 55),Z5561,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2983,Z6292,Z2983,Z2983⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4005,(R (R Z7801 u41 41) u105 105),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1382 u25 25),Z4938,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨Z3121,(R (R Z6602 u41 41) u105 105),Z3121,Z3121⟩⟩,⟨⟨Z678,Z4189,Z678,Z678⟩,⟨(R u96 Z1548 96),Z5164,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),Z5863,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R (R Z6863 u41 41) u105 105),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3613,(R (R (R Z7220 u41 41) u74 74) u105 105),(R (R Z165 u2 2) u3 3)⟩,⟨Z992,Z4549,Z992,Z992⟩,⟨(R Z1815 u97 97),Z5368,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6148,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z333,Z3827,(R Z7482 u118 118),Z333⟩,⟨(R u32 Z1210 32),Z4751,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2027 u119 119),Z5603,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3009,Z6346,Z3009,Z3009⟩⟩,⟨⟨Z559,Z4039,Z559,Z559⟩,⟨(R u32 Z1414 32),Z5015,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),Z5785,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,(R (R Z6652 u41 41) u105 105),Z3176,Z3176⟩⟩,⟨⟨Z738,Z4241,Z738,Z738⟩,⟨(R u32 Z1581 32),Z5198,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),Z5958,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3393,(R Z6916 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z190,Z3661,(R Z7315 u118 118),Z190⟩,⟨Z1024,Z4623,Z1024,Z1024⟩,⟨(R u98 Z1856 98),Z5404,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u55 Z2797 55),(R Z6198 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z359,Z3862,(R Z7558 u118 118),Z359⟩,⟨(R u96 Z1247 96),Z4788,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z5681,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3045,Z6400,Z3045,Z3045⟩⟩,⟨⟨(R Z613 u74 74),Z4107,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1452 96),Z5069,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2342 u105 105),Z5815,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3234,Z6708,Z3234,Z3234⟩⟩,⟨⟨Z774,Z4309,Z774,Z774⟩,⟨(R u96 Z1644 96),Z5254,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),Z6006,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,(R (R Z7016 u41 41) u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3739,Z7386,Z263⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4673,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5487,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2921 113),Z6240,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,Z7631,(R u65 Z443 65)⟩,⟨Z1307,Z4903,Z1307,Z1307⟩,⟨Z2208,Z5724,Z2208,Z2208⟩,⟨Z3092,Z6570,Z3092,Z3092⟩⟩,⟨⟨Z645,Z4155,Z645,Z645⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5122,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2376 112),Z5837,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R (R Z6786 u41 41) u105 105),Z3317,Z3317⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4397,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5283,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6048,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,Z7082,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38474 ok38474)
