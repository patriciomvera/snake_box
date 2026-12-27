import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38886 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 10920724719606218129416) (lf 6346391613663047041048) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7181295627) (lf 891801246301208588) (lf 7181295627) (lf 7181295627)) (node (lf 136355549880520) (lf 7748515298953851863062) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 95118293082253) (lf 3293523) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 7896161310237346398232) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 945864784204152902) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107241) (lf 8781541981979301953572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 7527046288075924013086) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068487) (lf 6051171644292049518604) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445145505848) (lf 1071964470836232242) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 8707556835206096961550) (lf 8389369885) (lf 8389369885)) (lf 1056881))) (node (node (node (lf 40133315338245) (lf 3227955) (lf 40133315338245) (lf 40133315338245)) (node (lf 8560118009301034107016) (lf 6641584554839210524696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724033677) (lf 1107974028549603342) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 107762474844186) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067841052682) (lf 3514795) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443220149) (lf 9297870667660967264284) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970954113218) (lf 7231763262812585050120) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 13153894450) (lf 16846315731) (lf 16846315731))) (node (node (lf 117659959230615) (lf 963849490866135056) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107357) (lf 7896044219945569435678) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 90169349013516) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 1099009158747635762) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882915351) (lf 963886881576763476) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762757857351) (lf 7896107283534492270646) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 137448483930126) (lf 6375989279) (lf 6375989279)) (lf 3482023))) (node (node (node (lf 92369178460297) (lf 3408193) (lf 92369178460297) (lf 92369178460297)) (node (lf 8707709976289488437388) (lf 6715398552731947221016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989263) (lf 882795697723179044) (lf 6375989263) (lf 6375989263)) (node (lf 130307900154029) (lf 9076680874462378754074) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927837190414786698) (lf 3211631) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 8043600157037493141532) (lf 3825655861) (lf 3825655861)) (node (lf 16443416787) (lf 7305649318299359805448) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 137452107808836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17044376608779) (lf 900827138327379996) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325103) (lf 8855419026968287068190) (lf 12819325103) (lf 12819325103)) (node (lf 6241869907) (lf 134149814779916) (lf 6241869907) (lf 6241869907)) (node (lf 68727732019261) (lf 9076861041537218084932) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191210140627843104910) (lf 8043483056850111528976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 9150539933640156676168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056857) (lf 8781596013080202592270) (lf 1056857) (lf 1056857)) (lf 3244303))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 7822239225953552613400) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 15972810785) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648378493627121710) (lf 882795691481907236) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 97316510998665) (lf 3309943) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 8855419025868775440412) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 891787497708077064) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 134155988795496) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102814874558603) (lf 927833887449874467) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056825) (lf 7600896320263237877800) (lf 1056825) (lf 1056825)) (node (lf 138003407855771) (lf 8781695091172493295628) (lf 138003407855771) (lf 138003407855771)) (lf 1139548160517701820)) (node (node (lf 10773096719422698307588) (lf 7600959357463881646096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035209) (lf 891801246032773128) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990891) (lf 8560027923010472411158) (lf 1990891) (lf 1990891)) (lf 3195163)))) (node (node (node (node (lf 1597579) (lf 3506473) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 6862900447727854010392) (lf 12416524453) (lf 12416524453)) (node (lf 1486246156383649802) (lf 1107974028415385612) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 1117024664621220008) (lf 9003056025554968707094) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 774704907479523466) (lf 3490133) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1378133375436873762) (lf 6420178592157042720796) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 8781596025174830497828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447049751) (lf 3539325) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 8043564129339985739806) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 8559928838321111941132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 1071965570347876402) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832345243) (lf 927851487487967304) (lf 14832345243) (lf 14832345243)) (node (lf 46734412128261) (lf 7822320302841473335342) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832853149) (lf 7748371179367729233934) (lf 14832853149) (lf 14832853149)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 3375413) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 7527028270378879615000) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886822541) (lf 1044923634303172630) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 129752707727386) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87420906365067) (lf 3228003) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258007) (lf 6862963500321660567580) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 9076437670186895654920) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 15838576690) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330428900450345598984) (lf 1135014318145765392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091061) (lf 9297996769550045495326) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 7748371178268217606156) (lf 14564384981) (lf 14564384981)) (node (lf 16980599003) (lf 1126035154961088562) (lf 16980599003) (lf 16980599003))) (node (node (lf 34636696838159) (lf 5829855753602429288464) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 8043681238323460374586) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1062927584633176078) (lf 14967070879) (lf 14967070879)) (lf 3211529))) (node (node (node (lf 900812294652559497) (lf 3522881) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1360121175547961358) (lf 7600842268271616311320) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 100949364644900102929432590) (lf 1056818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 8781713113267584204826) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 3408241) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 7822257242551085383708) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 9224110701968642834440) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863572) (lf 130855172161606) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 50029725442059) (lf 981891931620196380) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292319) (lf 7600833269868454576168) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 891789696731332620) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 9224480030123436720196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 7526983229984559317008) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 88521021857818) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827033) (lf 8781695092272004923406) (lf 1827033) (lf 1827033)) (lf 3522833))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9297978751853001097240) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 16510099574) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 1071946878650040356) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064487963) (lf 6641584558137745408030) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215052822) (lf 8560172030501967134728) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 134156257230956) (lf 16577880247) (lf 16577880247))) (node (node (lf 120407194820747) (lf 963877534184423468) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564857) (lf 7896107275837910876200) (lf 1564857) (lf 1564857)) (node (lf 1126020867820241050) (lf 9076861010750892507148) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16846348479)) (node (node (lf 98967590600869) (lf 5829873772398985314328) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560226109437932765320) (lf 1098966828892192776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 10066739222) (lf 1908841) (lf 1908841)) (lf 3326235)))) (node (node (node (node (lf 4630585349) (lf 3506477) (lf 4630585349) (lf 4630585349)) (node (lf 15637815465) (lf 7822131139562495524888) (lf 15637815465) (lf 15637815465)) (node (lf 5436448837) (lf 9530515470) (lf 5436448837) (lf 5436448837)) (node (lf 893035) (lf 9003083047152732979222) (lf 893035) (lf 893035))) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363464596172608782372) (lf 7379409283991684235292) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 185823505580115) (lf 7305541231908302716936) (lf 185823505580115) (lf 185823505580115)) (node (lf 1085498367919390896) (lf 9076843009546522525732) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1252047979033067543) (lf 684626310546522128) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 6863008537417445982238) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 9224011624975863758860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933496) (lf 1071972167417741362) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861581) (lf 1117002671837872200) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857246212) (lf 7379517383576880857140) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353229) (lf 107761669537806) (lf 16980353229) (lf 16980353229)) (lf 3285391))) (node (node (node (lf 9740205143287027277828) (lf 3408183) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304007577741) (lf 8043537104443686584344) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 1125988427595989014) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68726792233005) (lf 137449289236506) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 3178857) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570728470) (lf 9297933718055750565916) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12544308438262711230532) (lf 7305586267904576503816) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675407239156768820) (lf 16778215474) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10268893321) (lf 878300893584719896) (lf 10268893321) (lf 10268893321)) (node (lf 9298010295745849426076) (lf 7896107270340352737310) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368585) (lf 9224110704167666089996) (lf 14564368585) (lf 14564368585)) (node (lf 16846250203) (lf 9002956971651933814852) (lf 16846250203) (lf 16846250203))) (node (node (lf 87421577519247) (lf 7526956208386795044880) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570228418) (lf 8043744288718243676218) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827023) (lf 8560172033800502018062) (lf 1827023) (lf 1827023)) (lf 3326217))) (node (node (node (lf 106507) (lf 3227973) (lf 106507) (lf 106507)) (node (lf 11142328850567662002190) (lf 9150368770466037219352) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131406606491847) (lf 13288874054) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135037413930401964) (lf 108862657576996) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44533509398537) (lf 3539313) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 115457848393736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135043461982617780) (lf 127557442535506) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738707979) (lf 878304192522305566) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564831) (lf 7600869298665473605672) (lf 1564831) (lf 1564831)) (node (lf 8255135771) (lf 9002893890470824935436) (lf 8255135771) (lf 8255135771)) (node (lf 139105067245789) (lf 8781713144053909782610) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319069) (lf 7379472327789397770256) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 725157614459142152) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 8781713106670514438158) (lf 1810641) (lf 1810641)) (lf 3277079))) (node (node (node (lf 81000834017446539126980612) (lf 3342667) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 8043618169236979400728) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 16778272890) (lf 5436416017) (lf 5436416017)) (node (lf 16040714415) (lf 7748515306650433257508) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474329) (lf 3539321) (lf 14295474329) (lf 14295474329)) (node (lf 67623924949019) (lf 7527028273677414498334) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415303) (lf 8781541966586139164680) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 135255903092846) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983818403978) (lf 900815587817930787) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548465) (lf 7896134297435675148328) (lf 1548465) (lf 1548465)) (node (lf 6241869901) (lf 6051207674188580175886) (lf 6241869901) (lf 6241869901)) (lf 16577847519)) (node (node (lf 12081004709) (lf 6862891440528599253016) (lf 12081004709) (lf 12081004709)) (node (lf 6107553869) (lf 725162012774154252) (lf 6107553869) (lf 6107553869)) (node (lf 1621361844068098120) (lf 127553416003606) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3473693)))) (node (node (node (node (lf 9592613182895642705925) (lf 3457327) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 97318121808009) (lf 9150296712871999160344) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315496973) (lf 1044923633766301710) (lf 7315496973) (lf 7315496973)) (node (lf 16040960235) (lf 7231862351899992031258) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361361107) (lf 9224002615577585745928) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 9076870031144286797860) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782161559) (lf 774698303698001936) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 7379535385880762466334) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 6051225687487578062860) (lf 5973401673) (lf 5973401673)) (node (lf 1121530463204868280) (lf 1108013059601662002) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8117414157133615939724) (lf 963883583041880142) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 116561655931074) (lf 7379535399074901999670) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376087631) (lf 129751902421006) (lf 6376087631) (lf 6376087631)) (lf 3350935))) (node (node (node (lf 79791760605869320014209028) (lf 3391803) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130304812884109) (lf 7527046284777389129752) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 882794047985975322) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 1107970178647736346) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113811198697611) (lf 3342697) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454263) (lf 6862999529118679597084) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206611) (lf 9224065665972369047560) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320629) (lf 129755526299716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 12416393353) (lf 12416393353)) (node (lf 4228341791) (lf 8043699237328807100446) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 115458116829196) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 9003056050843736145988) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 6862891436130552741904) (lf 122606218076303) (lf 122606218076303)) (node (lf 44535120453641) (lf 7600977402648716738632) (lf 44535120453641) (lf 44535120453641)) (node (lf 778321) (lf 9076680867865308987406) (lf 778321) (lf 778321)) (lf 3293453))) (node (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 12819226767) (lf 7600869289869380583448) (lf 12819226767) (lf 12819226767)) (node (lf 1071978771065200838) (lf 15570108449) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856700463) (lf 130852890460196) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 3342709) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 8043699236229295472668) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907539) (lf 134149546344456) (lf 65427317907539) (lf 65427317907539)) (node (lf 205616728432694) (lf 135254024044626) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 10404369013426501148682) (lf 981891931754414110) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1056831) (lf 7822239234749645635624) (lf 1056831) (lf 1056831)) (node (lf 138003542139035) (lf 9002902897670079692812) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527037) (lf 9003083092232709718120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 417827) (lf 7895990169053459496976) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 10805641224) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 84672461881366) (lf 1712289) (lf 1712289)) (lf 3424537))) (node (node (node (lf 112709673787531) (lf 3162451) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686381) (lf 7822347312344609701912) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 135250735710258) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913457) (lf 9002893903664964468772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14228357272) (lf 3277179) (lf 14228357272) (lf 14228357272)) (node (lf 138001394393243) (lf 9150341752166807830558) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631447) (lf 9003056017858387312648) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440295481) (lf 137455463252086) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51129237069837) (lf 963877534721294388) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 9150548923247225389096) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 8781325797102559870990) (lf 8389369941) (lf 8389369941)) (lf 137454927200446)) (node (node (lf 1491112) (lf 8043483061248158040088) (lf 1491112) (lf 1491112)) (node (lf 6107537419) (lf 10805673996) (lf 6107537419) (lf 6107537419)) (node (lf 136905372803273) (lf 135249997512726) (lf 136905372803273) (lf 136905372803273)) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 286725) (lf 286725)) (node (lf 10920940896786848227336) (lf 6420178589958019465240) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7181393931) (lf 945844441829752844) (lf 7181393931) (lf 7181393931)) (node (lf 136355549880488) (lf 8781532967083465801750) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 112710479126669) (lf 3342675) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289668611578937106466) (lf 9150548914451132366872) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16174948553) (lf 1044943976006484038) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 9224263839749136498724) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 30238650343447) (lf 3441021) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451571470490) (lf 8043555122140730982430) (lf 137451571470490) (lf 137451571470490)) (node (lf 122609976533143) (lf 78074720927756) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955257345633878072) (lf 1126007667169984562) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164998020239958028) (lf 1135014320964337722) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 8043618181331607306286) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 90169483231246) (lf 14832853205) (lf 14832853205)) (lf 3162371))) (node (node (node (lf 22541666164741) (lf 3277107) (lf 22541666164741) (lf 22541666164741)) (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1125988427059118094) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 108861986488346) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593105863934074890) (lf 3539297) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443154597) (lf 6862945485923151052828) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 7748272096877392019464) (lf 1744981) (lf 1744981)) (node (lf 1126035163149394130) (lf 13288128562) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 963870386419859607) (lf 963877532305375248) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091067) (lf 8043618172535514284062) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 738667308058443788) (lf 5973385241) (lf 5973385241)) (node (lf 1702428286225432634) (lf 1108016358136594482) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 34636696870927) (lf 1135023667417153620) (lf 34636696870927) (lf 34636696870927)) (node (lf 179225630408775) (lf 9150485880549023481910) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 882783596854001678) (lf 14967070935) (lf 14967070935)) (lf 3514795))) (node (node (node (lf 109961364504713) (lf 3440961) (lf 109961364504713) (lf 109961364504713)) (node (lf 1433647) (lf 6862972505321892069400) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 1098968479837356068) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091597) (lf 9224254827052323602458) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837191354318991) (lf 3244399) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655849) (lf 7379535384781250838556) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 7748371176069194350600) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 115462009143366) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 927848736091652124) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 9150566932148176764958) (lf 12819325087) (lf 12819325087)) (node (lf 51133398278171) (lf 135249326424076) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366077) (lf 9003083072441500418116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843072142) (lf 6346391609265000529936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 9150548940839411433544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056849) (lf 9002956941965119864846) (lf 1056849) (lf 1056849)) (lf 3440913))) (node (node (node (lf 15944059559941) (lf 3342663) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583703087) (lf 7896026202248525037592) (lf 7583703087) (lf 7583703087)) (node (lf 1071978770998018190) (lf 15973228654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 891802890870865956) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 3342711) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 1044909887320375304) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130775) (lf 135255500439656) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603019) (lf 963877533915988008) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056817) (lf 8043618178033072422952) (lf 1056817) (lf 1056817)) (node (lf 1126021967399051474) (lf 9003056020057410568204) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 1139544861982818492)) (node (node (lf 10773132748219717271556) (lf 7600977371862391160848) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107668906121) (lf 945844441561317384) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925315) (lf 8707601875600417259542) (lf 1925315) (lf 1925315)) (lf 3244315)))) (node (node (node (node (lf 1589386) (lf 3391789) (lf 1589386) (lf 1589386)) (node (lf 11342749833) (lf 7379409281792660979736) (lf 11342749833) (lf 11342749833)) (node (lf 1486246157188956170) (lf 725162012908371982) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 1925227) (lf 9076843001849941131286) (lf 1925227) (lf 1925227))) (node (node (lf 918820095555379338) (lf 3539285) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 76974940848136) (lf 50033618231379) (lf 50033618231379)) (node (lf 132506789224625) (lf 9076743930354720194596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1252030385236410391) (lf 3383707) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124077) (lf 6862999530218191224862) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 8707502790911056789516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238745) (lf 1098987168514752562) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914386186381) (lf 1080973869248479267) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857270853) (lf 7896107279136445759534) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832804045) (lf 8781388847497343172622) (lf 14832804045) (lf 14832804045)) (lf 3227907))) (node (node (node (lf 40134926016521) (lf 3391797) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 7600815246673852039192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 1062938032812687382) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 130852219371546) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387275) (lf 3260771) (lf 96216999387275) (lf 96216999387275)) (node (lf 65425170161687) (lf 7379472334386467536924) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544200349672429731908) (lf 9224011622776840503304) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528305913909) (lf 15972810802) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774806) (lf 878288798956634136) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12684992669) (lf 7527172388865490616350) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 8707601870102859120652) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229371) (lf 9076689904751377694788) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882882575) (lf 6346364587667236257808) (lf 52228882882575) (lf 52228882882575)) (node (lf 963883583378350274) (lf 8043699252721969889338) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038159) (lf 1071934784022134798) (lf 14967038159) (lf 14967038159)) (lf 3227913))) (node (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 1360147564766560303) (lf 7822203197156533583896) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 131405666967751) (lf 13153894433) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063399416012) (lf 9003083049351756234778) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 26939175854089) (lf 3457393) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639541) (lf 7896044218846057807900) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 9127215112) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982863540) (lf 134153707094086) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 50031738724379) (lf 1080949679992365084) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564855) (lf 7379481348182792060968) (lf 1564855) (lf 1564855)) (node (lf 8255135827) (lf 1044912086343630860) (lf 8255135827) (lf 8255135827)) (node (lf 114852675792889672121417788) (lf 9224317901636362715206) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270361) (lf 7895918111459421437968) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 134151224172660) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 9003056021156922195982) (lf 1827025) (lf 1827025)) (lf 3162391))) (node (node (node (lf 24740957888517) (lf 3244363) (lf 24740957888517) (lf 24740957888517)) (node (lf 7583703057) (lf 7379535382582227583000) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 16509837430) (lf 5436448841) (lf 5436448841)) (node (lf 16040943823) (lf 1098968476816916516) (lf 16040943823) (lf 16040943823))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624059232283) (lf 6715371534432717832222) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748167) (lf 9002893888271801679880) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 135255768875116) (lf 16577650871) (lf 16577650871))) (node (node (lf 837756402579759242) (lf 1080958476085461027) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564849) (lf 9150485872852442087464) (lf 1564849) (lf 1564849)) (node (lf 1126021967331868826) (lf 9076870017950147264524) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 16846282975)) (node (node (lf 98967590600869) (lf 6198808653873847435288) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560262138234951729288) (lf 1107974028146950152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 107762206408726) (lf 66528037642313) (lf 66528037642313)) (lf 3375389)))) (node (node (node (node (lf 2483134469) (lf 3522861) (lf 2483134469) (lf 2483134469)) (node (lf 12416524425) (lf 7895918115857467949080) (lf 12416524425) (lf 12416524425)) (node (lf 7315497029) (lf 88520215904270) (lf 7315497029) (lf 7315497029)) (node (lf 8255299691) (lf 9076870023447705403414) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 7526983236581629083676) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823505596499) (lf 8559919828922833928200) (lf 185823505596499) (lf 185823505596499)) (node (lf 1085498367650955440) (lf 9224416962136467374116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1252047979033116695) (lf 878285499884830736) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 7379517371482252951582) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 6051207673089068548108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 1126015363751493682) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832345229) (lf 1135017070347386952) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 8043618184630142189620) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 108861181181966) (lf 14832738461) (lf 14832738461)) (lf 3293443))) (node (node (node (lf 9740205152083120300036) (lf 3424567) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915460010125) (lf 8855193843688383250456) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298815628) (lf 738678859909857306) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13429788193594314407980) (lf 882790193923768346) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113811198713999) (lf 3211625) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639127) (lf 6715398554930970476572) (lf 12416639127) (lf 12416639127)) (node (lf 119311307530437) (lf 8559964864919107715080) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675405039931916340) (lf 108864805060676) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12416393367) (lf 900827138058944536) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 8043681222930297585694) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 9395650572) (lf 16711885013) (lf 16711885013)) (node (lf 16846119099) (lf 9076743947946906239044) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014032031895) (lf 7895891089861657165840) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 8707745986390446866446) (lf 14966972575) (lf 14966972575)) (lf 3178765))) (node (node (node (lf 1812062219) (lf 3260741) (lf 1812062219) (lf 1812062219)) (node (lf 1360147564766552078) (lf 9297942723055982067736) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 122609439662223) (lf 14093533217) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063399170220) (lf 115459727441956) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072140) (lf 3178869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 9297996768450533867548) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 129756465823826) (lf 2023543) (lf 2023543))) (node (node (lf 10404224882845128286218) (lf 900806791724818462) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516157) (lf 7896017203845363302440) (lf 516157) (lf 516157)) (node (lf 104576584825608357357961242) (lf 9076680866765797359628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 9003083080138081812562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319065) (lf 7600833256674315042832) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 725162012505718792) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 9003083042754686468110) (lf 1810593) (lf 1810593)) (lf 3293463))) (node (node (node (lf 81000834017453136196747268) (lf 3457357) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686383) (lf 7600959361861928157208) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 108862456250418) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913600174) (lf 8560172045895129923620) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295670937) (lf 3187075) (lf 14295670937) (lf 14295670937)) (node (lf 11584834534455804051482) (lf 7822176178857304195102) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441649815) (lf 9002902895471056437256) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393817) (lf 137454926381166) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 981886983952621706) (lf 900827139535339566) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548449) (lf 9150512894450206359592) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 82472901722126) (lf 8389369947) (lf 8389369947)) (lf 16577847487)) (node (node (lf 12282355881) (lf 7379400274593406222360) (lf 12282355881) (lf 12282355881)) (node (lf 7181295693) (lf 725164211797442572) (lf 7181295693) (lf 7181295693)) (node (lf 1621361844068098088) (lf 129752439291926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3490077)))) (node (node (node (node (lf 1122313) (lf 3506479) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9297870665461944008728) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 1062938032275816462) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 7748371185964799000602) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794827) (lf 3440993) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443187381) (lf 8043492070646436053020) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739748034) (lf 5534662808028219293704) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16443662547) (lf 9224443983734231646244) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 900799095143424016) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 7527109338470707314718) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 84671790792716) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 1126027458379579442) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 1080977167783411747) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 8043618185729653817398) (lf 116561924366530) (lf 116561924366530)) (node (lf 6376087583) (lf 130851414065166) (lf 6376087583) (lf 6376087583)) (lf 3391749))) (node (node (node (lf 92919001391241) (lf 3473723) (lf 92919001391241) (lf 92919001391241)) (node (lf 846773498580074636) (lf 7600833261072361553944) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 945844442769276954) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873069) (lf 1125984577425653786) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113811198828687) (lf 3178861) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 8043591149838238384156) (lf 16577388695) (lf 16577388695)) (node (lf 14832804051) (lf 90169080578056) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 130855037943876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563877001) (lf 878288799225069596) (lf 14563877001) (lf 14563877001)) (node (lf 4228309023) (lf 8043708244528061857822) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 127552744914956) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084845) (lf 9224416979728653418564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7010483411371519295630) (lf 7379400270195359711248) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 48933166964745) (lf 8855355999663247949896) (lf 48933166964745) (lf 48933166964745)) (node (lf 761945) (lf 9224254820455253835790) (lf 761945) (lf 761945)) (lf 3326221))) (node (node (node (lf 10403029131) (lf 3211591) (lf 10403029131) (lf 10403029131)) (node (lf 16040583343) (lf 7896017195049270280216) (lf 16040583343) (lf 16040583343)) (node (lf 999913480378695822) (lf 15570575464) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1648379043718709326) (lf 134151425392676) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 97316511015053) (lf 3211639) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 8043708243428550230044) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470487) (lf 135249057988616) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684412239320891446) (lf 137453047332946) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 87421711769739) (lf 1080950779503992862) (lf 87421711769739) (lf 87421711769739)) (node (lf 499769) (lf 8043600163634562908200) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 8560235083095773691916) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104127525053) (lf 9224444021117626990696) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 7896026197850478526480) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 9127862280) (lf 128107668906181) (lf 128107668906181)) (node (lf 999920078052524192) (lf 9224065673668950442006) (lf 999920078052524192) (lf 999920078052524192)) (lf 3473689))) (node (node (node (lf 95118293049483) (lf 3195219) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879653521) (lf 7896134288639582126104) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 891820489163980868) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 9076680879959936892964) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 116560313417880) (lf 3309947) (lf 116560313417880) (lf 116560313417880)) (node (lf 138001528610971) (lf 9297915704756752678942) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164807) (lf 9224416946743304585224) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 891820483057057842) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478020867438799962124) (lf 900819985864507427) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 855787295642878112) (lf 8043618180232095678508) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6241820701) (lf 9002686725987477143566) (lf 6241820701) (lf 6241820701)) (lf 135255903944894)) (node (node (lf 1491118) (lf 9150287705672744402968) (lf 1491118) (lf 1491118)) (node (lf 7181279243) (lf 9396297740) (lf 7181279243) (lf 7181279243)) (node (lf 136905372803241) (lf 137449020801046) (lf 136905372803241) (lf 136905372803241)) (lf 3195173))))) (node (node (node (node (node (lf 286731) (lf 3424553) (lf 286731) (lf 286731)) (node (lf 89464347826477860678565896) (lf 6641539518842936737816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188972620) (lf 1044923633632083980) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 131957033337000) (lf 8781596017478249103382) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378131176279400482) (lf 6198817663272125448220) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027399313) (lf 1126029660020228204) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 8560235096289913225252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705688218) (lf 6862972508620426952734) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804653068439) (lf 7231763265011608305676) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775554793) (lf 1044943972181000242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361549) (lf 918844280247222307) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 7527172397661583638574) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 738668407570071566) (lf 14832853197) (lf 14832853197)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 3309875) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403915789) (lf 6862945483724127797272) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 10066599958) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 115459056353306) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593105864873607183) (lf 3162467) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1098981675520925860) (lf 7379454319987958022172) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48933972369477) (lf 8559928836122088685576) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 14093533234) (lf 2007157) (lf 2007157))) (node (node (lf 117659959279767) (lf 1080943082922598416) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685058221) (lf 8855274911780210950174) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 7231862344203410636812) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 1126030756914511922) (lf 16980599027) (lf 16980599027))) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167279687) (lf 7896134305132256542774) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 891790796242960398) (lf 14967070927) (lf 14967070927)) (lf 3547567))) (node (node (node (lf 109962438246537) (lf 3473729) (lf 109962438246537) (lf 109962438246537)) (node (lf 61026184060943) (lf 7379481339386699038744) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 409633) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 7748524308352129875994) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354310794) (lf 3285391) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 7527109337371195686940) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 9002749773083725561864) (lf 14564368581) (lf 14564368581)) (node (lf 136905641074869) (lf 127556637229126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 954870333855924252) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564859) (lf 9298140884738121613342) (lf 1564859) (lf 1564859)) (node (lf 67626206978075) (lf 137448349712396) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658419804) (lf 9076870048736472842308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1318945) (lf 6862900443329807499280) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 88520082333708) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194915959185433296928) (lf 9076743918260092289038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457297))) (node (node (node (lf 24740957921293) (lf 3490121) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 8043600154838469885976) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 16375513121) (lf 5436465229) (lf 5436465229)) (node (lf 16175194319) (lf 945846087204618276) (lf 16175194319) (lf 16175194319))) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622809) (lf 9298140883638609985564) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 1071931485487251464) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 137454523727976) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 1135014319756378152) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 7600959370658021179432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 999920078253867162) (lf 9224416948942327840780) (lf 999920078253867162) (lf 999920078253867162)) (lf 16846348527)) (node (node (lf 10773132750418740527108) (lf 7896125277042280857616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560262142083443769540) (lf 1044923633363648520) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 8781388851895389683734) (lf 1990851) (lf 1990851)) (lf 3277083)))) (node (node (node (node (lf 872488965) (lf 3440941) (lf 872488965) (lf 872488965)) (node (lf 15637749925) (lf 7526983234382605828120) (lf 15637749925) (lf 15637749925)) (node (lf 1486246157188972554) (lf 9529729038) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 7449976939) (lf 8781713111068560949270) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401546) (lf 3359063) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538661834789) (lf 6715326497336932417564) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 630578717978099720) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1085498367919587536) (lf 9224317882944665042980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1252047977422454807) (lf 107214597963811) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124061) (lf 7379508364282998194206) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571222) (lf 9002650696090946486284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238713) (lf 1107994367903711282) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230797) (lf 1080973874818842696) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459208065542299652) (lf 8043681231726390607918) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16980353237) (lf 9076536752677232869390) (lf 16980353237) (lf 16980353237)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 7822176175558769311768) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298815684) (lf 1071945232067444758) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930605) (lf 134150754304026) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431691) (lf 3309923) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437260579666835947542) (lf 7600833263271384809500) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12544308438262711230546) (lf 6051207670890045292552) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 16375513138) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210760) (lf 878294296514854936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 7600959365160463040542) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 9002749775282748817420) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 8560235113882099269700) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664369572614550798358) (lf 6641512492847125954576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113263121064130) (lf 8043708259921224646714) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827031) (lf 1125977980355887118) (lf 1827031) (lf 1827031)) (lf 3260681))) (node (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 1360147563827027982) (lf 7895990173451506008088) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 114912858267791) (lf 13154656324) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399415980) (lf 11006263332) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 8043618171436002656284) (lf 3825541145) (lf 3825541145)) (node (lf 16443482325) (lf 107761266884616) (lf 16443482325) (lf 16443482325)) (node (lf 1117027414004367540) (lf 135253218738246) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 50029859659787) (lf 1134992876326117404) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819226783) (lf 6715425583125804515368) (lf 12819226783) (lf 12819226783)) (node (lf 6107586587) (lf 7305793435686459179020) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792886373586534460) (lf 8781695123058330501190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270353) (lf 8043492064049366286352) (lf 270353) (lf 270353)) (node (lf 128107132035271) (lf 137449759055994) (lf 128107132035271) (lf 128107132035271)) (node (lf 1826977) (lf 9076842997451894620174) (lf 1826977) (lf 1826977)) (lf 3211543))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 7600896311467144855576) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 16778215457) (lf 7583965261) (lf 7583965261)) (node (lf 16040943791) (lf 1107975676205875236) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576115739) (lf 6862945487022662680606) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804250415315) (lf 9076680864566774104072) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117028513516011702) (lf 137454792163436) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 981871590655615114) (lf 1135001672419213347) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564833) (lf 9298059825442386935848) (lf 1564833) (lf 1564833)) (node (lf 1810525) (lf 9224470992137856385036) (lf 1810525) (lf 1810525)) (lf 16846282943)) (node (node (lf 11544101029) (lf 6346382606463792283672) (lf 11544101029) (lf 11544101029)) (node (lf 8560262142083443769480) (lf 1125988426656464904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 108861718052886) (lf 66528037642281) (lf 66528037642281)) (lf 3391773)))) (node (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 15637881001) (lf 8043492068447412797464) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 882794047180668942) (lf 5167947789) (lf 5167947789)) (node (lf 909419) (lf 9076897045045469675542) (lf 909419) (lf 909419))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363716799950966136868) (lf 7600770212876601507868) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 9002641686692668473352) (lf 120410953392339) (lf 120410953392339)) (node (lf 1085497268139327664) (lf 9076861023945032040484) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 100615985504407) (lf 878287698908119056) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 7896026205547059920926) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 82472767504396) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 1071984262045827122) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832607389) (lf 963882483530252364) (lf 14832607389) (lf 14832607389)) (node (lf 954875284611965122) (lf 7822320306140008218676) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353181) (lf 115458251046926) (lf 16980353181) (lf 16980353181)) (lf 3318163))) (node (node (node (lf 9740205152083657170948) (lf 3522871) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884133) (lf 9150341748868272947224) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 10335035418) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429734148749316948012) (lf 1044919782925025306) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 96217938911371) (lf 3228009) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405111) (lf 6862972507520915324956) (lf 16577405111) (lf 16577405111)) (node (lf 14564368595) (lf 9076473698983914684424) (lf 14564368595) (lf 14564368595)) (node (lf 1675407238955171892) (lf 115461874925636) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14563877015) (lf 927848735823216664) (lf 14563877015) (lf 14563877015)) (node (lf 4228341815) (lf 9150485867354883948574) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 107761535320076) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 9224317900536851087428) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122606218076311) (lf 8043465042451602014224) (lf 122606218076311) (lf 122606218076311)) (node (lf 57729259987013) (lf 9150566947541339553850) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826975) (lf 8781532962685419290638) (lf 1826975) (lf 1826975)) (lf 3195149))) (node (node (node (lf 122891) (lf 3293509) (lf 122891) (lf 122891)) (node (lf 11879702671) (lf 6715425574329711493144) (lf 11879702671) (lf 11879702671)) (node (lf 131405532684431) (lf 14094180434) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 8043681221830785957916) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 129751499767816) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440148023) (lf 130855977467986) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10404368998033204142090) (lf 900827138461597726) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516153) (lf 7379517376979811090472) (lf 516153) (lf 516153)) (node (lf 138003542139091) (lf 7748524300655548481548) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 9076870056433054236754) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319057) (lf 7895981161854204739600) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 738678858701897736) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 9076870019049658892302) (lf 1777873) (lf 1777873)) (lf 3326231))) (node (node (node (lf 86321394720907) (lf 3490125) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686313) (lf 9150485864056349065240) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 115459526115378) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 8707745998485074772004) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 3219847) (lf 14295670941) (lf 14295670941)) (node (lf 94905178124558541550665754) (lf 7895963155152276619294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631495) (lf 9224263824355973709832) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393785) (lf 135256305746036) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 918829986595848227) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 7896161319033439420456) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 7231799294908138962958) (lf 6241869853) (lf 6241869853)) (lf 137455464202462)) (node (node (lf 12215238824) (lf 7526974227183351070744) (lf 12215238824) (lf 12215238824)) (node (lf 5302231051) (lf 738678858970333196) (lf 5302231051) (lf 5302231051)) (node (lf 1621357445551554600) (lf 130851950936086) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359007)))) (node (node (node (node (lf 13745036271621) (lf 3162419) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168319113) (lf 6346436649659320827928) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 1071945231530573838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 9224110711864247484442) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 8855148809891132719132) (lf 12685058213) (lf 12685058213)) (node (lf 1089988771796639938) (lf 6051171642093026263048) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846348531) (lf 9224471005331995918372) (lf 16846348531) (lf 16846348531))) (node (node (lf 100066162573463) (lf 900827137522073616) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107381) (lf 7600896314765679738910) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 7231817308207136849932) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 1071986461069115442) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 1117005965339246627) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 7600959378354602573878) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 134149948997646) (lf 6376054863) (lf 6376054863)) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025444) (lf 7895981166252251250712) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449731143) (lf 11006148641) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639757) (lf 7748515301152875118618) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206245908618) (lf 3244397) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287310998) (lf 6863008536317934354460) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470319301) (lf 738665109035188232) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 134153572876356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7969822190145161576584) (lf 878296495806578716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 8043735266125826129950) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 129751768203276) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732084797) (lf 8781713136357328388164) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191075032088930599054) (lf 7600761199080276983824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 761937) (lf 8560181040999756775438) (lf 761937) (lf 761937)) (lf 3162383))) (node (node (node (lf 10403045515) (lf 3227975) (lf 10403045515) (lf 10403045515)) (node (lf 16040452239) (lf 7379517368183718068248) (lf 16040452239) (lf 16040452239)) (node (lf 1071971074416623758) (lf 15838576673) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1648379043718709294) (lf 135250937036836) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 8043735265026314502172) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 137448081276936) (lf 65426781003847) (lf 65426781003847)) (node (lf 205616661053494) (lf 129757942218856) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 102815008792731) (lf 1135014319085289502) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 9150404808059149271080) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 8707809035685718540300) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703836) (lf 9076897092324469669996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29140078370853) (lf 8043618164838932889616) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502109321) (lf 88519813251080) (lf 119310502109321) (lf 119310502109321)) (node (lf 876579) (lf 90170020102166) (lf 876579) (lf 876579)) (lf 3490073))) (node (node (node (lf 112710479093899) (lf 3227987) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686377) (lf 8043708241229526974488) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 945863684692525124) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991730552880) (lf 9224254832549881741348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14228553880) (lf 3342715) (lf 14228553880) (lf 14228553880)) (node (lf 104466222637210) (lf 6862963501421172195358) (lf 104466222637210) (lf 104466222637210)) (node (lf 118211661586583) (lf 9076861008551869251592) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 945863679390810162) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164982626875817996) (lf 1135014320695902262) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 84671925010446) (lf 8389369933) (lf 8389369933)) (lf 1056893)) (node (node (lf 1384489) (lf 9297861658262689251352) (lf 1384489) (lf 1384489)) (node (lf 7181393999) (lf 88520081686540) (lf 7181393999) (lf 7181393999)) (node (lf 132506789159081) (lf 1107967979624480790) (lf 132506789159081) (lf 132506789159081)) (lf 3227941))))) (node (node (node (node (node (lf 141839281766404) (lf 3457321) (lf 141839281766404) (lf 141839281766404)) (node (lf 11879653541) (lf 6715326495137909162008) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360290627594) (lf 1098966829160628236) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136355079848104) (lf 8781695096670051434518) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378133375302656034) (lf 6346391615862070296604) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948497) (lf 5239505895649074839560) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 8707809048879858073636) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447000599) (lf 3506557) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 7379481342685233922078) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 7748272099076415275020) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 1062958370958917682) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12684861595) (lf 927851479636181027) (lf 12684861595) (lf 12684861595)) (node (lf 42336097181701) (lf 7600959373956556062766) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980353243) (lf 7231862345302922264590) (lf 16980353243) (lf 16980353243)) (lf 3195139))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068316686594672459788) (lf 7379454317788934766616) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793800333) (lf 10805755926) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 127553684439066) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105864873598986) (lf 3195235) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 8781289765007005958152) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 15570108466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 1134986279256350736) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 9150422816960100646942) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 7305649320498383061004) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 1108019656671526962) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030431771) (lf 5756068777307456864272) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167328839) (lf 7896107285733515526202) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827035) (lf 1044913185855258638) (lf 1827035) (lf 1827035)) (lf 3178761))) (node (node (node (lf 109962438312073) (lf 3506497) (lf 109962438312073) (lf 109962438312073)) (node (lf 61027123585039) (lf 7527055291976643887128) (lf 61027123585039) (lf 61027123585039)) (node (lf 61029271330831) (lf 1318962) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057627309) (lf 9224263834251578359834) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 7600896313666168111132) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 9076536749378697986056) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 129755660517446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 32437539397643) (lf 963877533110681628) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292335) (lf 7379472340983537303592) (lf 12819292335) (lf 12819292335)) (node (lf 6376087579) (lf 882782497342373900) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 9076897070334237114436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270367) (lf 7379409277394614468624) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 88520216551438) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827037) (lf 9224317870850037137422) (lf 1827037) (lf 1827037)) (lf 3490065))) (node (node (node (lf 42333143965709) (lf 3162443) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 9150404799263056248856) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 16509747233) (lf 5436465225) (lf 5436465225)) (node (lf 16175194287) (lf 1044925280483164196) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 6346436652957855711262) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 1125974681821003784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 130857722298476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008776331) (lf 900814488306286627) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564861) (lf 7822320299542938452008) (lf 1564861) (lf 1564861)) (node (lf 1126021967399051418) (lf 9003074034455920082956) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 16846348511)) (node (node (lf 99517413531813) (lf 7896134284241535614992) (lf 99517413531813) (lf 99517413531813)) (node (lf 7969930299079227113608) (lf 1071945231127920648) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16242262210) (lf 9076536757075279380502) (lf 16242262210) (lf 16242262210)) (lf 3293467)))) (node (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 11879653513) (lf 7600770210677578252312) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 10805690382) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 9003074039953478221846) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828892453707914) (lf 3424599) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412517) (lf 6862900449926877265948) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 7231754255613330292744) (lf 185823237144659) (lf 185823237144659)) (node (lf 1085498367919587504) (lf 8781695104366632828964) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777044239291973655) (lf 109964249595939) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107771) (lf 8043591150937750011934) (lf 8389107771) (lf 8389107771)) (node (lf 9076770979996205891734) (lf 9076437672385918910476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933528) (lf 1126008766681628722) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121508719730843) (lf 1117002666804314147) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459212463588810756) (lf 9150485876150976970798) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832803997) (lf 9529868302) (lf 14832803997) (lf 14832803997)) (lf 3260675))) (node (node (node (lf 9740061028098951421956) (lf 3359031) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130304007577765) (lf 7895963151853741735960) (lf 130304007577765) (lf 130304007577765)) (node (lf 990906280989720716) (lf 1098966829831716886) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129722466349) (lf 135250265948186) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 3342691) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 8043555121041219354652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 82472499068936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1675407239156768852) (lf 16509747250) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10330573028833030774792) (lf 878297595049787416) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 7822320294045380313118) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 9076536751577721241612) (lf 14564384921) (lf 14564384921)) (node (lf 16846315739) (lf 8781596042767016542276) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614550765582) (lf 6715299469142098378768) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661167575234) (lf 8043735281518988918842) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038111) (lf 7748515294555805351950) (lf 14967038111) (lf 14967038111)) (lf 3293449))) (node (node (node (lf 1812045835) (lf 3195205) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567662002190) (lf 8043564126041450856472) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405666967695) (lf 13288128545) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218401956012) (lf 107763145932836) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 26939175837705) (lf 3506545) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639529) (lf 8855274910680699322396) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 108860778528776) (lf 16443416773) (lf 16443416773)) (node (lf 1135041812513849524) (lf 137452242026566) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50031738740763) (lf 1135014318951071772) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564847) (lf 7379508369780556333096) (lf 1564847) (lf 1564847)) (node (lf 67626072694811) (lf 8560172032700990390284) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 9224471024023693590598) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319071) (lf 7895963147455695224848) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 725156514947497992) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 9224416950041839468558) (lf 1810649) (lf 1810649)) (lf 3227927))) (node (node (node (lf 81000833945388945089052676) (lf 3293515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 7896044216647034552344) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 16778535034) (lf 5436448785) (lf 5436448785)) (node (lf 131407411798191) (lf 1125990074983792676) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12147990681) (lf 3506553) (lf 12147990681) (lf 12147990681)) (node (lf 67624193450011) (lf 7379454321087469649950) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748119) (lf 8707754990291166740488) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 134156391448686) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952629915) (lf 1135014320024813612) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 7822347321140702724136) (lf 1548473) (lf 1548473)) (node (lf 6241869909) (lf 9224479999337111142412) (lf 6241869909) (lf 6241869909)) (lf 16846151871)) (node (node (lf 12080971941) (lf 6715317487938654404632) (lf 12080971941) (lf 12080971941)) (node (lf 8560262142083443753096) (lf 725157614727577612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 115458787917846) (lf 66527500509225) (lf 66527500509225)) (lf 3440925)))) (node (node (node (node (lf 4630814725) (lf 3440943) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 8855148807692109463576) (lf 15637749897) (lf 15637749897)) (node (lf 6241755149) (lf 891801246435426318) (lf 6241755149) (lf 6241755149)) (node (lf 1007723) (lf 90170288537626) (lf 1007723) (lf 1007723))) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 7822131141761518780444) (lf 12416622757) (lf 12416622757)) (node (lf 133605092925651) (lf 9076428662987640897544) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 9224434976534976888868) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 756683904920084496) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 8043600158137004769310) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 9224047653772882788364) (lf 5973401685) (lf 5973401685)) (node (lf 1121531562716496056) (lf 1099005860212703282) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 121508719730829) (lf 1080976068271767587) (lf 121508719730829) (lf 121508719730829)) (node (lf 112163609419970) (lf 7896107282434980642868) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087639) (lf 127552879132686) (lf 6376087639) (lf 6376087639)) (lf 3326211))) (node (node (node (lf 9740205152083657228297) (lf 3359035) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 130303739076749) (lf 9297915701458217795608) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 10805788698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845393964) (lf 1062934181702942746) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 113810124955787) (lf 3309929) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292311) (lf 8043564128240474112028) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785989) (lf 84671522357256) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 127556503011396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307280507017) (lf 963877532842246168) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341807) (lf 9298059819944828796958) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 108861046964236) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 8781695121958818873412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014032031887) (lf 5829873768000938803216) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 9298140900131284402234) (lf 40136939708425) (lf 40136939708425)) (node (lf 778333) (lf 9002893891570336563214) (lf 778333) (lf 778333)) (lf 3244301))) (node (node (node (lf 221195) (lf 3342661) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 7379508360984463310872) (lf 16040468655) (lf 16040468655)) (node (lf 131406606491791) (lf 14093918290) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856929839) (lf 129753378816036) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82209907429036952849055752) (lf 3309941) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 7600977378459460927516) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 130851011411976) (lf 48934106587159) (lf 48934106587159)) (node (lf 205616728432726) (lf 134154512400466) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 10404369013426366930954) (lf 963877533244899358) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516145) (lf 7600878305864728363048) (lf 516145) (lf 516145)) (node (lf 121510733439131) (lf 8560181039900245147660) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 9076897078030818508882) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 9127075848) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 9224443971639603740686) (lf 1777825) (lf 1777825)) (lf 3408153))) (node (node (node (lf 95117487743115) (lf 3359055) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 9298059816646293913624) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 127554154201138) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 8781532974780047196196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12080873624) (lf 3244411) (lf 12080873624) (lf 12080873624)) (node (lf 11585104751533025091610) (lf 8043537107742221467678) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068499) (lf 8560235080896750436360) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440295513) (lf 137455329034356) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537051025421) (lf 1080959575597105187) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 8043744278822639026216) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 8559964868217642598414) (lf 6241820749) (lf 6241820749)) (lf 137455464071358)) (node (node (lf 1425576) (lf 7895909108658213191704) (lf 1425576) (lf 1425576)) (node (lf 7181393997) (lf 9395511308) (lf 7181393997) (lf 7181393997)) (node (lf 1621361843598065704) (lf 134150485868566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490079)))) (node (node (node (node (lf 22541129293829) (lf 3195187) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104447385737) (lf 6420223625954293252120) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 1098966829294845966) (lf 130306155323589) (lf 130306155323589)) (node (lf 137454927315179) (lf 10335174682) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 9961448981879765196810) (lf 3490145) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702859460773) (lf 9150296715071022415900) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970819895490) (lf 78074452492296) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16577880275) (lf 9224480012531250675748) (lf 16577880275) (lf 16577880275))) (node (node (lf 117658348617879) (lf 927820693310300176) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107373) (lf 7822257243650597011486) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 9224065668171392303116) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122228314) (lf 1126029657402867762) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 34636696870935) (lf 1135020368882270286) (lf 34636696870935) (lf 34636696870935)) (node (lf 47834058006599) (lf 7822320307239519846454) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 135249460641806) (lf 6376054815) (lf 6376054815)) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 6641611576436974796824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302181903) (lf 11007172644) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 9002893898167406329882) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394321764490) (lf 3342701) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 7896026204447548293148) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 7231862342004387381256) (lf 14295916741) (lf 14295916741)) (node (lf 134706483601589) (lf 135253084520516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 878304192388087836) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 8043744273325080887326) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 130851279847436) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 9003074065242245660740) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843104918) (lf 7895909104260166680592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056861) (lf 8560235084195285319694) (lf 1056861) (lf 1056861)) (lf 3211535))) (node (node (node (lf 84671925944459) (lf 3260743) (lf 84671925944459) (lf 84671925944459)) (node (lf 1071961176731410574) (lf 7600878297068635340824) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1071978771065200782) (lf 15839010924) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 13503521126143666798638) (lf 137449960325156) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 97316511015049) (lf 3277175) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622837) (lf 8043744272225569259548) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 882780298319118344) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 130857453863016) (lf 16712130803) (lf 16712130803))) (node (node (lf 120407194837147) (lf 900812289282998307) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 7379535391378320605224) (lf 466993) (lf 466993)) (node (lf 138003676356763) (lf 8707908114877520871436) (lf 138003676356763) (lf 138003676356763)) (node (lf 1139548161054572732) (lf 9076897093423981297774) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10773132750418941878306) (lf 7527172381168909221904) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128106595131529) (lf 882794046778015752) (lf 128106595131529) (lf 128106595131529)) (node (lf 23757406242) (lf 7748371183765775745046) (lf 23757406242) (lf 23757406242)) (lf 3522841))) (node (node (node (lf 112711552835723) (lf 3277139) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 9150512885654113337368) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1044942876494856260) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279994892218925104) (lf 7748524313849688014884) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14228553884) (lf 3391869) (lf 14228553884) (lf 14228553884)) (node (lf 137451705696443) (lf 7379472335485979164702) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164759) (lf 9076870015751124008968) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950812216) (lf 1044942872669356082) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958042) (lf 963877535123947578) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630403) (lf 7600977387255553949740) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 7231817309306648477710) (lf 6241755165) (lf 6241755165)) (lf 1056889)) (node (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107553803) (lf 882794047046451212) (lf 6107553803) (lf 6107553803)) (node (lf 136904835670185) (lf 7305793441184017317910) (lf 136904835670185) (lf 136904835670185)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p38886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280449582a3041a1c6450c90191aa20fac1f78d4f0ba211dc37884d1076213ec6a95019862e132c1c98a0d0afe060c3f887a1101e08ac31086310ec6286a80bc01d0036040436a819d003e003c0068011039a033401086bf200227fc0ba901703ce349407c84cf200d405e00d801d02021b540ce800f001a00440e680cd003e008435f9001202b05d407b500182ea04047e985150a6a14e429d852f01fe25545778b31165e2cd42bd877f202a2bfc18b9000a02b079c1cc8d24a01f067480750138bfe1c62808ca1b0d522862807c1751fe627fc07b900d053a3482806cbf906f6081c690500b8c36193a804c275064a079c802cbf506f5400e13a832503ce08ea7f9c17502023f4c7f985150a6a14e429d852f15fe2cc45978b35062e15ec3bf900183061fb43f7879d0f3e226444384d7095516fe18985be9cfb074c1bd4b138bfe1b2253ec183052a1fbc475882c94871a742f346d5827e024c0e78a4303751afe0ce813f0202007400f80cb039a024c006800f0d7e0afc1b4836f1ffe0bf47fb830d1fce27fc16d82d5140a16fc50346bf962605d40ce813f0202008400e801f01960734063809300220034007801b0daa0d9c1b68e7d148627fc50580f901ee1afc2989007054a400c0484a43827e290c0a58a7c9cfb17940ba8fd30b92173c2ea85350a7206f407f8aef165e0e642bd8e7d01222bfc18b90009cfb079c80386991cf91b560ba813f02023ffc80289ff141603e407b86bf0a62401c048858b072611f426883ef0d3e1a8424b85ff057a3d245098a190daa281a803c1e7064a0a92802c5e502ea3f4c7f985cf0baa14d429c809115fe2cbc1cc83170af6400621681830c421fcc11587a310212c4e0ba819d027e040400e801f01960734049800d001e2c4c1b4836f1ffe0bf47fb8fe71ffb27fc7fdc2db01ed3f9e18682bf05ba0b8416b8ae915d616fe14083350b7e0a42589cfe702ea06740808021003a007c06380930022003c00d8ffd012202240048ffb06ce401c1b6836702ea04fc0808fd30b9214d40de80ff2002052c5894ffb82ea04fc7ff900501f2282c2c5839308fa3fec73e5005827e3ffc0ba8fd30a6a14e407f900102963fbc18e8b189ffb04fc0498ffd06ce0dac1b6823d200a401e07c80f7054a133c72750059fa6172429a85390a7606f407f8955054a1b2431f85e69ffb3ffc7f980f901ee24ac4ff832504ea0a9411e84cf0bce186c73e4ff383a63f4c29a853901fe2bbc7f5c32504ea0dea7f3c1750042007400f801100363fac7f98175018e0224004809102ea067409f810101263f5c7fe814b1fce29f480080f9141614c423e839307de08344ff500181e63f4c297849d0b92173c29c8565166529f61b68093037a0d342e485a90b663f4c527809914f93f9e09f8fff1fce3f5c80080f9141614c4801c47d072608341f75001853a074c7ea4fff839e06ea7fec1011fae0a740ce813f01263fbc5218fe702023f5c14e8fef041a2c4c07c8a0b1fd314c423e839307dd2c4e1b5810101e63f4c297849d0b92173c29c856507322cc458c8b2f16660c0c19f848b1fd22c4c77e82a91e653fee2168ff98c36179a521c36d012606f41a1834d0b9216cc7e98a6d0132290a7f7c2fd1fde06ec504813d16313fde57682e114113fd63f983650f46211a7f7c1cf03a628227f5c22d046605d40ce8021003a007c00d8ff3020205d47eb81e71fde3fac0fc4ff3852e03dc7f8c2e103dd3fbe1bd81cf03a627fa7f6cc4706f53fae1a48fe69fd307ec1a7876504bd3f9e577813d13fd3f9616b80f69fc70cfc17e4fe186fe002a7efc2971fbb08240f74fd781ee3f5c07f4fdb960e04f45014fbd86fa3ef27ecc2e11faf14d47e94fd5840e0dea09ec1d30a7204f27e9c1d302793f461be800a9f9f0df42f34fcd90d621f27e5c89511f53f2626d885c9f8b0c6c7e244db91ba1f0226bc4db09ae171241bc90b106d3f1e30e85e687570dfc1d54fc58efa16041b2818310823f0e48087ec9f831e0433e8fbf86ca232c46688449f7b12fc24f4791800205643f2879110da1032464c9011191224e2e288931216225a446c90b111921de4858876917723cc45d4fbb854607c2453c8a70bbd16fe415882d0f3a1e7c42087ef06ca16fc0c147d1918a1f427dcc3810015218644a88609f0b3e14206478b8f16001a3cac0070f271e543c94fb79ee60e8a3dfc8f50f7d3ed627e81249f5710fc7d54fb389ba3ec61d38faf89263eb642d88f510f53eae3088f7c90d723744354fa987221e1642687850f071e0c0034803802e07923ccc79910053e9e7b788789ed7001c7b581e49f4b3e6c2484881912a2202455c8ab0bbd3e8e2ef8491115722ac7d0c8c510fd3e7e1e486009f3b124c1448f9b910222544124f9991ea207a7c4c5df1f120a227cbc8ab0bbd3e5640e87f991e61fe27c9cf911f12177a7c8c28f050d1ece47987b29f1f12fc07f4f8d8c223dda7c5cf6110d53e264558823918a208a7c3c40b1f0b001c4358f8391ba1e2a7bfc3811efd3e0602c80c09eff12fc1cd4f7d9eea10327bdc89510dd3de6209840a9eef102c7bac78d10d53dce7b288689ee3219c7b7c8f310993db61c9842c9ed71fe447987829ed301640054f67914e3d9647a885a8f1b1e34454c8a90bbd3d8e27e84a09ec32374454428383b20a0a142c1d90509) (ReplayFast.packedGroup 6 0x88469283c9097e349c69484df087e29ea696c05b011129ae3d288a294bb297452b878914d52f061708b9f85ae07e23e6cf990f9923a63cf88e8972b05f457fc5c50fda240444c4af18692285e1a681fa90eb2f045ca8b9f0efe0a420f4c56f03d112be7fa817a8957240440541e98b2e12aa0ddc1cd019a032c00f801d033a07a40dd8093020204fc1b48fff095e27fc1718a19001e0b6c50282d5140e1dfc3c48ff706de0bf23c4c335052112be1b782bf027e0044007800105ba0b8416b82e5150a2bac5748af901e22bcc355852105560c441848ae702a62bec3f08af10f1215dc3e684e302190aae3bf829510561e7442088e706ca0aac37f41bb895e2bfc1b58367033a007400d800f001a00440e680cd0196007c010813f03d21b540dd89e9141627fc07a8a111a5a28047f38a0d1ffa15dc7f78a17090617f434a862110e93ff600d800f001a004400e8021039a0334065801f027e06740f486d5037627a44ff8aff06ce12bc6968a0106163ff27f3c19d003a006c007800d0022073406680cb003e008409f81e90daa06ec4f48aff06ce07444958fe69a5b03d40ce892b027e079c57d839b1a46349257dc1d10b26021c0cc44af8036003c0068011039a0334065801f003a008409f819d03d21b540dd8a0b02022bfc502834f1fb60264507836b06ce27a40e889ff095e28041888d2d142e16c457d81990b1e164c5088fef141934b62fe81f1044112be57f8367033a007400d800f001a00440e680cd0196007c010813f03d21b540dd89e903a234b4508900d033215b42c48595142a286c804877d0d5a3ff438e874912061e7c443854d095d40360ce801d0376006c007800d0022073406680cb003e008409f81e90daa282c0808aff069e3f6c04c8a0f13d207440c9900d1ff912ae28b848b0b8a12ac80ac899110b2404442500d88ee0ccc1a585b1140e176c14885370efe286244fc7a3113e1712804caff0376006c007800d0022073406680cb003e0074010813f033a07a436a83091ff934b657f8367033a007400d800f001a00440e680cd0196007c010813f03d21b540dd89e903a224ac2c781991a4701ec0054aff833a007400d800f001a00440e680cd0196007c010813f03d21b540dd89e915fe0c9c0e889ff1256024c07a8a111a4628041bd827d142e34b47f78a0d1fcf164c7f381989fdf15dc31788749fcf01f40054d2d803600740108101003e27fc4f48327001e0034008892b01ea348c500813f06163fba691c32704ea40240f380870736310257fc19d003a006c007800d0022073406680cb003e008409f81e90daa06ec5028a0b13fe27a457f830706e20cac19781911402286c59b8a0d1a460e4c50881f10d5a088469685ff0da1348e0f88d24966f15f431888758456107440888a110e92bfe0e680cb003a06740f4801b001e003400880cd003e008409f86d5037628144f481d1141627fc080837b04ea09f41378a01142e3f6c18887810132283c2d88afb033215b42c785930b2a28445068a1b0d5a18c4115874d101e23344824afb83a2064c23b85db105b14c407e480d91ea1f320ddc13f0202024c0e78351037516fe2a68e8c85230c24160828106ca16fc14846d58202024c0e98fd30a2a17242e785350a7214ec29781bd15de2cc45978b3515221dfc0778b0d0d560b2c11384e30aee15e45958b37065e0dec0cc8333010e2bfc18886bf852a0d942dfc82b12022102271c77f096222143ce889911ce171427186fe844f09d457f8311052a20b43cf880d044d07a60ce813f0202007400f80cb039a024c006800f03d21c6c35f82bf06d20dbc7ff86d513fe0b6c16a8a05140e16fc1808ff68dab0dbc1b482e11fce0c0457646bf83d206740808021003a007c06681cd00220034007801b0daa1afc4ff8afb1a45400629b87169fe70bc45044d23941600440068d230e3605d407c8ff31a8e0bc47feca091cf30cfc1a081fa9a4700340079015201a0c7414e8a0905e2348a3f1c8dd0fc52bee00d801d02021b540ce8021001e003400881cd019a007c0f486bf141627fc57d901506ce0dac73c871b02ea03e47278ff386d60d9c26584cf202e1d7c18d8a1a9cf31c6c0ba813f03ce28041818317141203e480b86fc95f7006c00e86d50042007c0ba80c70126004400780f715f639e418e8a0905e2393273cc71b02ea03e473c8e4e988331041bd4e79827e12fc26583010ad228240a58a1495f7282c4ff817503ce024409f829d01f23fbc1c986fd85e23a8235fc71b02ea04047e985150b9e14d429c853b0a5e3fcc07f895515de2cc45978b3506ce0dac2bd877f0d7e08842f4839915f61a9425888850f3a226447385c509c61bf257dc75f1cf21a9c59b46bf965e255438d82a307321d7c59b86a71d7907a60ce813f0202008400e801f019607340498011001a003c35f900106d23ffc0ba8ffd06ea0dbc0ba82dd05c20b945778af915d20c4c07f901f03d22b9c69284cb0726133c5788d2d0afe1aa40c18afb0fe21d8c3d08621101e08aa80fc1ef0475405e2658393099e28342bf81830fe21e84439841d0c421d8c50d862b142e120c807c5fd0d29400600d800f001a00440e680cd0196007c00e80210d7e040436a900f06ce067480089ff1416405c80f50218c36194280fc17501ee03e480d901d9a4a133c152501b8a62)) (q (ReplayFast.packedGroup 6 0x284435584e303d215b46048a148d7f11dc0e8858f095f16c42ed429188ee14dc2ff901307de089e26780fc837704040e68fd3027a03bc07885150b92173c2ea853b0a5e06ec04a81a9044e09bc35f81f3095e0a4416082cb17450a4625786d505221dfc5e1810917451afe19083411cf90a46148887506122e8c35586be8dab2e640848ba6895f2e440848b96844f07345c48b8b12e62e045c786ab05961dfc27181e90aee2e345c2821b030a0e64217421ba04a15920ddc1011fa614bc29d80f101de04f40ba8b31165e1b545868b350d56061c165877f044e07a473e8b330666059458c83090d7d05ee7f781bb0042007400f80cb039a00340bd82bf043612bc5138aef154a0b7417281a9169e28745b544af857e0b6c17082e314ae282c4f98a2514e9086e0bd82bf1fde06ec00e801f01960734006821b173e27fc4f580950352025c50f8a2b179212bc1898a2117e70b4c0fc4bc988ee0dd43bf8781146a28cc3388b958bf21a4a59bc36f06d20bf2512c1a9143b0c4c3bf84ae9407026404b8a02843705ec1708ffa82f73fbc0dd81010042007400f80cd039a003400d821b02f6289c5778aa51fa606ac28a85350a762d9c5b5857b0efe2e520bdc21b1fde06ec080801d003e032c06681cd018e024c008800d001e006c09e89ff012a025c50f817b14551cbe1a0837a82fb1a642f3417b88ee040409e89eb13fe05ec51280f701f240dc514857f02fa1fc43d08873083a18843978d25053a2f240f6472f81f203dc4f584cb099e28741b9872e943b2f2450e8317166e1d8c51b4bc984da08fa512cbf31a3207bc0f6829d04da135e1a7837a82f7040409e84d702f6016c5ff80f889af11dc1a38a23021228bc115c5ab0752116a0bdc101027a27ac07b8c05144a0c340bd87ed0fe21e743d08899101e040409e89eb01ee3014512830d08ee03e45ff84d7143a024411583930b16188421644d788ee09b461c832500fe40ec1bd84bf1452116c61d8bc90afe0ea426b8a2e980b0c7417e4bff8a6211dc7f0808b170f0e4c1f3421b9fde008400e8093170e086c5058095012e2914539834f1fe91c5602d800a84371c541b6821b170e3fbc010801d003603e42988c05068205bc2c18bff08ee30262d285da97ff2e1c10d80f91fde1c5400d800d00220074010810120622ffc02d8c05068205bc2c190030a620db41b58367019607340078c09044234941eb83c9097e133c7cc85db1a4e34a404b85a3205530265c3821b01f23fbc38a801b001a004400e8021020240c45ff805b180a0d040b78583068e400c004853106da0d9c065800f054630242688495041a0ec41f54c098546073460485a318823e664f490191401302625f85830a6204040e685db078a142c6048c41812e297c0848a7a9813406c4f44c058a620db40808bfd08ee30140b785a50b06176a602c33f03f52ffe049816b02da0d048068bfd9fb6283a397c31d02de0df42d28e1918651c56818821b170e3fbc010801d018e024c008800d001e006c07c853118824074137903d02de05ac2c1800904be07cc397866f0b4a40e414e82a3041a2ffc2f384bf0ac61a7438a837b17fa301c6048c0505521bc4533472f81f2160c137853101261cbc5fa82211a4a40141eb8f99207f168c2ed472f84de097c2c1829d17fe40ec25f85630c3a1cbc2f3503d84de003418e8bf906f540d62418694a03b031c07c8c410202024c7ed8a0f203a05bc0b585830b4a002481c8207206940e65fa8c331a4940d62d28583053a2ffc25f90390ac5407606380f918820404049831d206a002481e8207203940f618e903b20720bfa5ffcbff06f540ee2e6837aa07311dc22f861d0bce07ec34e82bca06f0e4c2c5842ea06b05b4806c5a52019310602d8d2d011609d40f3832507263102819c5a508ee096c22f4fdb8132025c7ed4e198b0616141cd4a4988fa3f842d2845a941f283c04a8a489a3b21041b24c399c32347461c902884372e1c7f78021003a086c8198a0b012a0d3c5225033970e40c40dd8011001a346c07c80c71c42133c1c99007012140c65c380f6a05f19dc32f502d8212297a10dcb871fde008400e80930436282c04a8097148a29cc7fac26f1fab19c412f421b970e06ec008800d001e006c10d80f6986711dc7fa85da8437031c07c821b17e6346414e8fd49483281c04a8a40843730cc10d8090a057137c53d421b8a6211f41c98e1907de30e414e821b06f530ce0f38c331fd540a6119837a970f3fbc0dd802100220034007801b170d409624d849d0d42159a5c3c1011fa614bc29c85d50b92031c0498b8720560d14812902702d540967e9852f0a7214d42ea85c92052409c7e985390a6a3f5c81281e7011140ae7e9852f0a7217542e4902b204e3f4c29a80ff02da05ac399831d05fd40ae7e9852f0a7214d42ea85c903a603fc7f590250112409e00483af08b52e1e0808fd30a7214d40e980c7160e09bc1a78e7d204e03fc7f5831d053a34b40b58d2500120e62583cb870132025c5834b87965a02545c350299c320df4814502782023f4c29c853503a603fc7f5902501120024813502987323862813c3991c41409668e902386fa0e6280bc1e70441403623b8fe108b540261be839a9fdf2bc47f74ffd869207ea7fac3c708b53fbe0e78101012616d40e14fe783e629727ccc0f9053a) (q (ReplayFast.packedGroup 6 0x1f263d287c891933d9c2ef480b9192202a4f9c1c914f924d61068602914b22942ef49338bbe3e2c20447ed8fda24043eb48cb8f42232a498c077001524be008838c925b035c47fc7c30f3e1f6409748e780fe002a43fc38f10ab3dbc42c484d84d611cc33f482b862a1d323efc31b0b021c0c3a687a791ce1e2648088fe8e5f200436ac89510a91afe34d85e68cdf1e943ef45218bbe213447988a48a371a8417f44e380aa10221d8c05d02e50afe24982ab800e21fc462878e852b23cc3d3422b89fa05ea0f4c05d001506ee2c48163033106ae2fd8718835306a4187830b156106a6554831915a505ee1bf83b082cb11f45c340cd95fe060a00fc021003a007c06580cd039a024c008800f00363fbc0bd81d103520afc0d5816513fe289c04a8097143e28ac5e48477037628b449785150b92173c2958537145e28d408481e9144628c41698a210d56138c2bb8a49145105960d581cd01260b6c16a82e302ca0a5404b82ab126629d43bf822b14b90aae33782ab06ea0da47ea42ab85c60b5416d837506de0afc49a8a5914be29fc53c85210d560aac188851b147519be17182d505b6040429886bf0daa19bc49b8a6314b62a0c3bf8789045629ba36ac2e305aa0b6c49a8a5914be29fc3bf8789045629b235fc5310b1e0b540e8810914be11dc257429585c60b5416d81cd140a281c50c877f0f120a547fb451b8412348c11d4295925608ae59b816182c2002a0b2c2d50356024c5018a41141e059404a8109148a08ac52641658356280c50782d514820b8c16d836f057e07345058a0514321dfc3c48ff7052a284429086ab05560c44500851b0a56284c0f484e3142a15dc0b289f28a3711dc49586d50522284c0f48a14852b280c50781bb88ee07442c78531095d06ae1ba836f057e073416e82e105ae0b9414a81ab012e146c5a78b5516d61dfc3c48b5f01e22d9c29086ab05560c440dd8b468a370b9416b82e105ba0afc080853901e21afc23b82910e5e20ac2d583a9143a146a415cb5316f22dd45bb877f0a421aac2b788408e5f04245ad8b4d16b22d742b785210d56138a35fc37506de0afc5b98b5116ae2dbc3bf85210d561e241558b61062206ec5a4429585ca0b5c17082dd06ea0dbc15f8ae915d62be43bf878901e23fdc57985210d560aac1888ae703772cdc0c2901e835305ec7f78021003a007c06681cd0126004400d81a9052a27fc5138095012e287c51581bb125a20ac07a8a2d125e17242e7852b145e07a43978a3083772884513847703a220ac35f8a2d125e14542e4852b0a6e28bc51a810905961aac51184e3068e15e40dd8a36925f28b423b892d0522146c51881e9145d1afe51385310d7d20ae3bf882b1469146e23b81d10b560ea42ed851b07cd20ae23b8781146619c41398b948d7f1afc513479d80b6023214ac1d1020207340498fd3027a03bc07885150b92175429d852f15de2d3c5b38b6b16d2025404b86ab059604245a58b6509c62d542bc834716da06ee197837b04ae117a0d4c17b1fde008400e801f019603340e68011001a003c00d81bb0352282c04a8a450f3a0a5226bc16300150a5613781d1069e0dec190832f14ee1df47f341a98036003c0068011019a032c00f801d00423fbc0bd81bb03a204040d48327052a20ac2e485cf0a5614dc298892f04de135a497c095039a24bc5268a5114961dfc0f4872f149d20ae3ce8095020207340498bfd0456293407a882b149521062e29015096120ae23b8291149e07a43be877f14a629443619012852b0a543cec26f064e20aa14ac92b039a024c5fe82950b92173c29585370a62284c50c8a110efe07a450a872f8016058c10d429588ee08ac509872f14321dfc14a472f88ee404c36282910d86284450a8a1b0efa07a214ac291142a07a407a8a10852307443ce41a98036003c0068011019a032c00f801d00423fbc0bd81bb039a024c14881a9012e289442085150a5614dc2988a47126207cc13781d1052a298c5418a8105821dfc3558789055629bc183872e852b09bc0e8810914ce29843bf829503d20dec8198a64926329ec0f9902c908309bc0808931141a28fc33781f3108119be2d583a90cde28761c0850a908307444208a6315061dfc3c48a6f06421cba420c10914ce0a54415c1d109ad1e762c48c08852b0b2c3bf8307065e0d9453488410d521e744158294941b09bc0e881f314be0d3c5068a7f0efe1e2450e8a6c926304044988a590cde291e52d810903e62952337c4770b560ea4285851108c21a7c33785e6947f09bc1a78a0c944b02540e88101039a024c5fe8a3f08ee289428a85c90b9e14ac29b8531149a2944525877f05961aac0f484e3149e15dc5238a49986610bc03e8a48944b11dc04a81cd01262894528877f0456293452b81d1095d295e2c4858f149e07a4525422b88ee08aa512c095125e17fc36a8717149a04243728a408523006c007800d00220334065801f003a00847f7817b03762814148826f069e07cc5038a25141a2862512c17b03a23fbc00e80cb039a003c3bf878914122876190837a941b07442ff837b044220b619581f0852304040e68bfd105a0a424f9cafb14190a4649586d5052127ae0e8832110eb0cfc1bd46d588ee07442d583a90bb60f9c2c7851b8b260e6a148ca0503a20a4450c877f059611dc509851b0d7e) (ReplayFast.packedGroup 6 0x3e2617c8f889f231a6430e87370eda1d4c1bd4f8d85323f727c5c48101d53e2617d837a9f0714ec07e4f67853a07c27b1c7250bcd3d8612b8e7d840e07da70cc427201124be209892e9a4703240384d1987660e92620c3b707492d965b283ac987707fc00781e098730a9c0fd4c09881a30162698bff887205ea5fec54d075a0ebc21c84d3081a3f344f94a7f80ba06c453f8bc9817e09540764bc387960e525dec1fd03ed2eee29f8736974f09740fb4ba5891e2e8e7cd828497330ecc5cbc43907592e5634c87510e6d2e4612e8a7e971f103c2518394971b0324006878b0f6e01c25c5c28f17130a145c3cf9503c92e160fe8b81848607da5bec01303c12de602d8fd096ef0df40be4b75914e236c36d4b738c3a2dbe1bf817c96db12a42474b6b826203e25b4c2a915e52d9e0c2808e96cb10e42044b619102123a5afcf7308112d762048b5b8766103c1cb4b519f9a102a53ac48f1f4e0e42537c05b16a1296e14287cd0221292e1bf8714948b10642044a3f88123dc41c54a2d8512288e413887093e715342494901887e0e9a47ac67b11e7232c44b40cd83920332475c47114dd23760e58a2291ab072452248d3862627ca3efc77d0fbd23361c09024918b148c52548bd839228fa459c05d204d22c60e48fc49143148c53a439b86fa0e6a44ac77d14b520ae3bf882a90cb0724516484b85b63faa381c77f0e051c063bf8700830307240c0417f839205fa37fc77f0dfd1d1e3be874683c3075c0f041e583ae07920f1c1d703c5077e0eb81de81af073406b40d3839a034a33fc7810cfd04be0e5812e8257072c0954129839604a2096c1cb02591d263be87488e9b1df43a647458efa1d123a5c77d0e9519ee3c0867a9027212c409483d914221923fbc8a10fed001e41e8006904f20f441347e9907a1fa23eac83d0fa91eee41e87ba8f6320f43d847e7912a1f9a3e9c8950fa51ee644a87b88f5f22543d74873919a21ca40cc8cd1031203e466880e911f23ac447483391d620ca00cc901003120e64808838915b231446a47e5918a1f92451c8dd11791ede46e87b6913b23d445947a991ea1ea244dc8f311a5226647988b08bbf22b42ef45c59146171244bc89d0b89211e44d85c4908b22642e2479b912e17121b2c84706c91e5e422836480331e6c00c40078f2e001a3c3c787000d2d661be8f68835b071c0d640d5839a03525abc1d91f210a1e0ec8286835f071c0d74b2f8c262cba536c1d514d9297e0ea8a5e948f0734523484d8f0221325aac37d1c3105962988164837707440dd4b5388fa40da57dc2db200d03b60ea80ec81cf075407340e583aa0392075c1d501d50e5e1be839681d30754074419983a206620e1c1cf038506fe0e781be893b0e0424e449b8702126a1cac37d07290ebe1bf83ae875b0dfc1d6449f8702127a250c381094106f60e781bc8383073c0e043eb83aa0faa4ffc37d13fd29ae1958afa900b23ac402484986ca1714535884896a306140b8483f907e0d925a7c365109621225a6c1b1017d2d2e22a817a811b016406c808c876306c41d84b2f8c1a3bb253fc05d14fd230e26e8b2e88c7177c7b088c288bb118c2e5845c8f83014c3e04b4980ae2d1e2098f8c966f01547d5490b8c261982463c8c7102b242c40a4b3585e21c8a598c1d91f392cbe2a58fb090df1c8c7e5886e8f1b184c3c64b0d83b22c3258acf65103d2c3614781de95ff13941d34af9962a025c4ed4af38de21b6a577c3a715d71b6c42f88df918a237a401c1d7100523e646288f8851307641444ae98cbe2174573c8dd118523de2a68fb28f1b1c8c3c688f6956307647c447938bbe001c3c988ac954b06c40924a83874e216e003885b11ea1e1a455c8ab09252a0627282a9174929fe0d880c494fb088c32648c191ea2302457c8af0bbd29e604b8099161129de5de8b7d0c5a2eea4f0cb0713c11f060ce80a7000e3e0c3e04a7583920b340974a6f8052099c03288348d771aec2f34a6d84ee03a2534c5a70ef5299e2d6850894cb04e407e43eb890e09fc07543e987d217541f54a6188fa16142ed467d8f0219f252fc48501d12976363858d0ebd296e18d874a94b314ac2d584770bb5289e2e28a27035d0e6e324839a83070734033857f0305295e0e4831700ca060a52ac37306e2120404180ec94a71a6c1c084c1093d288e16885270b8a288c09548ff839a0b4429388ff01a9294612f81fa949f0b3c1024a4d84160112525c57b1111292646787c791421f1a523c26b08e6034a522c581145a28ec3a64a4189fa047a51fc58106361d340bf8a3b920e1fce45087f2946f1a5c2f34a35872610da519c37f0d363d8a443cfbf0cfd1e7e1e58042895b240c3cf8887095928c62c08a1d8392060a496c1cb0b0228b2403c8cd100d22260e58a1c8fb323ac3ec484390860d9241ac1cb12591e963ec88eb0f851e8e3d18888856323c415887a5106920be485882e8fbb22843ee4a2f82323f4a516c31b030520ae354882a94571e8c0e587dd025d28a62e280d30f422272513c7f5112d28962e28a238fb223ac44d47c5894603e23d0c7a10f891fd648587f4944305a40054117822e03e250fcfb70811287609787ed0305286636e8a11903e236e47a88da8f1f1e3c0034a0f82620482506c20b03dd280e1be8a02940f17843644a03899e0e6a4ffc3df072d)))) (q (q (ReplayFast.packedGroup 6 0x477e326864f065216443af51dd88f219a41398692a3b70e8c8ecc861116d475e328864d23ab11fc34951d38bba00343c3468d89061a328e8c5af03791ed608983a70faa218a038c07100661ea43da51cf8c2e15442065161802e45828e6d0910dc23fe2373c6e72121472e2968716a39318740be51c789fe1a7c24e501385c6404a255c4ab0451471616586a90dfd2aae2d68aaaa387030c06085af02360d2402e81be95570d2c375877693a30cb43248760937726ec033806d13a126ee55580691375470613f80eca37f14ac29c8120a37b1a448ddc7610c3a46e60be8762a36f064407b51b58a0e05ea3f6c7ed025546ce29d8718a36310a41cb51af869e46b63408672a35716142c5849ea353023c045827701d5469e2e78193234b12ec8d1c0ff01f20b747e951a18d02193a8cfc7bf101a029c6028112860b085415a81f886070c0c1b38304a33b13741d0519b90462d5a8ccd147041602140225197a2ee2d128cac14515a5464e36a88d6a323220446b518f904e0a1a397c017071e1cbc0f14ff58bea3fd431a518d841607e28c5cae7116929d62548a7496e32dc41c85189914e227482c49f79532040c4fb5187951a04144f7518595b22ce40a18baa960715840b64afd950e2c0c0a58afca30703640215181920e1fcc0bf517f8f421fc28a9c6a122a545f60fe85f6a2f7227446d85f71fde1b6a5b8c1d70a412bd64408490939f2bd45b88097139d45e634e9152969b01745a65177976e050c572517589fa12828b9c40d10d245c63df80a2a2df1534248516d80ae10327bacf75080945ae00b838ca2d323a4423446388c6242a8b3c4a9071d45967cb916390460a125b3c05b16cd45861c7872f2249457e0c280fe91571384455515d96422c440838a08a2b7130424e51598c2224ca3a1c74310913ede21f8fb709c52efe33b843d177d455e2679022a2ab1c5411f515386fe3f1a5bac2a916e94546025800aa29f082c023507ba0f618da8a6c1e70479452e0f981eca293005c1c85147841607b2844c017211145167d3848e9717004c5c551438c32179a8a0c1d9115144fe0eb8017226144f67d683a6a2771bc436b513990c20e8a89bc2bd03f144d647c8722a267014c3ca51318a420e3a897c37f0bcd44b63c48844a25742b42fb51298a96124a893cfd301f9348e0268d22a24b005c0f04b8d809a2e327d2cfa50509448e44e85f68f631ec44315121841607da88fc7d9025d28ae5158364a23b186c0be511b871a446642a83a2a22f19c43bd511585b21c5a889c199064e03f2888c5830acd443e195823ea21b08540fc510b84e61a42884c34d0381441e33b907b0c6944163508561093d440e42d83a28be71bc42f94bc99792031261cc2431871440621e8408a1ff13741d350fd962a0a1287dc347057943e62e483ec985330a41bd50f7836e096406250f580e61eee3dd8870a0d30a9c83450f38cee196a878c4130722102c877c4a30a7e127a876c2a703f143ae26990e989461272873c26d03d943962b090769feb088c7fa50e385520a22870c3810e29437e1c081e8a1bb0b8c80050db864a4366136837aa1af1bc42fb50d58d321b1c39b50d389521ad2868c6f10d6142e685c827d072e11fc34a50cf8832104c6a350cd84f21a42865c21f03dd432683481eea18f04742978508912704c407e45539126154a862c7430ae62122861c4dd0749430623c83aca17f08340fb50bd877e24ba85dcc0513e542e681a827d04f207b285bc27f01810a6614c81eea16b128c29f8490a167120453650b1843e0f5430250af891e42b61d990ab89a60eba854c3b32045429e29f907709a6411a851c4fd04560ebc23b90a2a14b104c1c850a3875e41dc1e8907ca1431e2c3c2886b16c9427e411878ea13b1a8424f849d09d641f284dc44b209542661a3825ea12f1cdc1a58a68a12b15bc1c8509386521d8a848c2d90e25423e22583cd07594236350849ca11707dc2fe8672a1130e3439781e096bb10fc5ae83a2a10f12f481150858d420f341e8907d20ee127c27a84b90bb5420e25d849e96cb0ecc5b250818a7e134c83b507f897e408a83ec5550ab6176a83dc8bb114941e625e849ca0ef1a84250507581b60222839cf6f07190e2e247887d10f221ac7b7840917320e2a838c3b307591e163c2838ca0df10fc836c861074d41ae10a82b303f1062e0c5816aa0d30a2c142506780221e2a832c4790d21418e20690619f9a124282fc36b06ea095c10882bd03e9417643083a4a0b718745bb50598cee17d282bc25720ab08440fb418d82da07440c685daa0a70aa480c505188123dc67b8838ca09f0f2c811504d85a22122825c3c5075941261e483ac91932324823c43d074d411621e83a0a087003c3ca50418fee0d9281ecf7308192d865b088e0a0730f241d7503791920e92819c40f09464022818c413126540b681183970a5240ae2c585daa04f181430082e3204b14b4389501f8a7e124a80ec2e702d5406e7b88408a0330a3c1425015876640362519022a00f0ed41d2500581b201127fdc3bd07493fde1518a0c9feb07f40f64fef854e07f40fc4feb841607aa7f3c6f10d653f767c48f909fb72d842ef4fcb872e40241d984a3074a3eb67d6848e9f8b04447dfc7d10f1d3eae00887949f3b20941424f9b836202f27ccc1fb03ee06dc7cac2d50579) (q (ReplayFast.packedGroup 6 0x7f4106803307d21eac14a886b10b22d72053cf6101c90206105914722423d840f7825b2482436a03bc1d91b1e3a8c9068eab088a029c03b8081040229b48a380e68403121423d8986810348344f381d907660204753820d248a0fac3024081876648340ec83bd076a332c750914721660e5a03bd20d13ce07640408ea700ee0ecc1de83b519963a848cc839680ef279c9068081018e07646c78eab088a001400183a310b2217414a88991176136c0518245048e01dc11b914703da332c0fe80328103083492281ed07d608b4302848501d501de0ec8ea9241a3aac6248c4503ae1774753867720b23fd42f881fd081e0b3c0f68223045a020403b86330d1e252c4c5831b090a210c8d4880500360802053c1d9241a029c665914703b2363c7518eab088a029c665920d2492082c02283b30746217457389e7248a3a9c2ee8237045a3aa4347868d0cee40bc492847704861184486c5b312b5029e92481d91d46492c48680a6a29706140b5490da41a07641d983bd076e3a9c750820d0c0a46c41cb847f2215029e12181d91b1e3aac222920d000a0e8c42c885d052a136c053890d046e08b4754825f2316491a486d20d229607e40cd81d9000607f401a8127023a37a40ce81031c3e243438a524ba49207646c78ea31d561114925924ca49f0adc0fd524d83b23a9c1de83a310b22264755924d1d522ef482c524d90b2226490681d9046e07dc90881fd040e17d42fb8675242a3fb47dd8ead0de23abc4bbc2b903f51a360ec8ea71d563aa43468976a49742fc906524983b2363c7518eab088a48340028d3312220ecc1d1885d09b6492466580c9123e028c23b84610486172485f83eca4934834105804103de451c16e81f713ce483410590db248f0d1c0fc5245841642fc0f79147248707e41a38a4d85a6436a488d20d03b224445268cca922348340ec80c912360ef41db8ea71d42083481181ef01e62442920cb9f14bf010452f914e9e130fbc1d74da59b4a110c21f8f08a47f128c07e49778cee266a48bcfeb05a64632488c0c91222246c016891692b725dc04a895a9b4b36ac21e8da4a47b083416c81f8a237000c88d523b84e202cc0745239876a0e3291bcfbb0ebd48d625489d8a46714dc2998398a46316c4917c34b0eed48b62d185db0a5614a41cc522994b216ac1cc85290bb5489e1d6817b14c3168c5305225882a0e3290fc5af2211418e2a59062a43b152c2485051800a000c2ee9050a42f1ea4427838ea42307c416d81eca35712444a6d1911fcd249e1df838c921f485c21c8371241a07649118ccb121e363c8d58ea9243a088c19682331a6603940648927129a07e448d8005000607f41068071206a18ac492494d83b248349118ccb07660eb475183bd1d4e083490c491983b23aa46c78ccb1a660394064894d1232246c3169035124946ae908921703b2243c6c791ab241a08d4907922308721934328867508fe487c21f8ea2a43f07647538ccb00060eb40bd81f9076614ac0fe85f507de22dc21487af1a6648160648032a357076430c84431d55243e0ec920d242e10e477f8eab243e3aa490781f903fa40ac912843d1d4605ec0ec8eab241a08d475391ab2446332c21c8371244e175429585290d26243c1d683990ca63a8c750840f2409489e26981d91d4e483411a8eab244610e41b89227116e21847bd83a51d460eb49158653245211f421283eea457120c349522993ce00140ec85dd0c9a194c30d840f08fa3ac42ed840b09ea152c7525227a41a08d48d589e703b2000c2fa86750ca6103c1c68ea1083e10942d685daa35710e44f3800503b217744278851113a21ac2fa86750c9a194c2f0861b081e3ac421e840b0a963a8c75283ad02f613d423e852b2356176a912c1d9243e484475452238416486290fc1d91dfe3aac90685dd243207f4106902b1d4e416433b88b515ce07ec121865c9dff09740fd496d9e0a0edc77f494d92da25340328926a42f07e40ec92171d52483481581fb243e34cc119921ca443216444c9058a43f0764906820b199607f4121918b1d5609746c780c9241148767b3920ca0570764906820d1d4e082c66589e707660ef41df8ea31d420dfc1d683af072e0e6423a85290b5640aa90dc29d236d48660f6832503dd485e90682351ecd48569068235000a177442e886b2422194c909c40f081148469068235065207c2907c20d03f110d623a845e886310d42e88430a41b075c0ec8e4ca41716c43bc5209800a000c0518033240f0a543de52058006480e1db838ca22f16c488b520185c204728ffc6f123b217da8fbc54b23ed47f61da838ea3f7061c0b551f9842e07da530c52b14c147de2068fcd9f9a124a8fad1150dc2179a8f9c5dd125e104c8f8c85110d6138a8f7c585085d47b61a4811b0b5e070a8f5c3490b66117422f81c308ee046c1d751e9800621843d783a3006610e406380c0a3cf09d418f837aa31707642ee81fd041a3a9c817918b20b14796106860692d7252c032896aa3c708340f64a1383aa074c105804093cf076462349d987223e9c24849cf89be3ec2490c37706e60de41b68fec81370bfc0b5402383aa279c0e789cb013a2764509810315f2026c49081d103a607cc4e780230f1e3e843e2848e94f707440e980f8942707540e781d314f626cc04b8a12a3c30ca43218a5d2011) (ReplayFast.packedGroup 6 0x80407544178122165491b426380ee105c0fd879d03b21bdc1318ea908aa363c2288439241a082c66589e720561be48f98ea1072e40242658c328df301dc3ce841703f61bdc22889e708aa076421c8d8f241a082c66582631d5240ac8f98ea108960e641d78c33041a081c0fe80050006103c21385930b2234cc48c80c9044601c21ccc37f075248a41cb858b07311bde0bd86730c3a2aaa20bc25b121d098e906807706fe18642f3902b03b2082c665820d1d4e081c0fe879d1892311400280030bba10e422a844b1b1e03ac40b8d330192249490480330486098c3d587af03f6136c43588b70dd20d2c05084e3081a17dc7578245067a166c23684170df21bdc1838848902f48343ce81d9046e193c207842920a23a823cec077241a205c103820d12221e7449ad22b21821a4a488d03521821a523cec1d9241a205c1058ccb00ee40ac33a81fd041a3a9c2fa88b70daa000c3d78033018e3dec341879d122205ec49a8d330192363c12e91c31dfd24d611b84290122256c0f84911818e01dc90689e703b210e422a845112ce363c1cb9009019230cc699858f046e02423cec619241a01dc1bf85e72056082c106800503b2000c2ee8ea1071a103c4198439082a10346998237012207c43ce8651064e387c35e85950a9a1d7c3508ea490670eb40bd852b07dd205e0fb8273049b07dc0fc8347241a076490c824d03dd029e13991dd24560eb203bd20d014e01dc40b82592241205e40b920d014e082c911891103f1205e90680a700ee20cc40b82552241205e90680a7041601dc40b825903ed20ce9069223014d205e90680a7041601dc0ec8fed122e08fc06c8431973e0102053c077241a279c218820d217e096412a80a70c0648f44af40a7a41a10c485f824303b2332c40b80a71d563a8c2ee8675087a2ba41d1443183b2332c40b8431014e3aac7518833129624d4053920d24560dac1b8820704e624440fa494b926a07647538ccb102e10c40538eab1d46254c21e8987074625841f4885f11be252c0fd4961a42a0e8a4a9c077241a279c12c8255121e254c4afd21906f5254e03b8259121e07647538ccb102e10c40538eab1d46483421e899b12c217b44ce82df03dd24d60ec8ccb102e10c40538eab1d4624d421e868c921f09140f9890e926b07640538eab1996205c2188ea3106710f44c3443183b210c47548439014e3aac03b8ea30746216442e889915ce48340ec88331d4e083485f81ed03de48640fc825904da0932419c5dd20b22e148174431887207640538eab19963a8c90685dd086219d423c881707462174573865f048642fc73e8692902f01dc0ec8ea3241a279c1d983bd20563a9c8f29219149910c60ec8ccb1d4610c41d983bd2056181475344318872076475183a310b2217490a829510d62614218920d126a07640538eab199601dc04980031d4e0fa44c5898f0cf217b44af8035048a0b44199825912e2092440b834b06a220cc4bd895302060ab2218c1d91d4610e4750911b0746216444c920d00ee279c3778a4d1d4e17dc0fe81ed046e10c2526c20d217e48f40f6825921b12616906843900ee279c4b38397201211dc29883ed041a42fc30181ef04b248f486d81ec92cf00142ee9212929748340ec82a712220ae415b8eaf1bd213945798aef1d5a1bbc1cdc4cf1f760a8c1cd86d0922348340ec824503da07bc117824d85a63fb2122d20d03b2081c1048fec814f076466580771d4648344f38eff04ba3d840fb90bf03fa082475383bd014e3a841be8245116e17d42fb8675049a3aa430c867308720d2c1d1921506f509360ec920d00ee097485f8ea71dfe09342f386730b620d2c3748eaf0eee1bc40be8eac849b0764751920d00ee097485f8ea7077a1874758824d08720e8c42e886b1296002a126c1d90c3a3ac4751920d00ee097485f8ea7077a07dc0fe8003049a031c01987ab10d6252c48880c4929700140ec85dd00ba016470f8d330aa21064205491180ee231e054800a849b3bfc1a5825d0182030c02e85b5037e0aec3bb4245a41a0df40ec8ea300ee097485f8ea7077a07dc0fe8eff000a000c2ee88610f5e3dec8f483a3074a00cc02e80590872031c70f8d330186091475490b9083219cc205861d0aa23ac2122c34903b218642f385b50dd21ddc75786a109ba3a92053c1d919963a8c906807704ba42fc75383bd03ee07f432a809300060e0c1f48971014e213c1c68245049a17d445b91e900b210c620a8d32849b11b4131867b118e0932122c1d9241a097485f90bd1d4d029e1c181d91d46483403b825d217e3a9c1de81f703fa000c7b287a9113a0e8c01985f50872031c33a8f810ce618642188ea90826261203bc077241a279c053820b228e44840fc81ef04b62932053d20d014e01dc0ec8d8f1d46332c12281ed03e2081c1068ea7077a24444a583e90bba3edc207809112b703d4804494b848a48340f681d91996083475383bd03fa363c2ee896712960e8c42c88990bea19d47db840f0c5e3aa430c864e9297076421f8d8e922307646c780eb087e0802122c1d9241a08cc11682450c663fb2347c295006518ce12d82cf869607ea123c4df091d029e03b920d014e48641228f6103b201dc7f6825b03ed09167ef920c814f07647518d8f1a66483403b89e70102029c48883b31996032400280030bba))) (q (ReplayFast.packedGroup 6 0x1d84559877d0a9215140ea81c503a217641bc9169113e17a447786950dfe1cf442488e5028a26e41358ace91cb07540e789c504d62c92175c5d306e61c6c3b08ab306b217341b687790caa1ddc36988e505d5446e0e781d1164e05145684ab3839e074488d48e583aa074439f8145067a26e455a84730cce2b3a39fc1d5039e27142398469164a199458e4359839e07440e989f1028a2822175c35706aa0d642a48545039e07140e885d906f2149c8b4889f0bd223bc46786950dfe1cec33d8b25028a2b3a157c71b0b9a0db43bc86550eee1b4c2e983730ec207540e781c50bb20de40e982af0d2a23b41758b2313ba2edc5388bb517661df418d82d10a4e09ac239873f0cde2d3c0cf812a85d707540e781c505d60bbc8ee814316862d144e688e5168123b60ea81c503a2074c5668ae515c627044fc8ae105d60bbc472c77d05a2149c1358473169e1cfe47888d10dfe1cec33d42af8e3617341b687770da61de42e983730ec2073c0e885e923320bc417582ef0e7e0abc375cae302862d0a157d1dd0da607540e281d10efe0b44293870111ca23b4478882f11962d3c8f991692406050c2d0859f0342270456d8adf055e098433886eb1565480e32a81d5039e27343d282611682199c58451f38caa07540e791e9028627343d284691682199459d51e98caa07540e889c10f4a11a4570866515b51cfe2e983730e361d840e781d123c22b9439f8c5ea3c3050c2c08b44a3bb073c0e881d3142a050c4fc51698efe0b4429391690e01466632a81d5039e07140e881d3164627745db8acd14e22ed43be858105a2149c38088ed11de232c3d28bb30cca2eb42d08469113d46562ec83790bf61a528c5c0d50f421e5a820c103058a41040d7511ba32a2ca2883c61510df015c178855110de473a5afc43d204640241d9840f16be41125cac58517293c268288f08a203072c0e384df0219439e3f18154a06f0ed481b50d98b12066285cc77723921dea2d7c11b0b5e06fa362c2df0d8a1c62859c27701d9427e29a84d0a0f7014c00344c3898613242ed505985763bfa828c3af08ee05ea313c6270d6940d6196826d047540be3f18158a057186c34c874f0e6d1fee44e87faa05308dc4a584290c9e47843284ff587960eba7f6c01124053e162218f849f4f21c42064f8185163dd625180fe9ee716d43bb4c498b0a408c23e922c9867178436482df0d9d2fce02b843d208e3dcc8e74b9f878e408a5c3c38d07e60e8a5c2c4b320452df630688a495d312d4277849a931f22a4573902e9243174c2e6898f091215944ce89871336248252ec3c90c09266e1be81e8924307540e8804b0112012c0e881cf02d6012c52e823704460b9c49081d103a6266c61f4a5d8bb2174c2168a5c94db08945be4a5d83aa07440454a4d8c1a441a520c1cf03a60aec08e49b383aa073c05f499d80aa303a4cdc99b051603da4cdc001170e0a1a4c7c1cf03a20dcc1b6804b131e315404dcb030135265e0e781d31481263e02b8c3693171c14365498780a22fe24c2c4291899001600287f58c2e3dd23f5c73b20f506b662883b717b105fe0bf81ad0fea1faa4bdc12b0fb2210a3f6c35306aa1fb450e497586361d224b8d09f051125ae25180fa92cf0efc1da8be092c3084c5cf804892bf11ec91d495b85b62fca4a9c5e1064a0ca43284201877e1bc41c782010bed252e11b81f0924b0f541d6491f9396040c4d9491b887e2a0a48cc2d303dd243e02380410a5612142ed490d888a22d61da83a2902f185488047a584d611cc33e479d86fe199423c84588a270b44293812d0f4a0352287c5130b92143a37cc2d10dfd1a362da81c28bbb153c24844178a6214a41d742638ad2159c2d284f502f509362e385d108bd091611a822f06f50396116902880e301c40fb920d21ce0932063c48f00ef3e9c1c7407180ee279c131807101ca09140fd80c7059e05ec1a585ad0dd61dea167c44d08a60e642ed83c7075d031e0638071084a40242c682ce848b091407242cfa41a039406381d90412081c3ce8653046a3fb412c82ce81cb076490682631d56082c66582071b1e110c2ee8d3301ca032420b45dda41a1e7403880c7205608dc214881703e2194c804861b0b2b0ca452e441783b2363c1318eab00ee01c4221902b1236247c1e285b108bd091612c890e818f000c0fe807720560764906820b1996098c755820d1d4e3aa482c88b70f5e00cc06388b5114601c43ce867713160f142ee8595048a34cc20c89970c6a10cc111859312d509169068059082e091411981f1064e02222cac00303fa01dc81581d9241a082c66582631d5608347538ea920b222dc3d78033116a2b9c038879d0cee262c1e285dd1b1e110c346902f08be090c486441780b209647fe80bc80e340ac0ec82631d5648341058ccb041a3a9c0fe8ea100e23aa482c90bd04031b5445b407183b23a84815920d0416332c104820703fa00140018201082e088c11b82351a663fb420a807104b2414406381fb08720d2406144178402076475080772056098c755920d041a3a9c10581fd0f3a000c20b8d33082a41441c68439109e0eb4419889d0b9611f42fa864f0cb2186c4ba82590ef1105e10080591fc201da100c1d91d4240ac1318eab241a082c103879d1b1e110c828840f082a34cc11b881703e2194c30d8329082e) (q (ReplayFast.packedGroup 6 0x11cc289802703e62a8a083c1cf020e2c8c1578bb3028e0cf437c8b82828f07440838acd039e2c8c4c085d906f20abc5d98691100a45dc18d858103a629c40a38bb50a4e0b442a285d906f21a440ea89dd039e2c8c0e286f90cca2e0c5d682610b4211a4424480586e6174c8dd42af83a6041c5388147176a15140e88acd03aa27740e78b23038a0dcc2e981a722ee1d843b18981055d069e135852705a20c6c40281a7034225ea402c31b0b0211cc135852705a221240cf88dc828f1514083898103a629c40a382c5149d15160838981039e2c8c06881d106e6174c3be8bcd22ee1c9c8dc4147820e2aec445814703a629c40e88acd03aa27740e78b2301a2175c1bb81c506e6174c1bc83651a3a210c3e387dd14561e244028ba90a8a2d8c01388a1175e25ac3b1871922ee17a42fc8581112a08145d981db08e618b406b8b7b00c209022a2c1071576222c0a381d513ba03448ca854508e62eca55dc981039e2c8c19d8a4f902a2e6a445c1d1020e2b340e78b2306e6174c189831b1726222c8bb454583a629c40e88acd03aa27740e78b230bae07141b28d1d0fba1e245158ba9202625ac5d7857b0a4615144244a2b8fba14943a0496b8d4a1b048bb85810e91051e0ea89dd04d209ac5b191951765041e0e791dd020e050c4ac81470a3a149c59f8b431123175c2e6837706da1b8c403d0b90e251f6e0e78959066a205458b4147839e041c0a181d5139a256418691dd038a051c57b802704d20b344488b410f0211cc2738335162e20545a185ed106a0b341348027039e07441b9837900c2019457e812f04821f6c0ed8807149d139e16684e6912307540e789cd038a17641bc86910cca1be459d80c3161211a453c8337178e462a0a3c1cf020e050c4ac91dd028e0b141688b17102a2d0a445c6c30ec520562eb85cd06da1b9485c9090828f041c0a181cf028e0cdc19a8b0903e62c5a39ec2af0ec51be62ec83790df1051e083814303aa073c4e685d906f2051c130826b16122d0437cc6670d21051e08381430e7a07540e789cd061a477406885d7038a2d3c42189090fb21d0459986f9161e051c5a190130d4a1b0c8f087491689051e0838143039e1be458791dd03aa27340e2873d061a210c3ec83650e822ccc3a38b410fe62d3c4458909028e279c1b985d3102a1d8c35286c7167a15ec44746f9838a041c0a1873d061a210c3ec91dd0df204ba447c12f030612c400e8784902b041c186814301a2073c0e8837306f247845a288950e921aa43168b0f229a2bf23a3c5d906f2403a3a0c029025d1cf60e787810efe2d048ca8b428df3073c083814312b20dcc2ec85d306f21be43c0877d168246f45a246f9820e073c0a191dd03aa27340148b3305160c340e281d10bb2174c1b287f30306461437c8f6d16791be60e881d312d5093e26f8492820f07441b985d303a6041c5728763049e1b0c36080fa89cf009c1348a2a849f174c1b981d1020e2b943b181cf15360ce48ee85d906f22b8c168852709ce1a54570824f06160c241748aaf15761be455385ed18ed1be61b983792299093e0e881d5138211cc135852705a21dfc35281cf153617340e2836d169e20fc1b288f1102a1f1c38186f90bd617b43698ad5154e1dec39e824f012a025c55b911715b5093e32a81cf03a22a6c0e29041049e2b040f98ab68e7b07440ea89c1039e2a6c2eb85d90b42167c0d28adb15be03541d4801b07d915266318c5b0cee317a273c1d115c61dfc2e983730ec21d8c35281cf15360ce40ea89c1129207142ec83790bd24724381869111e22b841358b4f06160c245578abb229a180a157c5cd06da1c9c51b90b8820f073c0e88a9b067207544e091dd0bb20c3c0838ae309ce17a4157852705a21df40e881d51382073c54d85cd038a0db45a7883f11e2234440a87010da61dec32a91e91f822b84332866715b62adc04b824e89cf0b44293877d03a207544e085cd038a17641bc836d0d2a2b841358473169e0d9447887dd09ce1c047e086d30caa1dea273c90903a20de42ec869515c203440e785d30bd62b5427387470e961a9c2be8add1eda4612273c1d106f2176434a8ae10bd62b540ea89c108e6149c168877d039e2a6c0e2862b230a139c2e28545834204aa273c1d10bb2174c2bc8f6d15b90abe133826104d62abc55b8ae10cce4332083c7390bae17341bb836d020e1dec3bb87130c3a1a6439b4107839e074454d91dd03a61b943718ac10246040c61340d18b9a073c0e8836d03a61c6c3bb82af0dca1b8c09180d109ce4774083814315be2b040848c26820f073c0e98123162e2cfc0838c2689cf073c0e981230ba60dcc38d876103aa07140e885d906f22c8c4ee8bb7159a29c45d88b9b0efa160418d81090a3a167c162833b18561cec61787050d2a2ecc13584731091034638d85cd06da1ddc36987790ba60dcc3b081cf038a074c2a2854f0a920bac1ac8ab30efa03440a2873f22ba2c8428e8847111e139a068c77d039e074c09181d5038a074454789b9157a2b2c08182c5067614742738c2b112222343a0866f107e1e6c068812c85d7073c0e8873c855f174c1b9871b0ec2073c0e882af05d61cf60a7814b0e3a2a82175c71b0b9a0db43bb86d30ef207540e8911b05d61cf439f8145137211cc2348acf0cca2b1a39ec3590a4e0b442e983730e36) (ReplayFast.packedGroup 6 0x1c9c35d40d1820e048c0a7814b0346052412881d103aa073c4db8147153a11cc3c0815101a2175c1bb81c506e6174c2f482050da61d943b08c85154215cc187862d108a211c57e878911d21d243528719153e17b48e28a8515f62a2a102c5e9034607440e7893b03a627a42eb85cd06ee0dcc2e9836d0eee1c5c30e8a9f05a217ac5488205048215cc2b78aa1055e2a5a120c1a303a207540e789b708e61e040e989e9038a447c423420583a207540e789b708e61e040e989e913ce175c0e283730bb2174c00d801d07de1e545bb8763154215cc18785df108a188c3c4874a829305240e881070246053c0e7814b040a2a2c2e983730ec62a84187857304a207544db8147153a11cc135878103a627a406881c50bb20de40d18845112e1e243d0874b0c5618b45498afd086608f403081e701ae009c54242058246073c083814f029607442e983730ec62a84187857304a207544db8147153a11cc13587811276074c4f485cd038a0db4164877b0da6068c423884911d20cd48e28a8d102a2a7a0d1c1d1039e24ec0e981a313d1052612881d1020e048c0a781d5039e052c4db8147153a11cc3c0893b03a627a406881c50d4a05245508573061e1d24483889f034714742938a9911222a7a0a4c6a504a207440838123029e07540e7814b136e051c54e84730f02074c4f481c502921b0c3638a9f152e0b44293856f108e23a438185e90a9105260838123029e052c0e881cf0ba60dcc3b0893b03a61c9c35d80fa828f041c091814b029e073c0e885d906f21a440a385990cca2a520a3c1070246053c0a58149028e073c0e8893b0bb20de4348880515420c3c2b9877d03aa26dc0e989e901a2175c1bb81c5113e1714483866f0e921a940d18a910052081454f91950e2601243b28bec840b073c0e981d113d20b4409741a38292073c0e881d5136e074c4f481a30e8e2a7c54282d1004e04ba0a4c1cf03a607444f485250a4e2a440d18a9e828f048c0e78107029e052c0e881d5136e11a41028a94824707540e78123138a051c2398469164a081458e4147820e0d640a3911b0a4e0b4428981cf03a2048c54781490aea07544e280d113ce17340e283730bb2174c1bc836d04a2227c2e288ef120e0904348877b164a1b4c21b86ff003a1a943b18ab3112a188c3c942418a26041c1ac81472236149c0e781d102462a3c2ba81c504a2171433787c9113e23bc16881d5138a25442ec83790cc62c742a286950df217a44028b050e062acc13080990d4e1d040698b1f04822c622a2c1cf02461954289810706b2051c88d852703a22a3c2ba81c504a2171444f88cf05a205240ea89c513ce1512331c6550a26041c1ac81472236149c0e781d102462a3c2ba81c504a2171444f88cf05a205240ea89c513ce08142a2cb2511ca19ec21b801d0f2a18442ef44378cde04ba128c547020d08162ec83790cca1a420a3c513039e048c4a88107040a10dc0a3859704a1144e0e7812312a203441b985d30efa2f3439e8b28886f073c0918951020e0d6428e825191222c82120c1cf03aa27140e88a8f0bb2174c0308067146a2c6a0d1c5d906f2068a102c1cf03aa27142ec837908e611c45928b19034717e434a4147820e073c0e88123151e15d40ea89c506b207142ec8379113e21142e2890710123f0c442866f028e2c9434a91950bf22bb458c82cd0e81051e08381cf03a2048c54781490aea07544e2835901a2175c1bb83730bb2174c33a826b028e1a943b18719156617a444a862b0c5a2c6c57e81a3163e081458582c9125a1d040308a35163108160e781d1151e0c6c1028061146108161b985d90ba60de4120843703ce0e4c30241a3839e07544e281d1151e0dcc1bc86ad10ca2c2c030824103b6079c5768027059a08120a3c1cf03aa27140e88a8f13ce0dcc2e9897516521d8c36086c3163e2c2c16483130e82223a091c14703aa07440838145137224fc2cd80d10bae0ddc0e781c50bb20de40918acf0d221be43328663100a2ad456380c30a262acc130809508d2306c611877d0eca47246108713183e446c37986f50e85048e0a381d1020e051449f835901a2175c2e68377039e0db40e981a30a8a094488d881511222af4091810318621d9440342518caa07540e8814513722ad404a847304d61e042cd8359038a149c336889f10360942336c1d106e6174c2b98ad30cfa1d822a2c107028a07440a385cd06da15120d1c147020e05142e681d106da068c2a2c77b0ef21b4c2a2911b0cda15cc569867d8e4e144a336c10706b2149c16881d503a205144dc847304d61e040a3859b038a0dcc2e9837922d2212444f85ed11de2a8c37f86a50ec62acc0d48315229a2ae22a2c5cd06da1dec0ea81d1028a26e4239826b0f0224fc2cd835906ee073c0e283730ba60de40e9881511222af40918acb02060b14615851d185a19dc61487050ec630bc8628ab2834707540e88145137211cc3c0893f0b360d640e286550cda19c456380970a26068c88d881511222af456581030a3a289a0d1c5270345144e0e8893f06e6174c2b9856f15a62b24157c6bb0ec5068e0ea81d1137211cc13587810bae07142ec889f0f36171446788770f9219f422480d50bd217ac1ce801b07da2b0a0a3c1d503a2041c0a289b9127e0d641ab81a3033e0cf419d8ab5157a1be440a8acf2236))))) (q (q (q (ReplayFast.packedGroup 6 0x175c0e285c30b7a11bc2398469230a1c9456d86470c72190c37981a9034e1d2c4848b4f059a0b141688aa715821bac2fd91f4834f17341b681798e3619943bc412b8bd6034431081cf025647740a181a7088e05e41aa82ef0fb61bac29384410de6478444a89030fb204bc2f5812b0286073c0ea89cd23ba069c2238179066e2c2419a8523162d11062f5812b23ba050c0d3844702f21f6c3758527039e074419b8b09066a2c5c0ea89cd061a034431085cd038a1764273872508e616ec57e86491672019c2bf851d119e1f1c44f80d30882024c59d867108bd14760ea81cf139a11cc33f85ed0a3916ee2398065045220443e380d70a47009c28ec1f315ed139e0e781d5139a07443218645167202440338bf8888f07540e785eb0256050c4e680d103a21e043be8725168a190c3228b390122019c5e241a783aa073c2f5812b0286273406885cd03a20db4133826104d62bf458487250c76191433387790ef6068634e873682f3073c2f5812b028625648ee81790a3a149c59f88910dd505e60e785eb0256050c4ac91dd02f20b141688177162d05e60ea81cf0bd604ac0a189cd061a477406886210bae07140e885d90f2e34741b288cb0fba28ac59981a109ce05e40d3884923c215fc2bd9185025e2cf4321801b07261c941f785e90fd5069e2f5812b0286073c57b8b3303aa273406886210bb20de40d3867b0e4a17f434986650cce29e459d41a78126073c2f5812b028617342ec8655088e117c59d4179838a04ac1868d1d03422d3c484879711961e840ea81cf0bd6050c4e680d10c4217340e8836d02f2034c2db806500ce2bf48c286490c8e1bcc392874b0a8a1c6c32a8778834307540e785eb0256050c4e6830d01a218840e8846f08e64614392864715fa0194255412b81a2260418b812a82f31e5c42487a102f2034a095c1d314e2148c375877f03aa27740e78b23130217ac06881c506e6174c0958bb3034e2edc336875e8257073c591898101a217341b6812b067a2e0c33381838ef21dec0a0c69d1ff104ae0e98a710a461bac293877f034204ac0a081d513ba034431081c503a217641bc85bb0bd21a4c2e08b4f030624245bd8065180e024432186f30b021d322e0c1d513ba09843338b828b771dfc31087df0e062edc4788645169e099c5bd4523834204ac0a081d513ba074c53880d10c42175c1bb81c51576148c5e587190bd21fac5d981ab0bf22d8c024802717d1148e4c0835b81a20c5e81586f88343074c5388981058a0b443638177902a1baa095c1d314e2260406885d706e6174c35281a1176e1d7c09582c505a21b1c8e686ea825707544ee817716f6099c0a081d314e2071409585c10b76149c52b86eb0fe62aec1b2412b81a20dcc2e986a503422edc3af861b03aa27740bb8b7b03a629c44c085eb0bae073c0e888eb175204ac2bf857b230a2ebc1c984d106271a842f3412b83aa27740e98a7102ee2dec4758ba900ca099c3528141039e2c8c2f585d7038a295c44487ef0fe6009c3ec8b630256404c0cf86eb0efe0d920d0c1d513ba05dc5bd806504ce074c53881cf164617ac2c081a10dd6149c16888b1033e1fb20d0c6a503aa27740bb8b7b04ce0c4c5d9877d0282074c53885d706ee071438c8abb035617e45b18ba9059a28ac1b241778d4a05040ea89dd03a629c40e78b230bd603442eb837702ee1bcc3be858103060d7c134826b16c62ecc0d586470dd62eac293846f00ce287406687ef03421f64095418382ee1bcc0ea89dd039e2c8c06885cd0bb20c4c5d98647175611bc03381830f42034c0498095012e2e0c5d6866908bd060e0ea89dd01a205dc37983131766191c5d581410fe2060a189c77d028207544ee81d314e2073c59189810bd6034431085d706ee07140d386eb0e322aec2f4884d11a22d3c0efc2c5102a1b1a0bbc14103aa277406886450c922ecc5d580670afe05dc3f88a1c82ef07544ee847304d6034431085cd0bb21e844658a470cf6024c221865508be2eb20a0c5eb039e2c8c0a081d513ba074c53880d106b60d7418b817706260c6c5bd8b93176e19145d98523004e077c5b186a515f5148e0ea89dd08e6074c53880d10c42175c06b88350f8e148c29388cf175e1bac33f85e90d89077e5bd80d10c7e2e4c0ea89dd03a629c44c089e7004e00745b1879503ce20040ef85e70d7a310a3f5c26b08e6221a3d2c1d103aa270456685eb01a2099c1358aaf0c8a1c923b1c47311e621323a3c73d01a240ac0e88743927e1be239ec0d1205617ac0e781d10296053c49d86f88e4b073c0e88ae102862d0237fc5d906f21a5c38291430d251be62e6836d0ef21ddc37ac619146d1bae2f586eb17691bce2f581cf03a2465a375c1cf03a21baa363c5eb039e07445cd8b11028a2af2360c6f122f51a9e26e8fca8cfb034430d87370cdb186c7b146638e6e1a7488b462d8c361a042f3862b8e4a192a311c7251f9d17ae0e781d102de30da2a4c4391ef9144e0ea81cf0a251516135867a8a27002405f42af84d611cc47a42518a4e4132068c1cf03a205bc0688c36848345fc06b4205843e07b20a4c7050c01051e382860282473f3420541078c1e1faa068c1490caa09440e881070246053c0ea81cf029626dc0a38a9d08e61e0449d81c506e6174c0d180d10f4a233c44f85730ade2a8454b87610ec6) (ReplayFast.packedGroup 6 0x74406585eb028a07544dc814d02520d6416889e7003a07cc3ca86c7104a040c14382ac825704a42f580cb06b2149c0ea81d1013205144dc80d7159e11cc3bf859b038a0b440d18aa3067a0cec55a81f30d8d035e0ea81d1019617ac04c81451372166c094835905a2149c3bf80d10c4217340e2836d034a04b4551812b0b8a225c44f87c90cde21cc48381791552099c06b8ac50c8605940d4871b10920cf43bc8667156905e60d281d503a226e41ac82d10a4e18841bb83790c8a2acc4158ab903ce04bc00d8029044217f456140d783aa07444dc85d70bb2099c03480d7083a006c0148383158617f41f74165834a18840e886470c8606a43a58ab28257032c2f58099028a07440968aa303aa26e42348471158e2b0c2fe812a825b03442f580cb028a06940ea81d11372166c094835905a2149c3bf85cd038a0db40d18469158e05e40a281d103aa26e40e283590b3606940d1846f158a190c55986470352009c134862102ca1d2c0cf89030fb204b20d2c1d10ae615c455986431589068e01382690307033c2e287c901a905960ea81d1137218840e285bd08de2b14323864303522acc5a789090e9505462f6884c8133032c0e781d1151e15d44a881d5138a04a42f5835905a2149c3bf80d10c4207140a880990bd205943b18b2482cb17341b68681030502660e7895103aa27142eb81c50bb20de40b28b250d2604ac32a873f0cce2c743cd85c5160a21dc3378437013211243a0801b073a0fb458c41658c4217340e2836d055e19540c141518bd6151c065412b8bb20de433286928253032c2f580d10c42175c1bb81d5039e074c0948145029627145048951164e04ac0a890130e3206ac58c85e9164a213446781df1455054606585eb025205140e7814b12a20d6a095c0cb0bd604a40a281cf029625440688aed062e17ac06581290296074c0e78145141207544e2802704d22c9c4a880d10c42175c1bb81d10e261c64095815101ae01940338afd163619041aa4151839e07544e283770bae1c6409585e903a628240138269059a1f0c3e387d9119e19fc59285f903462c62095c47308e22c942fc8b188253032c2f580d10c42175c1bb81d503a206943a381650e3204ac0a88359137204a40d3847308e22b3c2fc8ac2834f07540e889b91546009c13481a701a904a60ea81d113722a8c01382cd039e2a3c1bb85d70e3217a43108093033a025c5638261159e213446787dd025109862e681d50bb2074c2fc8681009211845e982038a0e0eba0d3c1d503a226e4551802704d20b341bb85d70e3217a43e187c70fb2233c33f8acf0bf22b0c0d1c525025d05461bb85d701961d1c38c85e90bd603440ea81cf03a2074c0a789b713d22a141668269004e054454e85f90d0201245488be70346202410141a383a207540e789b708e2074c4f485250b9a17643e3883d01aa0f04049839d088a118454a4151839e074c0e885eb0196053c4f481d5136e009c0688621109a233c0d187dd059a04ba095c5eb019606941bb85d70e8e1c642f480d10c42073c0e8812b2026069c0a7893b02a1069e4f381d5039e07140e8835913722a3c5678ac3029a166c3c0826b08e621342928029119e1f1c41e889f01ae0f0c2b8856f002a3ea20a8c3770bae032c3a387190bd217ac068862113ce07540e781c503a2074c0a8814f136e27a454e8a910f0209ac239884d0a4a00a446788cb0f8e20f406b83c3002a001c42b81a7112e15c484a41a78196073c0e8859711222a620d2c1cf03a2446c0a78a9e82cb032c2eb83770e8e1c4a095c0cb0bae0ddc0e8812b15a21d1c0d5412b819617ac2eb8377039e07440a78a9f0e7a06aa065c5eb01a2175c1bb81d503a204ac4a48acd13820594134826b154e1c9406586eb035617ec37f87168197034409581650bd6074456681d5138209ac39280cb04d22a9c1308ab706be073c54d81d313f2149c0d2812d02060b120d2c12b02ca1e9437981d103aa27041338aaf01a217ac566826b0e4a191c56c857d08de0d741b181cf153618840e287d70fb21e24423874b0b42069c56d40cf833a0694512812c819707440ea89c104d22a9c1308ab704ce2abc0e989f906ee17641bc801b0052033c0658ad50bfa0884349823704ba2fba177c37906da3f52162c1f3158105960e8812b02ca2524068866d03a204ac4a480d104a30dcc2e981778df21d7a0b2c1d1039e04ac54d81d5138225242e6836d04a22b6c0b28095156e19c488b87790d3a19f20b2c12b03a2094456d86f302ee15e456e81cf0bd615f48c285b7159a0c3c3be82ef15360ce40e989f903aa27044a481c520822b0440a86eb05a21e5c1b287a10fee03540d7801b0052041456a8adf07520592128c1d102561bcc0bb857915ba073c2f5857d230a16dc566830f0efa0bbc54d833903a627e40ea89c11292071404b90411582205437582d10f2e1e8406a80d3005201845a98ad482ef07440958acd0de60c3c3be82ef039e2a6c19c81d313f207544e08949038a0b140d38adb012e1684820825102ed069e38d85cd06da07442f5812b0eee1b4c3bc86551292069c33588ed06ab1b7c2f342c583a204ac566830f0efa073c54d833903a627e44a480d10c4207143a58909169e0b14168817782ee2b02177c1d102562b340e78a9b0672074c4fc81d5138225242f580d10c42)) (q (ReplayFast.packedGroup 6 0x10b48d4472583f63e540fb46ff842e07e2291c5231b1d1be61e780428de70d9c1b8836f057a08840fc46eb8de20f02373c79904862ef40f146c78ba2093441946c5826204cc08c81f903f609bc110420183fe080235ec2b3240207e235dc21303f11ad621e8d9a8cf7112c34186f68c13074c0e880f687530ea433d86088d1b09c407546098752182423c86690d2119fe27583d1075d19f60f191630ffd19ee13986088cdf161c3ae466d82d6159a332c23904620dea32bc3b71949192642b86438f32209c318463f851e18c22f7c7f91ede226c0f1838f0bde1aca31dc54d081518e640088250c63078c0fe90ed050918a61e783ac8c4f18546cd462589d60eba2f6c4dd1fb517ae1e884f3075d1716268853501ed170e20984048b8316f444189f28b7b015c00345bb89de12d424e45b9824e03f22dbc29510b20e922d7c1270069166e21c89248b331fe440e8b568aff0f541d7457d901a04422bac54d00ae3e1a1fcc3f9092115ce308841306a915be1c8885710a61e64456862703c915ae00b81d71f2e22bc1aa88ad0f321ad431881e48ad3185c6d043f787ee0fec1554547802e18a431281e521a622b43ff4545876a44c22a1c4131b51149e2a586171f45148e1478d9c8a3b103c8a444e789be11ce178854f166111c68c886b288c336843078d9888933f4c09e852f07550aae1558490888f01545ae44418c2a2d7a100c011040110de1058a5e883b18547c243db83b245921e1c60d131d0f060ec8b7486cb015c5fe42bf83b20afa1b1c33f05790d7e02a891a86bb075c7c9435b8c1a46221acc6112061063602d818c8257099c095435783b241ea1aac01716e10d4e1be8c488103284c040433b83ae410a19cc0271f210cde18d88d484d71a6c83c412984d604a218bc2d512310c560068d22861f01348e942ef8c3a290a175c77d1179032e17180ca85a311cc2a242cd8b0225d2162c3db17090abe30c91ac84d318648d7426180ae473a0d5c2e3035509461a485ae83bf16c43ce41a986a23dca0d3c3510d1906965099244834714dc80941a185ca46ca0cfc37d2465060e29686e682f3121c8e041778b2227420b2d0c309ba3eb20a8c53f09a612820a6c011077e0e3a0a5c47b01d105163408602825b0ed48b5412988e6034c524854481af15ac2e3856881ab0dac11d40d189ca0e92067c2bb03f5032e29981aa81330c8c395875e812b08dc0f640299b7a10f46e440278b9a073c0e8836d01a218842f580cb004e052c0a78095005216dc2dc8599152a0264550830f0e96241446580cf0ef21dec30d81a0819f07440ea81cf136e19543328545153902660e781d10bd6032c013814f0296034449d866d04a102560e781d10296053c49d83730ba61c6c0bb82ea8053073c0e885eb0252032c013814b03a6053c4f4852703aa26dc3bf80d10c4217340e2836d012a0d4c19b8a8901ae00a4550874b120e227c237847308d22a4c54e8a950c72199c331877880530344094877f0bd6032c013814b029e073c0e981d113d2149c04a8353066a2a3419b8a8901ae033c409835703aa26dc31081c50052225c46580d5152604ac57e864501322a72095c0690451035631081cf03a2190c06a8a9c81af073c0e8893b06e6174c2b985710ade2a845498a970c7a19b435d875e81ab07440ea81cf136e02660a881f3150902560e781d10bd604a406580270296074c0a789e90a4e07544db893b0efe034431085cd06da0254468809915fa0c2c13380cf0b7a15cc2b88aa11526190c54e867b0caa19b43bc40cf921218840e781c503a217143a58029154102660e881d5039e26dc0e280990b8a11bc2398a930c8e2a7204cc1cf03a2033a04ac1290bd6032c013814b039e074c0e8814f13d20b440ea89b70efe03440e2809915fa0254067c5730ae22a843248a92812b17ac0e881cf0196009c0a781c502521dfc0a581d5136e074c4f482d101322bf4293893b01a218842e6836d012a2a8431f8645153a0abc32a8f630ef102661858267169d025609485eb0196009c0a581cf03a607440a789e905a2149c0ea89b70efe034431081c5061e1d2c5a7890704d6099c44f8a9d15fa11bc3238a92805307440ea81cf136e11bc2398a930c862a72013c0cb0bd603440e78027205600a40a289510df100a60e880d1004e40ac3a14027825217ac065835905a2149c3bf80d103aa07140e880990b3605144dc80d7159e09ac23980291552009c0c185730ae22acc3248ac4804f074406585eb013205140148aa903aa26e40a6835901a2279c00e80271566192456283f70f25009e06585eb013205140e8835903aa26e40138aa3003600a455480d7159e11cc135859b02520b44293877f01a218841bb81c506f215cc3b185c5025617a45a78221062a079c55c402983a2032c2f58099028a05341ac80d106e6174c06785730ae215bc2a18ab3158a2b243af863d005217ac0658099028a07440ea89b901ae2b3c094835901aa024c04a8097156a0bbc563402983a22b1449f81d51372279c014801d15861e142f383930d4231f206ac1d503a226e4239826b11fd033e0ea81d1019617ac04c81451372035c567847304d6166c0a6812906b20b44293877f01a218844f381c503460abc3cd85c5113e2a8c41787c902560d9418880cf003a04b455a86570f25033e06780d4825b) (q (ReplayFast.packedGroup 6 0x307e41b82f697db2bdc5f68c1e985f07bc0f8820901c930b615c825903f530ae0288d369853071c0e5810a9847181c13e8690983f2b5457b8cfa981313742474c078c2a375a5fec0570a9a0afa46ec01511b92f9e12e82ae979b1a5c38286c88adf183c2b74bcb8c2e3b3a5e3cecf0c263b225e2c4df0a9610f47d84b418a9a015c7d18b411eed230e21e88c2977b16f45d64bb78c2a185c7924bb5846e3eea5d9c54d22d92d0e30a8b42976307dc4af8044975f09ec075493f8d2e1c1449f4bad8a9a220c43890bb22d919ee22a8b4b1dfe097451283ad0a5619ec1f74bab8de21aba5d4c6151be92e6e30a8eaa9727185c6fd4b858d0218125bdc83d0e452dd630a8ed496e30d443bd4b658c2e15225b1c54d0c2a3e8a0a7c4e1055207643c782bf0fa2208c089814f21c525d602b861712e92bf63098afc96c322545afc68115992d7630a85489553005c2548aa9131d2d46568902a969f1d3c3674ae199b6367c0088ae0969306748cf4b45802a00446454b438a9a22aa4e6c54b0dba273424945498bbe22042a44b4187121e4a59fc565004d15264f9854d00ae152259ec6171d192cee30b8eda967312a4599c1d905552ca630b8ef6964f185c776463b8a9a418431d4b2585e23bb2590c05712e92c7e0ec90670f1e0afc50cc7e3104628624bac54d12e92c761708fd28fdb01543f6497583b2001c15f887118112236254897489d322342744b1b8c86220a2a4c4d30a9205ea58cc4a91f4501de254807711d9107602a841c8ad71b540a641e18ad6078258bc5ad0ef12b1e308885710e22b1a587c053033a2c143c74b0b9de61a6477749e780a606744f3878e96131e6431841498e0a0524303827d20c92c163e8811295fb3e5c46f86dc95f712a44e84af794262b62576c69715c92bae178828895cb1c1436646d185463eec0f782230c6e1ce436786d10d2e17fc86e4ae3882618ea570c357131d2b7e2a8840a95bb0f343484adb828e0af256cd2232242082c8a381f903de09b41a3895b06f52b1e2098057158d2b5685f820d03de490c0f6483388fa20ca569c95b21b524fe376893f02f52b461a2877a959f01546ca4acd88aa097437b8efe95970a7c0f84ac98d9e1b2416f91ca958f2d941c64ac585e2397a561c28b0d9d2b061a7867124152776308841313b92af615986ba95770b9c1444ab9802a34a255bc0e106f52ad600883bf0f0925c61538970956715445914a79802e29e23f8c1d71565108e21187f095672a445274aaf83220dea554c799104e18fa553c615115d2a8e209861115212a7680d916a9537103c8b54a9788a611342ed4a958c22104c513c1d7144d2a4636a8f7b16ca45aa2f7c4a9002e075c14785ee9193232414443f980021b5444083f907212a3602b8e28951318542218f7c950b18547734a7983ae1e4a538c50114bf11440bd4a4f8c2a177a524c4a91ddd118e3098462948f005c72845ef8bde1e0a51fc4a91d5928d606c808a9463005c72643a9875215fa515c0530f0922565a5845504ba3bfc5d38a25112a470a513c017214128965a5845504ba3bfc5d391c3007a0eb250ec54d169128660ac81090511279e3f2815887170e2c26983af02f60ecc21c8a3e93bb18ec1b28867076641ca4e8c4e105522d8457949cd910223824e2c4f113830f4c1d749b98de213841e0498f9106215c4ba497b8daa22044bad0af071d25ae2708fda92b30bc476749518dda24fe1a5920a925b134c15486dc92370f4448cc4f1075d24261128b8c91df1844477490780ae15343088f788c77015c31d48ef882623ba482c057087e41ec7d34903887e40f448043ff89be1e4c2ef88611102201c1ff849285073fbc14148ff89be27ca47ec217174d1dfe3be877f0d6123d62548fda91e70ed43f948f1876a222a42dc85b0fe523be02b854d16a223b6254916e91d72bac06848e98b6606fa472c4a9048d2376027800691ab348400a8e4e91a3137c2548fad0fe5233e25491fc91971efc05048c982b21f9c41248bd8de213941548aee91630a9c77f48a389ca0aa43da48a18c1a1e4a290c521247122161db8884913f1bbc2fb489783f60b540fb489584f621da448c20b174d223e8a291489117137c7d787f291130edc1da8cd28a8f12a41478546910f12a41aa4885a2323fb243bc1f703f60b541104873a4420e8a432c0430c6b01041d981fd211115ae2b58634909b0aa450c4849857607e2423c4a922c121162548e4e90870bc4307835c907b209c47e4835910612422e0c4df0b81201620788048ffb0edc25487fc905f0edc1d1481589520aae2a680570555204e2e385d108b12026138837a900f137c1d3480587660e523ffc34d037d1ff61c788550fe7137c1d247f18856176a3f7c5a522211fb602b8d7c8fd704c4507921f02390ea6492821703ee07e40c183a88fbf13f41d747dd830a03e23edc6110a411f668c986b2811f02247c5808e8f930c9411e47c3854a0c9c07c47a58a5e14ac07c807500851e8630a88c88f3b0efc0ff872e8f1307440ea80888caf0ed432b4781863a0a922f7c0170bdd1dde1238011076e01da3b1c6111b3115be39d87208ad7228c3fe4547802e15ac2a3856e8ebb0edc397474d8552414c5088af28e97218c1d247478c22104c2ba474385721d0612d81fa8e7f0dac1ba8211226d1cf61f080448e57) (ReplayFast.packedGroup 6 0x27a47c38251050a20943f3815302aa0bc429f907718d9086e622838101ea0c9c7f18f910b1243647c582510b52086a7c5c1cb039a071c7c54f91986a072c0e3849f09361a841288ff318d93e2e4d48aa180ea002a54fc13101ed2a2e0e481c71f1603c45458aa10d522a7a7c5c1cb038e40445024f87809e014c5fb8f69181928be25c8c4285af0b5c517487585a621d273ec2551cf93de681585a70b06159279ac25b249d053e3d786d5006a053c1c747cd850a1f340854e8381ee03f42c78198945f14bc5174e438b06169c2ed4e3d84ae08440fa4e1d9c3a15342a88f349c3b390c2a58e3c8b7f16fc70e854b1c3516fe2a885be9b7b47ac2d9910903f533d623c8669221533ce32390cc921721a4460890a99df13840a4c1490225331616e811c9983134c47f48e9817a23a40604c778262047a631c27f01d1310e34d849e97db0a1440f8f6501a12ef61a3827306f52e8e34c86cf0d9214dc16f87168a8b005c0eb854496cb0ef48814b638b0614a481f4b5d88f60eb2530ca6120452d0e1538ba296733e0c3664b1f80a210542054afb85a60b643654ae185fe0d0c0b64a61a012298424f4ad98952031a544c5b30bb51f6e3ed892e950b0f348608600948f05ac2d4817093bb0a8c0f74977830a023a4bac04d1a41242602a8a889207075c48448ff80aa240a3d2c5290f490d4e1a99008866f1df419b46d18c222a122f7c61121e116e629f8172875304441d4828483b3061407b414f824e48fa001c14f0bde07640a780030b72004436888ff10fa21ac4838cd31b7a3b72368c0151a7507660a781d90bdf0ed42a6888a83b3000c0ec85b98b72053a0ecc0171ca9053e2f7814f002200044ba8ad903b2335447789070826184466c886706ca0e2c45d84a30da107664ba85ef0006053c008801506fe002c4ee8a4703b22d7456c8cd71ec22f643a3809512960824151829d19b20dec2548afb04b625dc5704ad995ee25d2523cc5b15b2334a4eec13f03b20e0c02f8b5d0cf634fa4bac5ef029e005c00181d91caa28745b28e571cbe2c8472d8afb166639723a3c37f1ed117be0a78011199e17bc3a3820b012a076463147478a3a053a2f7ca47029d147600a8d36829f17bc02b89dd163e14743a38b21029e3baa3a3c14f0e8d147658f8975000607641c1851d16721384154867b161e368258fc9dd06fe076458f8b3316ba0bbc7734b3983b22d74779467b959a2e9c33d891184fa2442590c69916412cce34e8b2186fe3fe2561c31f05f917be2f78ecd09c20aa450cc9f318ee21ea2f7c1d900ae28641788ecf0bde1d947648a4f1f56310a2f7ca1905e23b3c34e80031d8a015c0ec85ef1d961d947648c63154e2d8c3a78799104e128c56186309433153402b81d917fa1e2c50c878e95370ecc54d4ae5877e07fc9024ae3824e128c14580fc92e30f54303481589064332001c815002e00445718815002e005400184df034a085c37f82a711fe21ec40681130222049c0208d2101b206746c14815800616e60ec85c087530a2c2dc40038202122400183a9002e00444b8883d164220545724b21998e2fac56a49718752004400b8ccf034a394240ac37f09c20aa423981d919ba2d0c8e48cd6875320544b883a895cb33645548ae397b22b5465d497186fe45440a7481587520dfc00188150a3a05f43058b20907b24942bf83d5042e16ac303852d0a192056001874783b2205477a451d92ea3be21d4c3a909c22ff21d4c0031d990526406887b0925000e08080030d3a0ea43a38017002214741bf8ff9239205247bc8cba8a3b1c142a689710a3a104c3088ae3107a18ec4338cc1094622ec36891e48e8f0ea4001869d0a9a04043a38ae512e20dfc7fc91c902923352572c70500ae07647d58bfd0556209426984a30dda41a457249718a3a20f4677474783b21d1a41ec705042e07dc0a3860709061d94885451d89121d3c5e6897109460a9c28e81f9042e2cca1d4c0030d3a20f400b801118860dfc7fc83a9167223bc66a4b3997d22b546624b3397c22b54660483d80061a740ec883d06fe3fe415585bd09522b1c7744971979a262c251828b1f4920f60ec88151d95000e41e8b1f002225c42f4800317da397a001c83d00062c7e1bf81d912ea2ce458f8ef692e30dfc0ec801712e22c7e51b860b177925c600b897515523bda41ec83d12e2004467a80038a9a185c00149718a9a015c59c89710d2e2ccc2518ae51f0e0a8c741483d8a9a015c00b8f8512e22f2c59984a31d9e0bc441e497183b23d3c1788b1f19e6085c4b881f89f0f0bc430b883c9f0b005c59c4f798e0a42fc10691e5028e0f348854149924a0f540a4451d8c3614725c4c28b0c611476382869d0e9e2f344c5828b0a3a0a9c37687670a52142a28ec017050a2e2441282230daa14743284f738c16179a5d8c92507aa085c5d8483d8d2e2b945e6828b0e720a1c41e872099eb3a0c0d28cf493171a5c4c54f6d8e9e40827b1c6810c013c961da8f189d1b13740634dbd84160252691c74f0c9905961da816499f70dac17e40c7802e031a5a7c699169d321626f8c7d0802100c4e74c7d83b22a0c1fe82be87f3177c1fc879298ef236c36e4003800600047d183891eed318e50e8ec698930a8c865487f876a21fc4794c4398a2394456c8cce98631b3c364828b0dde0a14508ca110db5)))) (q (q (ReplayFast.packedGroup 6 0x1072526c0711f4528f60388b7c878701c41e14a1b80e23df250ac07122b10d6e038835a941301c47ed446380e2118a502c0711eed27f60388a4c8f1b01c43c649fb80e24282499c07112650d66038835893e301c47e2478780e21e1a3c1c0710f051e2e038878a8f1f01c43c748af80e222ba4f3c0711f2d229603888a4915301c445445df80e2177a453c071114d1e560388794800f01c400347c180e21f024f0c0711505275e0388b36936701c47d5496780e2279a4aac3b70f0924760388b8c813b07540e7809c8f0b01c43c2486583ce182239ac0270bae17340e783730bb20db44f8466d80e23ea2320c5d703a2174c0e9860901f20a8c268412992ce2f941db8c82813b2c1c09489d7013a271a094c1d5039e278203fc3830446103c2ec85d3085a10bc31082370c82191c03f8129187d06b62e681d5039e176405e80bf04ba1162094cfe100c207540e7866d10ca1cd4094825d017904a632a85d90706175c1f385cd03aa073c22d81ad12aa24744c68989012e04a239ac5cd0bb20de41b684591366097c0fb81fd035a4222336c5e70b9a073c0e883730ba60db44fc87350d420bfc33647358b9a073c0e885d30aca158c39a816a93f3175c2e681cf06e617641b68027031a0bf24f8c18d060121960ea81d310c926d609a84c701f11fd62628e19173e176a262c4c50996176a380c0710fe90ac61588700935b16ac28648398a663e0a418c8391061257e1de85f723b20e9249bc26f03f60d341bd492b92be012248bc53f14a520b629b909090431c5c8e58533093909be0fc826f03f5202630d90968f9f083c12a81f68f9b14bc29a849c8f7309ec07647a783ce1b3a294c5290b1a176a3afc05b0acd1c761a4812103791c0e194875e85270b041408292890f121c7a585511c89121e2a6854b1c8d0946138825e843307042e38198838b178c1be864d0ca2164c23f842e83770cac11d4163868e20220b0c481085d043e3d38702818f121c63140a9843207b203ac0a9184a04c408780c70946072c0e481cd038e0a9c07e828b054630f46228285104a1ee403a892b1352002c38e804b17ee004c037840f201210546254075854e01d4629810f018e128c0548c2501fa31141458285104a1b541518c3d05a607141a481611896005c33e81fd008e01041d981bb071a10545fb416181f2455c80483d907ba07142c985db036a444c04187ce818f208461e87cd00ea314c08780a9184a0714098882d01fa03dc2c784c7099e312c15982b702c23a0c1bd820f008e01041d98485018e176c26981b5023d05860e280a9184a0acc1538c4500ea314c1288c67104230f4098882d01ee0adc0b0810f01fa133c6258917104a0a2417384c70b1e1f345fb832f030e30d41788c6d135a046c0b184dd189e0ebc0bd83cf1511058e0e58a3d126e123c112800b10fa31743f18163205526b60e581c7023e28042698225111e31742079020922f30f403a8c5304a2319c3e68bf700261b54440838f091e0ecc26984dd12270ebc627482d854e311403a8c5304a2319c4108c3d0f9a2fdc009828b050a209436a8881091e134c26e8c4f075e3fd41d9838f189520867fb810e8f9f072c0e681c71352244c38a8f69186a07042d4854d13691f3608780a9184a072c0e481c5039a0acc15b8131037601044d3820f155d1c760e581c9038e24ac55089e884a302a415d8c24837703840dd82a106f50586195837b04ea058210dc275221d075e873887c837746dc55b410f8152309403a8c53054e0acc15d82b718ce311463281cb0392071409881bb021e134c26e811f189e3f842bf83af02f6414462c900107a616cc05b86f10bb607040c489fa821f043c24741bb838a128c07e80f9064e0a941bd820b228e058613b8040821f071443d888311b6209c579828518b20a3c56a8c3c815301d462982a70152012c0b0810f1f7e30a2087c10f189600545fb805b02cf30d40018c4482c3075c0a9caf71879043e0878c4f2202137c3e8885f1a324404406887b201a091a087c1cb038e0f2c855810f101a21ec806848e815301d462981cb054e002c7f0837d189e2bdc625910109be30f400b87d103ae3f1442f8055208e23cc6068c6111fa316203ac1cb038e0a9c1c08c4502a602a403a8c2502c230f41478c650d36130452980ff093a134c08787cf0fc6002c0b1c53f0392071c025816302aa30d20b0c153141901d60548153188a01c41c0813101fa03dc25f84bb0982312c632828f187a002c0b08167069220b40cc8f6900ea01ec0e08041122e086481d416781ee03f40e581cd038e26a408f807503063a0c1978a8a82c3061486f815b17ee303408f801509a613f41af8c4e81530a9c62281530702072c0e681c704a2309409880f7140a26b400580a900ea056c02f4153851631141c081cb0392071c15381530436058407a89e904a23094005811b02ce05a487289f113f231b42ca871d13f905861538c4502a6086c88280f918da0c9c07c9105030a06241c081cb038e002c0b0815b0376282450a8a530e3a1d7c50d42518396071c3e6421b8516072c0e381310f9a30920a9c28b188a0e040e481c7054e30d40a980f301de086c29f82511f0e0552128c7e310420a1210dcc35188a07240e3849f09361a84128830318da0bc45474153988a30d41458381039607240e382a70436) (q (ReplayFast.packedGroup 6 0x185c8fb49d380121e22037c06f0f6e1e2a4e3c4d306bd26fe0118c26937b1a7437649bb83aa073c0e989c7004a26a24cbc1d503a60f7c021498d851e19f24c2c41313f525ce0288611148921a614a87828253073c0e8812890cb26fc4ea806d13c91d767d089e68d233d94453451b802e078a011c023188d125e1c980f8891b0c04246445983aa07443c4807f01150dce1808492804711644cb802318a102763ca8f9c8047008c22c81cf03a2074c5a34027803e0242011c37306da009c17e81cf03a211640b681d306da047c28d8497004e0dcc17f805d07020de401181f71f8e097a011c1cf03a211640b681d503a6265c3ae811d06da047c432804309a6146c24b85cd0bb2017422d802706e60bfc1c081f30d22008c4348ff9013a1d8a348c1d3039e116408f851b092e0e04013837306da0bfc7fc89970eba0ddc27f88650bb2175c1bc85e70c3a1a443008a530e2521962eb81d50bb2074c59f83e68ebb1d2c22c451b86e60db4013851b093d1d2e0e881d3097e03e239acb0f03c51966254875c8c830afc3ca853f104a2aec01346098f8a1242289c615087a287a22ccc5503a2074c07c860909460a2c0e781d3023a047c15384d317490c4e00687948603001c44141ad800e1d2a04dc09b0626391204dc00905de174c1b981ad22861d8400f81d503a20c0469685e700ba07b404d8c62847b07540e889d300da26f204dd1471482026c27d866b02f5026e1bc85d9041a1a542e984330bae17340ea81d108b60fb41cb8023013602740f9823d13762fc4600843f13f108f60ea81cf13be2cac04b8bb8813707540e88bef183626ec53b401f8136007c11e83130602116404d801f18c61a7c39a800a88b317340e781d10ba600241c0856302d90c4e177837d0702190204dc37906da17342ec809b08b20c4c12f823d142642fc32c85130ef119662ec83790d26175c1f6837d004626244b9898d013a196460e4513847a284c00f809b0b9a176422c831306f20db412f90bf035a3fe4289837906da17342ec809b08b20c4c12f823d14262f644c28c508a2717641bc86930bae0fb42e6845917a2306460e8c1b182e0ef45df4313803e07540e7837306f202fc289805d00b20c040a0823e8137026c432801f035a0dfc1b98379228608fc87087650601026e2e685d9003e219427d817b08be06b404d83130601219600f8b3706fe06b46318ff906e60de48aa41ad8d3e1a74631409b8b9a176486f809b0e6a117a00fc01f035a0c0486f8864835b21943508381003e0dcc1bc81ad00b22df24fcc1cf03a62cb45ce810314e506b643286a1003e0c4c0d64865803e2cdc36dc05d1fc206b2189c37306f20dfc7b48b7c825301740b640a390d61e2a011cbdf025231ea00fc0a3003e2c64005401f81463f841b68377057a028c72285d70b9a17641bc845b0a22219412f861d06263144613899d047a284c36d8bdd182631e463a843f09ca008c00f89e08db7267411e8c69142607540e781d30552139454086db14c6276c57c8787003a2f42432c36d06ee0af411e8a1313f231442eb85d907da1734288836d06ee0af44328c0b17a2304c6108c19055213941de8ba090cb10fc43249f9841a07d2432c5cd0bb2116c2eb851110ca26167b58c5a90cb0db41bb82bd17ba2f4c5408bea8147028c432823c90d3175c2ec83ed17be027460c8a831829028e0e781d310d2028c08e486998fe309a051c23d0146207c62382a703e64322051c7bf10d2090c6238c7f133a08f45098223039e074c6288c0f184e2f644cb811f130a31542698bf90192003448e80a307e20afa39ac0090e6921a663f8c27039e074c08e811f054e31a42698243133a08f450986db10d2303c21f890110ba136c0518bd901922fe411b805b13f2317c61b853f0c2245b236dca131eca236c36d86ef12022f441d283b3077a479460c486590ca07da7b5c5d70b9a17641ce83bd08b60fb404e4c7f847a0ddc1b68101057a21940fc47358e6a179a5efc12918fe0ef45ef4f4b95e6391e46f89e68e6b00242e683730ba60de48a1861d047e1d7c39a4e458602026c631431387020c4a641c3a3000e218a180c5cd06e6174c1b6830098c717341b985d306da0bfc2b18026985314fc50d4b8d83aa073c22a80be966f17341b985d306da2cda04dc1cf03a20dcc1b6809a86030c042b3802696fb3fe411f49858b9a174c02d8b7c847b26141bc8373047608f40ea81d1011600245a0c05b1682186c2f38b410b9a174c3508b7d8aca27e25b2c43f07452d1e08f849501f12d062e685d30ace1cd259fc041042e0f924c2c07f06e60de411e898504752cde17e8b3e9633175c2e681cf03a60dfc1c0811d023e0aec2844b0f8f2a2002038c07116c92c1e0388b468fb701c43ed45ed80e217b23d0c0710f4123d603888f487f301c41fc48dd80e2237257ec07115f9152603885488a4f01c42934ab780e22d0255ac071156928760388a1c92d701c44b54aa780e22a9a557c071163122ae03888aa954301c4587490980e22422450c0711141293e0388a4e945701c4515490580e224121ffc07107fd14860388520951f01c47b54a8b80e244ca544c07120f5216e038885a8aeb01c42ba42ab80e20aaa2dec0710b79170603885c0950701c481b410780e2041a1fbc07107ed1e4e038879286bf01c41af441d80e2) (ReplayFast.packedGroup 6 0x272e27a818c8e3b1c740e0482b802e4292354cea905970a3c774410f859620ac354810e93871a0432540d5863e035417e49bf94760b324ddc4151d7126be25f801c93570e0434f82bb09fe049451084a0933b06c408f499782da0c8417f4987937a2b02485c6130886242c2064937841e084c0914931993e016464549218b560e5c23a83768fdf12743f784a0923f0e043508ff8840b0dfc102821f126222ca487c39708420dda459c3d5008921d61b782db1d0502c62d980b1038244247fe48658a96286a425c611164d1be61e78b5d0df11ff607b80f90516128c5d247f580aa10fc4ea401d803a12723e2c31d0245007600e8a608f3f00745694163803a058a262c01d098914a600e85288f1300745de474b803a1fd236dc01d1c85199600e8b628c83007443a4609803a24da2edc01d185d108e00e84228bb3007456a45d7803a2a5a2e9c01d0cc9130e00e84c28b9b007491342cf803a0b3a072c01d01c9091600e8244895f00744874353803a0d4a1ccc01d0731125e00e91e6891b007486d445b803a42121bdc01d21450de600e8fdc86ef0074816436d803a427211ec01d20f9075600e8f8883a7007452c41d1803a12ba0e7c01d1095063600e85da824700741bd410580aa001a081c0110ff9026e30b854b0245021604290b2812f07b41cb86470c0901fe02e81b9179101b61c880639ede2292013c6150a9a2812011c6151435007e1e587de803b07440ea801d00c6016c00f8088803b026c00e89bf03a2074c07c84a3000e220c011824706ed008e011809700c6026c00e8795104a074c0e880f70516073c036853f02de0b9c1438c7280470074031807f0136009c3a580071106008c0e981d101f20e4c25185cd0bb222cc269891e812f009c01181d303a203e41c983ac80ff174c01185d90866007404d8795104a025c173807f0c36009c1be89bf188e438c5218c68812f018c0e781d102d501fe011801d0136001c438840f031a14fc03f406986fa28da024c43f09c5008e0348c0f020600744df802318020124601806789be0d7a011c10300d2009c01185d70b9a176400f845b1386019c04b89d3137e270c1b6810503aa07444324103804e07540e9879f047a0ddc5fc801f1386026c00e89bf17b203241b68105020619046234377804e1d2c62a436d83aa074c4fa89ed0f8908f660780698db6018a033c1d113be08f403480671559063603181cf03a205b2036c06d0137248403181cf03a22912036c01d000e06340368883004e07440e9874b0c123202036c4d300c6009c4df81d103a61e2402d801f075e01b40828bf9092e270a036c0630f12007c02d81d5039e07440e9806d13d226a42468a0080db134c0bd843900c61e2400f805b03a6075400e89bf03a2042404d89a71356001c4388bf900da101a04dc5cd0bb2018c02e817b08be10e4013903900b6074c0ea879f06ee0de44cb822101362fe40e9802306ee07441b68987057a27ba4cbc5cd0bb2018c02e845f0ce207da4c3c01d00ce28e23c4cfd1004d12360328bf8857f21a4017418d831a018c00e81d5039e0744246878900ba261c581800710e2265c5c680bf0872267415f8b75081926765cd840c932f007464082bf18e51236024899d0919063602485cd0bae174c2b18063039e17640c68987091b29ec2518c55003a12323c4c059003e1e2248fc48f18a9201e1be82ee8a1b1a444034459887a0982094c54b0815018e59b80498e96009a00ec0270e9607440ea801d003e34b459b40218da2102200ec01d004e00840248013001a265c5ea40498042009c5fa800f132e2f3a010cbf90092009c3a589bf0046175c2e6800d17c611640318b37079204a45f0850b0042137c48f89da88b300345f18bdd137e008c2eb85cd06ee0db415e850d17d6138415489da80c7009c1cb874b08b1012601381d503a60f7c10f8048803b272c00e8bf9004e26fc01185d70b9a0ddc0ea81cf03a20db40e9874b135e0af42868062935f009c3a58b37001a04a44dd4063923e276c082918700c626ba094c1d303a203e425180f70516009c3a589bf0b9a17641538a1317c62f7414288251102091c247849117c2134c29f817b0252026c22f49bb804e1d2c1be89bb05de318a4edc1d503a22afc03189da923f26fc0ea81cf03a2074c08489f700c6247a4ddc02706fa0de41b681e914a100764e58a63003a009c81184a3072e26fc5098be50e96133c5f18bdd17d227445f5845994e6318a010c9bf0046175c2e6839d09be142c22c401d839e074c4dd801d0042282a539c69d004e0df42ec85d31ff210ca531cbf9004e07440e980f90726007c4e149d38e96142a4e5cc3f00262fe222cc1d5039e07444e58063153101fe205861718dd009e0138c4d00fe174c2ec842f13a610b45a08458948b012c0b64a418c1a177a51cc0a3080d27e630785de93db01b44d547c583aa07440e989f513da01a44d34027989a1f1400b80150022009c5fa8a13179d009e0ea81d1004d272626f89e08f8b27e420a805103a2074c3e2866c938727244e149f583a2074c4fa81d503a628e403289b0939307540e781d114822a4c03289c8948307540e781d100da01a44db49f983aa07440138bf892cf15444b349e589be0dca4f1c4e106e5270e0ea81cf03a22c0454380671385277e0ea81d113c62dfc0328ad693ab))) (q (ReplayFast.packedGroup 6 0x72c0e481cd079e00f40c689a70326164c5fb8415136102c603a8131023a140c27981cb0392073405883cf007a06344d38195032606245ce8218816304c4021827b075a02c4525814a8f97163c26841678f9600545fb885b189e0dfc38a816690b71f2c0088bd7122630f40e581c709be04343e8880d10be21ec47988e518b2312463247cb90b62f5c3e58c4f06fe2bbc5a2d1510f0d2bbe0e581cd038e1ea4406802f1fde042a489c91315de2f5a489c0170f96244c62747cb839607340e384df076e043401882950f95244e00b89130f0e24560258fe09227005c0e581cd038e1ea44068031021a0ecc1db84d31225239e0e481cd0096015402b8051181a30d45fb80d9030a022448a88e701152bbe00b885b80ea1bfc62c8c45000630d442d804b1fc2313c498cc8507fd216e498837f10b524c60e481cd0e2a2fdc468c41500dd216e62783b510b51ec626e8aef074e44f435590fc896b072c0e6801100621ec441741eb802200544688c1503d624c4645805b19a2332c65b854d0006242425a49e99ec2300225accd7195e3d8479a8c0083d730542ec801119a6234460a85d90012004400a8383000224c40f58cdb0d3e27a466783b518162d1c66a914319ad07ae00a88d1002224c40f581fd18321bc425a8ccf076a10fc8ed85f6896b23445a2805b002232dc60a8ccb002a24c460c85d9070612d426984fd195e307615488e3833a2bcc08987d511c507ae5a28c15002202540f58c1b8c2233520f5cb45182a23440088ccb03f207dc153834707b60a2c0f5807b1fca039260ccc190022336260ccb45182a0a8c2ed8f8d11a23eec03d8fd7046e088c2ec80111e6a33546698cd7082627f225ac05b1e12173c2e484b5119927a634f84fb075e27a47844c17985a09bc09148d191a2305600880171975304e12c924e98033f7c6004c0f8b46159a531ca63069a05aa601c3b513d930062ed8bed853a048a4c8c2a917d923460088015191600444688fe1199d23460088c01217e334c1da88d119b23eec15189dd1f1a176c11b81fd199633541ad8cd71e6a32bc7eb8185196e000c66884c10d362ce489348d18022300485f8cd3076a0e0c1ce83e9132232bc4688fb919a123ae37884e5055223aa4c8c6a519a6033c7ef8cdb0e22002c3788990980300446018c009817104c50a4c03846e33542ec8cd300160dfc7ef8ccf0c22104c07283b51f6e096464f4c01801600448f18cd306fe3f7c0f881ed199e0a7410383b502462d1c12d8cd697f30ed48614bf587d603ac240864e97e3016483a4bef8d420e047e348ef9d8e3b0c7118ecb11de3aca5f5c43f00aa277c804444790c23dec2234079842e01e25f4c2a919dd2f962d491089197013406488cb0f0d062e09181d503152f8e27d8be189422f7e24e817b20a216942c1841703192f7630985de8c830c743204add8b4a11d40c64a9d996e388c1de8e268eeb1dd42d385ad093527fe29b87128b1b181c56e860287bf0f2427d83ae87531f4441183a881d31c1434b8aed0b1a1b2a055c301091d01e60fb837d07be27fc0228481001602ac03c80e88c1f105454e456f8c1e279c47c856e97b340e482483c912412c5657f8b1521c51a3620b9022816702cc3464a598de2448c453417988aa29640bc86f697ab110c30a841509c52f4e30b855114092f4615a82b901c9045e0ad8116979f0eb40bd83c70a0606325e4c0fd05a61f0a5deca6b0b260df400581f100fa2ef25dfc95303e12ef6193819897730ebc63b811f026a0fba5d2d1bf1e112e8605e8a2101892e7692782b7069a04725bfc1311719215662088551fd91b1636280fd01f2256c5bf4b8d808e010424283e4895f04c424f849d01fa03e427c83270b120a9416d84ae8f871f0c07e4b7f864e0a921a1c16d068605c25bec7390d611fee3fd85f68fb31f641c84b63826203e407e818702b60a94169811c96bb18442098520968f10f489c8a4e968310f41ac4b3f8a0e0aec09081a10dd9270627989c0966f03740454a15887e2852596c4c122092cae7b78f7b0bdd2c9e88980f894af05ec82881d0809f013c006878e820f106408341bf86a206fa120ca5700ca090258cc715038106062c0831b03012c0e1b3837104bd03a613880e89603169422f4af9896e402256bc64b206a193a4e1cf9f14ba0b8c81290388eaf18643ab89c286ef0f2c7fa850306ed2b56295818c892f0cfc24b4ad38646048a2e2c38106fa171407f4abf8d36456a55dc27d0bfa48aa556c51f070a210254cc5f920012a5e02a8a1a95271c2c0c64a878b520702540c2e50a763f4a1a1c343038506fe2da81be94f7162c53bc47d031902162408084811b0164046832b011505fe2cf810902fd29ce7288ec7044a34da3a4cec51d8e19dc76444ad895a1d220d1c5ff03461c5c34b86ce94c70c741a0812294c3152c50241e18026185411284190cee0782356c8231f4223e414384910d5a1c8252cc45523862d2a528c1f703f207bc0f6879f868e1e7a522c609023928ee847867f031a13d452f4a398d22430a510c47b0f71284e00880151911213642690e2941744d44f34a019bfa379c1478e1493ef337c1da8ce093eb0bc466e496d92da337c67083b519c525b64b689ef877a0efc77d49ed8d220e8a4f4c5310939277e20789328897112c0c649db885240224e9c53f02e1) (q (ReplayFast.packedGroup 6 0x33ec34947678b4e1d9a3ffc31d1fc51d9e2e4902b0ece190488a8689042218123f0d05d0bbd072e0e5855d8aba063235bc43d207a411a338c5a30a22173c2b345ff8aae12ec24d441d8a9a10721a6c203236a141c15d80cf109204942ff834d0ce21ada3e8c2b9056a048a393cb7b21c5188e39386228f7f014c5a447bd88fe33ca3d6c6d5110222323d5c69f09411dc61db843d19051d8615180fe8e830ef44f646f980b2036447446df80a2105449946c3830a34b235bd1b50a0e26f49054695817e1ffc060466787021a7c8a146458f663dbc039839102ea3dd2285c22508320c52266c66703f506ae2e485cf0ac5032e13e869501961a4c0d584cd0a161adc8a1450b8d9e1a5c17280fc899b09f434a80cb0d260b8c38886df2285032e0d585e501961b3c28540cb81961334171827d0d2614cc38b8771031918f64a083371325142e0d080fc86eb002452342a58ece1dac38b83750d2506ae152850b0c7a06ac0fc463d8a1607e4171827d0c7a1d04349450b854a1b9488a42a590720ca416f86c30a161c642e790930c8a1be40f682a48df309f43498773024518f634a8759024516de34880d08a170b7c361871085cb14ec172871688d711ac2bb8aac89b7394c4228e5a896b164431e8760830326fc0c0449f8b961754285444b80a22812219c69f17c50e9e25f849a874312f4621437790c2293a16bc05513f5090630690f283af1bb41a28b16839b0c7473c826f0325072e250849f039313d425b818c832b099c120419392b6048a0adc69b135d054e811847d0865046e2f086cc81432904222906c80df0ebc4d683ac80731a844d7401d839600e40378bd70002073400e8c4b076e00c43d785df080212d2037c8e700730074625803718a60e040e681c700de2fdc01c8bd700ea3da4606843f0142136c42e86ff116a3162085c3811ed100e600e8c4b03960734008803881cf0edc0088b8707421034269853f071e128c24d4039876e00e2052c131023901be00e8c4b002a07240e688d0807321a4018401d807202945fb801d0026054a00ec10b014a2fdc00e8c0d009a402420781c9039a01ba00ec10b2012103c01b8c53003a1a8486f80e718da2f4c61a40a5814a015408d810b039a071c5ac8c0d0142136c42e90a90745046e21f80a4821700dc25f8c5281cf00dc629804f8702454201ccbd7006e314c25f803718a600e4269849d0d4231b40278bf7204640241d9840f0c2e3edc052cb591819013e0e581cd001a408c1d980310f5201443c34039a01200dc629840f00722fdc2149023003a31741d986a1074a31b443089f8807307240e6800d00a201ba01bc03918960df400580370236012c01b804f189e00e4625837d03d2303421f81cd038e02847e483a6813f185c4324037809e313c26e8c6709be309442481fd019e090c15d84d30072312c1be81cb039a071c507812500162f5c02580b5181a027c3de8295006e00bc1de800f18b2176461e404f8072312c0e581c7009e30940ad83cb078e2f5c07387ab0f5a136c3e8810d0216134c15380a48167227c37640a5839607340e3817b03f207ec21c82430166029460680bb163a26a20b3c4510895045e08b8ff482b700e46258155875e045e49083ac81cf072c0e683b3079200dc0ad8c58809f00e462581cb039a013c07390390242047c62c82a700ea2f5c08b83af07660f1c0bd85b3188a06340aa87ad006e056e0fe81ff14a230f20aac0391896208c142828b099603f208bc3c5075d039e02780391896045c073411b823630d208bc6f906ed039e02780391896055461a80e70a060df40e581c9039a002c08b815b098a059c4d340e786fa072c0e681c71352292c0f480e702cf0f14240839682ab134c08dc057023502c62c5818c809f02c461a813117ae00e4625837d0016012c02784d3023707240e3854d03ae27ca027c03918960df4005804b0392071c08d8bf70a9a05543f2804e8237012c0e481cd038e0164606854d02aa1f843df8bff014102c601c8c4b06fa071c0988bd70162046c5258bf703d230345ff88ca823700345258bf6816304c45eb81190072312c1be81cb039a2de400581f917ee012c0fe800d057d00e60588bd70022059c61281cb039a046c0c98c4f06fe0ebc0bd83b308720b5c632819500721eac26d886b0b6e30345a58c610c2a2ecc0f48c348b6f07340e391510141065621c8bd7039607340e381fd03f207dc4ee82b3056e090c0598c3d03fe31642f58195181a00c490380a4832b07240e681c7017609542eb89b7032a048a16bc0110396073425482d68327059c612811b01622f5c00881cb039a0edc0c984dd0062319c3d487af0576212442788b703fa16dc8b38c648b6f1a5c37686ef0e0a17dc62c42d7a42e00c210cc20d13b9046e0b38c250162134c0c98c4f06fe2f5c008811b0f522d1208dc1cb039a071c017803103fa0ecc0fc81f7075a0b5c08d89a9016711ec059419381622f5c00881cb039a0edc2db80308163059c61280750162128c2548c65029704c407e82a105362912058c167184a01d4507813109a602c4627848f10f621e47b28f6f029630f40c98d19008d064e10f900718b1052e0b38c2500ea283c26980b1189e452489e83f3141102c603a8167184a283c0b38c2500ea07e403a8131023a140c279837f0162052c46380428297) (ReplayFast.packedGroup 6 0x18921e1c1f903f607f412183c28ecf1384471403590d200d23a2c27b11d11cce0078cca8e3f003c0098c8c8dc70f1c48c41bda3a206f42d9817a820b041455343c387862e641ad46c983f6225c43b836b05791ade37884e1055228448294693884e0e52346cbad05e2463a332c28f1d95197e0ce8be88c8f18445d9463d942e3ffa317cabd0245183e2a689088c03170c75d45f99182197a2e1c6150a9116d6278833b100116865e881f88b3b18444574595801e33322c0c54b04f103ce0798297027a408a2bccc230c0115b614784f08acb0dfc34c91428a771b2c3678533222914b668d8d3305e23512095c62f02550bd62d282f5108a1614466452984aa1f4460b451f8576049228cc051082a2ad228ac29b14c913c60ff800f03c513a61b58a62804f015c01344cd9ef200aa256c4c71671127e30a86b6892f015c5e9448d80aa285223bc055181511a6028860e88cf00444aa43eb878e1a321f3c05512150f8630b8a6086c327bc4fb407f8b9601fa18dc61720c50ab615681f0838b0c6c0e2434b8c261c7a08bc3cb022d0cce02b8ade85b718442e1408191220202032c2db00c906ae0d58306819717ec0654319802e284a186c017071d0b5616a8496861311541d643078b0a2b7217ac53114f500de01b8c52803b007462742f38e0a1a5c364832915d90bae8d88429046e02544a58abb20160ab216fc2150e1a180a166c485007a2eba053c0a703ed0ab60f69009072e165432986510c322aea152c4df15050a4e24f866485030094088427f866a0c24140827f10620bca13fc281055909e63ae849284db08946cc42698a5612140c6423b9c22392c7a180031ea5050e05f8457028508c6278818c83bf0634294852f0f85074618e80f6839f36cc20a8d0a838f0c2419a8293050220a441b82f4838b0b342c09180837f388c26e8e24834f307c41f4195847a41da0c0c4e90f35050e227818c810f16b4568402b8d32186c01585e68107169c39b406584ea405a015cb4f00561a643a786c905be0e040418065010e050a0bfc5cf0baa10ba0aec3450245050e30d87370b4e15942e785d10b0a1c5c3258765019b09e43494087969e00ac0418325068a0bf2032c6990e9e2d3c36482df00560c940438279024639e45a7802b064a021c13c86990e9e1b2416f80cd0476018409183330bf21a1c34086470e162f341c0837f0c361884352871b0e6e425c2d381df14ce2dc403a856d0b1218f40328957132a26944d08999038e16843be846a80cb18f428c81431276071c0324143866e260c4be895d061a050c0bf40cd85462d3a043c6990e9e2d3c36482df00560df430d864b010e1e9c12280950c0a11f421783451729021e3a7861b0c961a64364870b179a020c1be802b169e0b7c04380cd030218141f0815d0ba610bc2e3858516a1057634c874f0d92186c3258b4f00561c2c192836b02ba08ea0c0c02b0e9e186c32586990d921c2c0c08b4e819b186c32580cd0c0a06060e7900302bb1dbc21140cd86fa0dfc23e83e6810f1d3c30d864b010e174c118842304d216943e240878e9e186c32583250476400c1b5826d0c0a0abc23b81d115862e52041cb4f00560c9434c874f0d920b7c30d80830c9603340fb8325039e079c04340cd869e1232043c00906d60d141a8823b010e05aa041c61b0e9e1a6413c81d502461cdc3b6876f0ed2156403a85d50d0e1c5a03aca930d2500ae34c874f0d922d3c16f861b0c421a9438d8f6d0c9a11fc88e800906fe0df41c081c50106069c0ef85b506a200ac39b8b95085e06342b280610a2a14ec29b8707027e26740af812114d202243428bf50246006c03a830700ca06044c989a3133e269449c88c50af616742338361019901964a2894f128e25044a1877d0af21d142ce8467225900ae0418f6d223a0e041a885b50c361d3c32681df0d321b2423f837f038a0df40048b4f05be1884352871b063a1ccc09186890d0a09f4139827f10722dc406087070382063409f815d0ada01940158949128a24f44a789410916147c18c84ac80570bac4c9899f12de2594494846900560652032c969134a248c0328946834f020c88e80090c361d3c32686990d922d3c16f81df037e069c15281d504e642da152c0830d321d3c3648f6d0c36193423f8b95037e1cdc0af85b510b5020e34c874f0d92186c326911d06fe0e040e28b4f05be0a94041834b0dca0af2152c125023e14ec16f834b0dca2a6488a87670d021dea0e2c52d0dc6299a041cb4f0d321d3c36482df1eda186c326911d038a020c1524271801209c2041c47f06fa161421783810012077c2d38733017e1594041816a854b002481581df04e30c741a280c5017e09c409141c59eda186c3a7864d08fe1a6436482a5038a2f34340870b16a216140c641c59eda186c3a7864d08fe071413e84cd0d25071634c874f0d923db430d864d08fe44741bf837d10720fac0e248398a6e0f921f5c045008e031c29d8422838b44741c0837d1eda186c3a7864d08fe1a643648a8107d607142c2842f0d8615920e2d11d1eda186c3a7864d08fe1a643648b4f05be40ac18e8345024603e434281c5030a20e2152cf6d0c361d3c326847f0d321b24152861b0e9e193434c86c90bf607e23e2d02b0ede1f12032c065066d0a962e482a490b7063429d80f8908b16142d285649073)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38b47158e1f051e30d42ef83db116224846c04c378d42247c30a8c36988f385c7128e21123e2fbc6238699186d1d6e82b86190d0241ac79a84fd024628443ad864a98b70aa404e4c59831a0f3455a4c55881e30648044c4f949a128c6274c53887a300a628c43d013d275e4eb853f1f79313e804840f0852112c68d4c4d913a229a625cc490ad902ce15380b298931e644574c478c2a184472448739c462a7421e8872988b028c2064c439c5238ac6be843d16b225cc68d4bc5978a3762620c43d0a192f167188e23178a38aa61fc7ed0f2525464cc8e248cd71c1434b866b12a130f630b879297a338c42a58bd08cd71a5c897866b236925468da850712a130de7148c35915221ac4528f6f002e0e045a78c349183001c4604c358bde346c7b487ec985f10cc7124c27800e215a5a4cb1d0bbe2d247144c25876a2d1a611c6151c55308659c84a3095200ac7164c1f89a614fc1d34c1989462932607c37d099e4024207915107c130361e58bd298170f84819852697ff04c459342f585ea3dfa5fbc37d228527b625e826b074227b46074bf5876641fa5f5c4dd0cd12fa601c8e2486db26b41b64ab9957209aa5f1c37d1ff10e7e30b85df1ef6279c7d088a51ede152c20982db22d60e7c8944bcd8c2e2f325efd231055d2f4e5e983ae97af10540288a9097a7134c8944bd1955e38b25e6c4dd0b012a6e5c28a9b10890126209804897331a6c5a74b95876e1f6a5bdc3b30fc12dc630b8e3096ab13f45194b4f882a112c877835496930dfc8a88aa2968b12a459cc01707ed2c9625483f6956b2ad41d743f787f20fdc336840313b12c763088e28910f184420988868b6316c41574b19899e00aa311c1650b5f128c01544c3848a477c0f844b585d618648144395824207f42d742f3801604c45078059173a04742828b188423177c43087050d2e1bb42698a09074a128c1d98bcd05e60e5431184b480eb1c1481c8075150a0c142808211069e130c1794a5d876605524d1c4dd134519a62148fca80eb412481c85ab079207dc52e860704e633d4334847900ea130c2128394869f1f44091834f03f52c5e457913f0f32128c28d828b15d92c5610b83d517092c4e892822310892bbe0fb81f904860a9c2318c0515f92b7e26e8c40905b2e14416814495bb128c2f6421f86fa04c400584cf20122dac07e8327033108168ff90c2818f13741de91ff1ff502b610f8925040a42c445980ad018d2b561b78fd68b231644217406d883601b2398c3b71271179e34f8381238e1eac2f385a70e6244422bec3a720fe31dc5aa85a907b100b6007828f0552139482989910cfa207c016857c95a70edc18644af897e12ba568c5890acd2b263488c40957313ec27a84eb097a27b44d6818c94671a6c5ef8a32956b298c1d64aad89fa2f7c8ba46e78c26118c37388ae817702ec0e04aab894614fc53d4a9985761bfa549c555145d18a60c681670c510f76221835887b30f741ec4513881e0ecc2894a8789a609aa540cc0506e502c623a80b08333164c03e819881c30384107804094f713f424d4a77877a0efc6a640298052110c21f8f4c94eb168c56a4a67887a1b7a4cbc99702e5298e27585d694c341a407e471d887e35f2374c71d023d191614586448b6316c43744a47869205a45434a459d522c947144a178b622d4250ac0131319284e81c904909a610e44ea44b7879e06321d5c5070249074e25e826b03a60e520e5c2f1050d072625b81c9032a072c3f783aa8abb0ebc1c9ca1108fa0e4c1e3855d09350bd627e817b09fa0ebc1c982f5093528462c2858b093527e615386fe92b32564751423f864a08fa1f2c47d07c925664ac8e2293ef2c4c56449ef897e413a224d0090b2611224f6c69b1592161c1d049bf88420e5a349c4b70d2526de25b8e189363426c0c649ad878a0e5423a904a8463140411843d987b206324d4c3c9210d269e350855521051a1e3439026934b1a6c8a149a39412405451c44f98d42063411e84f9094126863088792918321c4460499f9482111489c49998d3e26ba1e8d05107a20eba374c6e9245d112607f844901f1265600a8011190d264e25183a8922336545448e248bfb17f44884983802e2ae237ecec10dfa38824bec063071925be46d913a92cb2594009800d197d2596692800f191d257e00b80111985112616e844884db340c1368d8292bb0eb40bd850314ed0f461e8818c92af081c104812292ab081c10485db053e048a44ac89507920c22046c0d90119060e0c182d913fe0eba4a7ca59215a3d2a4a4c4130c6d251e34c87530d95240626e8900847708ec7904945876a28e2238c4a908e22db24a1c6d5110242bc1864941863e048a49ec617115d24ee25484e1015524e62548e8c925307fc4af492380ae185c53c492180aa1e5248cc055087e320a489c0fd01ee105c3e541a183421c641718b8c9217134c55f48f389de2dfa473c2bb141d238e555923102f516ee25f8bea8227137c08942c78b762dfa158c6b3066a0b1c15848d180aa232e21f88c7876e320a462c48b080d230642b85ee916b10841ca489f844a34fa434c4e114e90d061a08ad290cb0b8401d8fd290b70174062474586d61d12422c619234116662cc856c907324dc0fb483180b6452a414c6f11c8e1b623e2c7550c991e6e21e8afe8efb0b9c58a4625878e) (ReplayFast.packedGroup 6 0xecc86b49cd860212424dac017002634d24aec051002631124a8c223081e27f2487c28f1fcd22d61d9919c914318546204893877a2d1a37cc6150df11b661f28090821f043c36c421194a6084455f4873898200aa38ec4dd18e51be621e85df1436218485345818d2220ba2aac0511a351406007898c89ef152c44944ed801e01c224fc22103e90f6602a843f06a10eae02a8bd0837f13741af402d85520f6a002c3ab16e2385c0df802d000a376471883d91c46254426f858087b338c45b886e3185e152c1ec849f14e2225484d818d0fda2a04009800f1a3632dc21384c51785127e713854b1c56177c4408c0d17a632dc1d98c4f03fe0d6c71443d9942640e41e480510a02243c68d43ab9c2e06fc01680051c3e2c5c34e8be3163a37641d58e2307b214342ef8b490e3a10f44308013185a38ac3f98d1b04ba1be454e43d980f232dc0078b4887570eac02887ed0e8e346a1d5c69d17c62f647138e290756045c65b43ab801e16d4450828f1c56416c7164351899e455c80483b3081e287a11ec69d097e12747de84f709da155411e83d911690846269853f093d06fe01685e7000a0df471281bf1c6208448a8809e842302ec711871d087a416471541bf9c2e21240fe82bb06fa1a745f18b1d1c5206fc457879914da0bcc68d41bf8d3a02ec5f18e29163a385c42481fd196e06fc71388730eca38aa0dfc69d0176388c0078e1f05763f3c5848211051e38b205dc0cf057646d41d583510b6602ea016ce2f037e25740168e311c3e376427082a913991fee1548ab0805b25740df8b71000a385c7128e1f1bb20aa43fd8e2309ca00b46328b7b210d00b603c8cb7005a056c71647fb8552385c5b889a9154638b20dfce2f0ff625740df89b512ba1fec5b880051c4a388c2ef8f7b135e3f4425f85e1009640242dd9023081e35f45028933102e14fc21c8e2b074e097484586c4936b25743fd81bf13d906668ab84cf1fa2087c804847d07da173c09a89b5164e06440cc4a5d801e27de26e837293db25740028e251c3e1a6c13584bd210e27b41d084d307ae29d42c38c3113ee43b23fdce2f12ba001452e87fb12ba00146078e308ff700145c387fb17892fa66148a7a8ff7389427e87df003e40e43fd4bc5800a0bd470d41bf89122dc40df85811c612e8e83785de94bb385c08b8b711c5a32dc5ec8e2703fe297452c4b879c4a26a64d48ab892bb001458b895d1c5e2e1c70f8e17174638b41478b1d1c46177c1ed88611ef60a9c48081fb1afa09746214ba38912416c8ab8e2b076606fc7118e29208a21845204b8786fa447470b8ba31c46387c7168b871c4e0a3c35b8dd9157a04c43e1894d894625346044ba386fa447403c8b87891206fc7118e1f1c5a32dc147800f06be268c6be8fd11846012c6238efe92bb38bc5e28b171c3e00145c38b1d16ee25746ec84e10552133c1e083db0dde0a2c08d495da0b62c741be8bd922ae133c00583c720122e8c02588a9081e1d444358021087225725e8c00f0f252f165908b879c2e001408b8bd902aa1fee1d98e1f1c5a32dc713856d8de215b40ff87fa96932c741ff8e22962f2fa40024aa3851e0f6a546c4d317c129566328e2e91d31a84556475380261e4a1cfc7950c7100160028e2082bb001c43187831ede0ed45c38792800b2a8c70b8753186a00145a48a8d073e38c2002caa316e230d470b80170ea605740028c3e8e8b152c6224005802e30b40028eff20b209745d382a7056a07f463d804b00a223a43a28d1b1c3e036409185d30cfa0884422828b14aa3f5a002cb71073a31ec7188bc51c56152c424852717a210f400281fd070a2c5c6124aa39c2e1d4c0ae8c350eca30845518b1d002e0ffc6ec4b49963a29e2551cc210576309458e86ff14f22a345ca8cb68ea730d43a98e23122a33ea3a9ce170ea62d247114753986a385c6718e2282bb30d45518e171c4205743a98e2e912701546224753802e13745e68e3b16e217b41ff8ac91612128c6ed8cb90516224a0aecc2102ba38ba386c05513410fc612a905482bb2c7400b84dd0bbe21844408d190bda23d424984a30a7e0ce47158e1f1c5a05747134339876a14841f8919c82bb1a6400b905716120a2c36686cf0e1a1d4c0ae83389a3313743d04aa39c2e388c5518e2098c30154540ca81188910ae2158c6099eb0a3c007833b0c712b3610b91f907aa249467a860485af104c16b45fd86122b342fe8ba699e710544fd4aa3954630d467987ed19f72dc42ef8881180a38c2679c37f22a22dc42ef8881152210546798c05813e30148944cf38e8e347a677c41312052a8e61a837f19c6454458e85df154638a2671cb211c3e2aa471648478eaa3d8c0a2864d076607f41118846986b30d471249858c222612644c28f1611320602a8466986b30d47104c259c4e30947154c7f8f2a209261acc350702385c8a88c7b96e229e263cc9e12102311263ac3b5002e29e464183f30f09179e27f85e698e71a4482343dd80aa0f72584c9e7115e208c584490b921638fa373c28f0dcd31be1538ab098db015453c4c69851e248431c4c67851e316a632ce271e9638b2141c801104a0a0c28d4c63851e0aa402a809c98c3059c4ae4c47854e02724b8c21712e130de34d912e986b385c6238e21186e30d262fc0551181317649085de986b247c58e80170d42)) (q (ReplayFast.packedGroup 6 0x35dc7038e0b088630e423146f78c2e1a6c1ce83810e4e015437b878b0f063efc221886b1ede17bc7a9871518491bde30b8055122e31122fdc5fb0dcf3a4c6e78f5b1e7601545b845fb8bf61bdc3978e070dce3822397c6170e4e0154490878b0c7221ac14784090e2a3ce420a8d628def1bdc6bb84431c0d1bde37b87279b9a3eb46e446f7888624847ac86a9851e18e22fdcde11d223eb47474469886612e434d8be085af24845ee428381320b5c27e817b075e28cc21c83b31dca395475b8ee10c2e11a469d8ea71caa0a3c870800505e209847bd828285af02641c085fb134a365c75b884b05ae3b722fdc43309723a9a2f0c2f1145a098225ccd971caa37c47718c631dc102665ec809909720012291c6170aa21c9a25cc057097213f40bd84390a46397c30b85878aa23112291c4fd075e0ecc0bd843920a2148c51d875b097629ec29f884b00ae286a291c439160229ec25185231de63b0430a913e8a4709844338f6f061a3a848838eba8973015c04c867f0b0e12e434f869b1f5e148c6cf8d8f1ae6319c6ce452380ae148c23c85e11f963d8c0a283b303fa28ac490840f10022c4a291c5230c2e3f1a2c3ce4d158a397c6c189671bb9148e02b85231f8e134c2a88c4302f512e602b843317c2134c25c8da11b3e36446c78d7305520bc457e90e31b36209423c89b3193d12e65f084d308661cfc02b80990702148c23c8a3b2286212c2f08c37145e12e429f8587140e30cc36782a10246096c0fb81fb0bf6310c37b45e180ae3f2c2f08cdd1d6233d477b45e180ae08945448967158e2912291c057162a3f0c7e340998cfe02647d48479211e28ec2e38fb0844b37a46578cf51bed02661c080991cb2393c72f8d830c26110c02a8933082a1c54690409988660e0404c8d9b1b42367c6c88627127a2bbc3cc81fd0e2a078c6818b990a4502661c08fc509fa2ab40bd83af20a228cc2f0824d08be2c041d981b514f63ed408f871509460adc0788b5302de026417f8b03063e07dc32881fd044a3bcc76083dd1dd90896112830d0e5e458436a86a917ba227a112cebd1a6a3ae411281069f8b01542198b151f8e185c7e2869b14f23f2e7508ccd1f9333d475e4fc780aa3bcc5b88ec09f8b2f84269805508663f0e30b8a791d423afc6f58ccd05521b7419d88e09f83382c5508dcd15fa3722705ce0715fa382a61ec05518793efe6d884431e6d3ea627e8fa902f50e4e27e83931efd3ede27e905108be17240da85771e113ec67d5818c9f5f1c4c848910c9f5b0aa457e4fab831246922abc557145d3ea627e867f0bfe059a25ed039209212f427a89ad08bd2c5639f86ff213247e223ccb151599074e81c904909ea093421a845f08f2074c4e14fa7882a0c52395c5cb0e5509e626982789f4b015c2a68c4481bf037c05e4fa380a21e4a7cfced700563b4a7ceca4f1da93e5e7b48d32825b10540964f3d8a9a119221dc35d087527663088f3c8b5f27642d78e4a9ac33da469d4d5f80963f42612cd571abe30946b04f9583d200127c9c4dd04f13e464cd80049f17005c6f54f898a9a008a7c3c6d10f253e0e30a8eba98b313d462c4f7780a23452200cf770cd90fee20083fb11093df61bf81e89ef301740c28a3494c306c40988a6101493dde25184a903893dd602e855f037205b27b5cd390e8e3b0a31ac0d90c6a460a22dca9308b62ad27a9c00710e2105458f90ef0cd93d363688a789e9700ac3b28f4095eb128c57a4e8d9d66153402b8b071d8d392e7648eef0e8e48d420a8d3e9c93128c0e240d5899a03546914e47800e263a3aec4dd0eba27ca722cf691a29390e20a92349c7f12a41554645844a106c3224e259d7e2d646a14e1b86ba3672462c8c51a69384652589b49c1b00e46df4dfd880610047d943d780b610a48d8818507ae46a26f3cd931b2a0dec6b94ddb80563662462d0e11d6922fe8af90b514dd16e60cd85b88c6f10fc02a83f7000e24641af8871070a23120e2cecb00563b1a039c7830f66001c45f86110832089431b8a8f00e60a3c0e24d81802634ca68fc7151a0533ee02a89a11d51338e212818c9973186c015874f16a6192a63dcc651e45021e043902a98e701545cd879298cb1a444804c4f8da23172623c54d00ae008e21e8022988710e46224c3f88861854271468b876e003c00381ad10ae134c8748ad287bf10f430a8c7886db33344608cd48393247c3508fcf07be0f2430e836d097a12cc4e181c90d1641948244c3587020bba420c4bf06d915de27e8c7688d7005c6c8446598aa281221dca051436229c526846508763d942bb846b074a13544204c318c2a24ca617c0171d41111e22385de985318747e740498c220122482c54d120922ce4d08ed281c724942bf88b30b56038c22f4c2586fe450a610c0570f25306660c802a961f2c3c5364c0f80be002a606c69d17c52f161d980328aeb10642ba4bc38c2a1e4a5c3c0f70f9603f22bac6110ae91916322878296f7000c7064b718c2a29e2066c5cb01992d2600a87928d1f1a3c3c1460d9bd63ae475d860d0a191ed626f87b48b2b005c2ca4b478c1a34fa53aca751a812c5e0098c8a9547004c68140a189ba34fc0508d3c953b12a460446458c8a2a3a279c4a3095200ac6ce413789e604dc3744a75805634f250fc013001e322a509d11d1d9527f60098d3693db) (q (ReplayFast.packedGroup 6 0xf2e2e680990d260f2c48b855d1d363a7c0e984bd1d263a744848c1f0dd5157604c855d0e3e3a6487089090aa2001238fc0011459157604c855d1a5e00344f78cc68abb026400082a9145600144f786871efe157427584f5031a10d482543cb8132173434983cb022e02640078cdc87970264009800f0002185c38f8a2d145e0f2c8708005033a0bc42a88b970f2128be04c800f19b528b61548a2b21c2001238fca3314751a4e34989171cbe000435f90e1000a0674178855114561e4415484431d311a4e00b871f0d263d2238fc0170002185c38f90e1000a0674178855114561e4415484431e891c7e00b80131aa61a4e1548a2e8b9b026451685cd1c9a003c38f86931efe2de42078005092e339a38fc1170e3d173651685cd1cbe026472e80011465173604c8a2d001e004c2e68a4519ba1a4e1e58625075a1a4c0b34a45822e32622e6c0990026003c51680010c2e28cc51d90e1000a0c0c0de819d05e215443c88b230872098c2e68af8947727bc64b4a33855228ac1418004945f00047608e11000a28ae0ce82f1145528b604c8001145a28c47818e610c2e004c6a390e1000a1bf40ce8551205e22a2516ca2d1d7e026451790e10d7d28be1548005060606f437e819d11c62c42516c099002e000435f8e5f1cba43841548005033a2b14515c55111910e3e031838e940f086c07f49cb883224ca4e1c681138526b61118fa6843707bc10d81f0934b185c76049658e2a21d24a7c6150c2e3bca496c6171df1249e30886171d2d12f625e8ab8922f185430b8e9a8ad715ac2ef48e18c2e397a46ac617180d072620981c89183184430b8f1e90eb014402a8d0290cf048c12b8838904301546c847c1881e125a3a6cdbd0b663cd40e043d3822e18941e9411b8d36155c2608f8d023512e65f681f082370a8c410811a87a73f7c25f8f7f1fa62ef407c43c183f607dc15381fd129d0a0e08b8282859717fc0bd83af07a6059a141c4bf1efe1a1c5cf89ad1396157204cc4330506026416584b90782369c1bf86a11ff236a443a8da314a205545f781fd07660d6c6d543c189721d341e08ab90f810f0625c874d0c220f045f7887510ce29440aa81fd07660d6c6cd486791d223542698db91aea1bac6db43c189721d3430886a111d212246e68d771b960aa41ed88a51ede0f047068db0878318445f084d307821aac852474d86fe1a847fc8d9889732fbc1bf86a11ff2313a165c283013212e43a682cb15722c846cc87c190ea36423b8c9b30bbd1d361658b2117de313a165c2cb1b1e0b2c5f78c7285970b2c3a6475b8c2218546e8474d91d22fbc46a84d30e9a35e430a88668e9b1d6c30a8dd31b161d346ea475b9b3a1bac6448d8c85971a845f782cb17c6313a165cbef0d4244bc02a88e90c16186c3ad82cb0ee11d6e30d860b11aa134c02a86a106fe24843ad8825000a1c544d087c11ea639d47a090531e7d1f066b48d2b20a6359a3adc92115420a9c15481fb04861f04221875a89730a0c04c84b91b2e2ae459086a11d6e01544608edc897302647538099050623a425c48d58d422f82141c4330506368430b85df122a1e5243ac37f22a22612433cd71191235ea3b8cde31912383a141c86710ea2484470809905061dc455c8b550d363afc6f5892d17c11dc63b88c3d124222dc7608a5102aa07f41d98ef721ae3be23b8c92111aa1dc2141c87501320a0c02a89a115ee3b7477280550f060a5449088251d6e249c6698a5102aa03240fe8bc490eb026443a891700aa25943ef879292cb248402a8965000e215c45b89a515ee1e4c30b8ef91dee33741df833321ae10540fe80951a89269642585de92cb0154490882512ca261476e496592ca25de30b8ee492cb27ec20a8ee5124f34ec4a590e10516072c713487590ea245e49088d58d36177c462c60b225d21d63b8886798ba1f7e30b8eb08ee32484412880100aa1e4c30b8ef70ee218c472f4771851e397a3adce990d523d7a1bdc5df0daa1f7c11583b308720e3c5558a1a839347c41c640998bb20262056c37f015a002a04cc1c901310db62858d32859726146f541c9859607241b6837b1d421a84460437b80aa363a1b6c2cb123e3aa2165c2cb123e07241bd839d1be61a842448de718be37aa165c91f03920b2c3508e571b06317c72742cb85960dec0e4891f159a0db4002861118410db62b090e509ea0db4025805100aa0d0c0c28d0286db1a84244878b11820db43db8d910a162312165c91f159a0dfc3ad80050866015c165817d0c163082165c2cb18b633f467a8f5c8eb7366466a805519ea2cb477446878b9e3eaa09bc5c9026d0bce15d82f280db005403643cd879a1a1a397c05b12ed09fe160827e89d30da42744727869a2cfa387c2e110e91bde00a8ae48dcf3ebc38746bf936a23522aac0570aa917ee1c089a486330c644b2455787021afa27dc61b1a450cce00889268527125414942e38c2e0cca0a7c011029d068e17181a288d300443b843e780ae31121c9c69b0aae2f8416bc4eb18b10a0e04c828305ae0bd627e83af07260bd216bcea7157210cc25c428385ae0a0c04c84fd02f641447db8dbd17710b5e141809907ce3c6c6d382d71e290f9e23484d309f61b9c2fd80050aa23f0415381fb04861bdc6bb83e71c0d1bde17889670e4d17ee23484fb0dce134c1c085fb0dee) (ReplayFast.packedGroup 6 0x12ec2c68be8803f007c20b804302de13f40bd86250bae28447bf441782de13f4021817b075e3c2422985cf082e14e44ce88cc803f05bc27e817b008627042eb8439003e1d1c2c686e71696253c50d853f0e591cfe30a89d88dcf23a40b746958832112a0b7c43302dd19fe0288d428b372c143c7458d80a234d20c7c18f02e114b65908d408a47185c6a244f58e8e2ec225bc0150a45116e02889fa88ab01446924393882a25f2141ccaf1bd61f6c6f94263947a2cac2ef41bd92de213a0c9c0151ea505f64148eac82df05bc0c983cf02f9064e0218eff17de238a0bec16f0086189408b856105061d1c86f819282df010c0b7817d08aa2f9c2fe417d82fa3aac0be8df502de05f40de86950cfe1b9c4b88ebb03d638ac7778cd700ae26cc35485d91cb106f60b7817d1d763bc41c98e2b00ae06f477982f121c620947bd89b304c2166c66b41bd88b6010a0b7c0430cf605f47558695008619ec0be8df5008619ec0be81bd1c563bcc778894f02dd06f60de86a1008619ec1bf8ef11dbe3bbc7fc86d1151a1baa0decb210d42010c33d8e2b1d763b9c02b898517c22a4c25b81ea82fb19540de83cf037a010c4cd817d04c606f2275c2bd036e05ca0dec1bd09d50f0e3a38bd71a650e4e1c98042837b010c86f81bc86b73bdc80c8e5e837b06f470f835b037a00140be85d91c4e38bc0028af70c2a0aa41e181eb0ff60f6c145894b0aaa33cc29643c385521bf4426882912150d6e0de817d165e163427a8e3b1c7238d471b8aef13ce0f0c0fe88df054e0d6c85686dc8b1b05f40de86550e7e001430f820d241e155c2c644f582fa2cbc0de8e2f00860dfc3fd86fd1ed214b42aa83e682fb05f4275c1bd0d2a376225bc4f509d6010c25b8ab48b1b060c2c6417d837a010c0be90df1c3d05f60de817d1c5e1a5686f804282fb05f435088c482fb195435081bd00860dfc34a8e7d1ff205f4106867f0b1a116c373417d86fe0aa40be86a106fe010c0f48a8d14a91a560218269a1be00120dec269037a18546f48dfb05e21544505426990821a840de80431bd6015c1bf8ff906fe37cc4c280151c89098e0218625022e0a0c1318561032506f632a81bd079e0a0c13443cf808618944d486e707922a1455a8579084a2be2134c1bd04d204fc08b80430d921bcc12a82590246256c312856104c63a0a134c841037b09a430a8043037a3be475f85510d2a2c7c46e8870837b06f41348615079e015c57b81eb0f251e9e6a283e7802a33ca0dec2690c2a010c0de8ef91d7e39742a8801707ce10e41d683b30a461a563a38d428a4710547b88b1e837b09a429180571d6206f4726452384d2185434a869b0a451a5615487fb07b62b14178828f1ded148e021874704d218542914693882a125a291c3cf027e1fec5628b4f0a590f3e09f86fd1d82148c75042d79c9e333419d869284d31a8409f865500860dfc4d3874717c2298c55a84d309d613d416b8269031a1a541e7804b0ac22c9c2608ff90da21e4c0f58a2f0131064e36486f304aa09640c98e828e5b12ec53d456197823f4a043d0e50ac2021a2c8c5910c9905f6350817d1f7627742608a530e5a1e9a4b0c4a321191f4e63f8288838727fc30141bd8c2629e4750416f85e21fea08dc3c5137d043613d808e81e33cec00b8e92813327bc4ef4043886606f4420811b15ee046c0de9153134e1a8404c8be111d213ac27a818d079e0eb423d8043008a2584093820f038603c4002810d1b22005c6c1410d97c2134c0b78deb033a04343e98693949e3aea0b7c0171bba005c0ce810d0faa2a9c72c40f1a20a15840ea80f102dd070e0e191ed06ce182208dc1bd11d21a4c7508693145a06f4350837f0bb22f8408d8ff909a637ac5178a338c223ae2517ceb71d7a1bac75f474d97de335a2bbcd510dd6353a17acd4f0597003467441bd886606f416582f515ee0b2c1bf81bd001613f42ec83af1e12105c29c91bf14f6291c08f43cb879612f2165ca2f037a13f40bd82cb14961d342bb42cb89fa15fc00f837f0016017c1658fb6945f06f417a8a2d945a02620e9c1d3002e004465e4a2d982a0e9e666800f1c9d074e730800f19bd06f60e9828303a62bdc0de83a6932b2654682800d19410e9e04c81eb1b21074e0e98117037a360c0de846b0131074e0de809903a60f4c870862504c73dfc8d3842104c6063427a83a687a707ac6c3800f1941074e0e9800f0026321a0e9cc9d001a34020dec1d315ee06f40e98283013207ac6f541bd83a62bdc1e981d3013206f4673801105063c0a4f7c011002a32320dec3d303a627bc141809903d6438471981bd033a15448d383030dfa098c59149ef813207ac14189df99be00346a3471f88c612f22e6c5cd19da005464b45cd801a00446a944bd9916005466643d383a612f4141c28307a512f60e984bd15ee02640f58ec0897b074c57b8099097a17340f58cec8b9b026400680111aa6469c87081bd1c82098c18186fd033a2aca25ec09900020aa451584bd0b991a4e0f580988b9b02642aec1eb199912f604c8011097a438471044bd8132118e00883cb801a34d20e9c09903a637747c589a9022e000411241d38b9a02641e58bb70aba1a4c7348e6f1cda074c22184bd1cce118c735824307811a4e04c83cb0b9a15740078001022e2edc672844313be3dfa2aecc2f1c99)))) (q (q (ReplayFast.packedGroup 6 0x1c6c54a842b0c1618548978b0b0d323bd46a08ee9082a10cc6fb89c1157a04c45b18f3509a2162c2c783cd10cd10ce00b84e10552316c4478ae313e110ae00b8cf30a5a005c54a8cf31a790c26115803f15ee00141848af71c9e0dfc38a8fe103d2012c6c889b51242293c75d82ef134a3b041eac54b15010c26184822a87272af40988f3510ce0d960c382a101ed0c26071803f15ee00145258e4f15ee0c24305912f1d7e269475b89b50d323af414786b70c8637ac46c8abd082e3f9a184cf7d06c908ae01f8af7000a047c1158393003e0dfc305861714863b6a115caf702de047c57b803f000a0e4c1158a2507a908ae01f800506fe007c38a8309082a08ac59d80431642007c76c837f0e2a260c7f08ed7051e190c62d88571bde45241f3c4a316c50f5600f8b748727007c57b837f0e2a260c7be8392879b254c07b439f80a233ca1c9c37f003e1c54115801f19e634e21c6c18901fd0dee02883e686cb21d43a98d348613007c69c422b80aa014468340e389ea038a0dec4a91c8d065e147839e8173110c618403f822e00fa056c0590b0a162451a403f807e0dfc05c81bd015a065c1848b4b0766134c4f9887b10f23dbc11587470a920c042918d6116e60bbc6a0896f1a850c0600a9224845727cc43d80ad06fe15244d28eb716e60bbc75e896f1d7d065e05c854d007e0e740cb87470a921854368894f1a7e005420a85ae837b00fc51280b9007e065c3a3854d073a1afc2a486150da2253c5908e4a832f180405cc03f003e0dfc1ce80b9032e02b4115830916960ecc269811f06022cec7b58ed10282159400a84151db23b5c0de838c86030c241d9801f073a3dac00a8392845700fc08f801f16ea015c1f3822a832f00fc5128196849b154476d4197807e047c00f8b75032d02e601f80b9023e007c3a3804306120ecc02b824d0826007c1ce85df0daa0e3400a8f6a849b2d246ae40b9807e047c00f80b900ae3b4c20985df06b21b5421c822b002a41c41c6422b803e0e747b5419780ae1d1c4c1879282b3184475441378c2a184478e40b98c2a18447a8403f95ee00fa021c6111da500fe021803f01721f7c2a440b9803e3a9201fc0430172065c09b854d00ae397c30b82f106ca2eb43f4882702b20a240cd82a703f200fc08e8300826f02dc0018549109637ec09f8137157a182c554837f129e2ca479a88670eb2303c2e9842b0ca1065e0b78923032d038e00f857f07aa249423c883d0dfe085c8fc811901c624aa0cbc01f1db502e6021811f134a152205bc6170a91010e02191790172065c05b8043138a08ac28391b5049a295a180c0031bb908ae2a684fd000637943078d70832f02dc021837f01720bbc00b81970456170c6d5422b86fe170c54482ab158e12a478e911d1e41065e09f80bb0b86000c6fa40b9808602dc1bf82ef0172170c6da40b98c1e3aea05bc16f00860dfc177811f003e005c09f8911154e3b52021c043016e15fc2818479124a15fc22f8acd06fe44741e640b7808608ac05c8197027e02dc09b8abd1e6a219c30e854d003e28741bd8e5b1cae10cc1808d2086f70dfc34c91431cad065e05c8043157a3cd4433822b016e187409f8137003e28740cb837b0a9a3aa47568433060234ca1bdcabd1e6a219c30e8aa9157a04dc00f837f06f63ba20cbc13706fe1a648a1876b0c523aa455e8f3510ce0dfc6078017032e12ec4a184a316d512ee31c828b153d02e61158043016e02e425d44fd9cd224246c244bb8a92114e30a8e588867005472140b981722e6c2a440b995520dfc2a486151dde447436840b79d42393c05b8abd0a9a2dcc75e828f1d7e10cc75b40b7803e02e42a68abd016e152430a8f431e8a3cdc1478433a356105e25183cf82621f0a05bc0b70a9108ae00f822b1d4908ee5ce80e1024508ae00f8e530086047c115823b157a3cd44338057152a187409f801f026e0dfc769837b8016017c180c75502621f0c8db84d10b06162c18e89530e6d08ee11d8017003e2dd4644423b803e3b5a115c01f1ca6007c02b8b21152a3b4a021c01f107a010c5b9822b04760c045188de90a9a015c71f89e31e4d0c060018ddd155237da11dc22b16e6007c752801f1bde007c02b8e53003e005c11d8f5718d2371211dcc671dad08ae5b98ea1023e37ac2a6822b047639ec7398d8709c2307211dceb70d6e3afa115cdb70cbe3d1a08fc01f1d69010e021801f00ae047c115823b06f63c8473488ed002e0c021bdc54d0c2a009c4578a4d071216f211dc0571e222dc4732422b823e007c09f822b0a9a000c2e1823b1c26379470384a9051e46aa115c057027e007c1158e89047638147aa801718cd08ae02b861514f205be00f8e52823f007c05c811f1dfa170c780411f823e170c7a18e031e8a1adc79b411f803e3cbc7998daf1e5a3804798861507820aa445382430f7d02e673b8e710c1e361a021c0430c2a184405b80b916423c7205cc01f16422dec7a840b796421cfa021c549164222bc09f801f1d6a010c00b89108087362474483dd1d0d007e00f816f09fa0e0c05b822b0086105c0bd845307a217fc002805703d61b9c5a5894f06f502de1bf800b02de13f41d7817b008602dc05c811f007e07da115c5d9082d007e00f804302de13f45a58433079e17ac0b7822b0872010c2eb86e709fa2d2c4a7837f1ed2) (q (ReplayFast.packedGroup 6 0x8ac60d8cd717b213f484d815519a60a3c1e3864311b23f9c251876b19c64022208c22b0822015c02882d786fe0b5a208c7930727043c1c9811717b2004c115837f1836334c64582d7085213f42a69009051e0f4625191aa8727004c08b822b06fe152416b434b8c2e337216bcc8b0e2a32da13fc7151a09099e2a58c60844b31b46ce41c18e722522087c11708222aa400b826706fe12ec087860b0c2e18547b98b0b211e07044258b2916c2368402a878b0f6e09fc0028715044a148a13fc00710e215345fe84d302f6297c1e884390eae103c20341c184ce043c08b84111552185430b837f1ee62c2c84786110c1612ec00b8b6f1dd22d843b6876b1b3a01543c583f70f6e128c0e0871514ea08964d683928383045c5548b611b3a015400b822b000a07040018bfd044a134c1d786e9024a0ecc093882d03fa00d2087c267082212ec08b80170bd215242ef88a713ce2c24002888112f6236c47c84a7094a0b5c26c844d14962f44028867f10ea35145b0854b1a7e22ac3c6834b04fe043a26cc37f152a1f6c02883b317a61c546a2444d86fe1c5426c85df1522105469e42d78976045c00b85df12422aa41bf844d05ae47242fe8d9c889b045c2a4800506fe1c543108017022e177c4bd84a3155211340288a74889b2f4425d42d7802e045c2ef897b09462c2414589210a920014554837f0a5a2a543ed805107661c541d6871b05ae350422686990af21b3c38587510bad14b608b8549000a0dfc38a8bd109b3014469e42d790ea0b5a25dc117155208ac1bf84fd0a92001425d87150ab912ee38a84ba882310441bf852d09b218444d28eb909e22d844108cf48a5b10447c184d889eb07548fd812289d701741d884ea89e33af488e8eb889b3045c2ef8549000a0dfc19d84798e2a1632208c22b19990c460288b4881a70efc3ed81ff0c2a293c55388a70f5e1b544908799113a0ccc1808c3b09e217d420883110cf208a440887c701a600ca237c0570f290b5e2ef8a95152210542b6426785ae11e40078117003e13d4554852d00aa014433f887517f634ec01b867b07ee07fc1df8d3f0946129c25287db149e2a9c53a87af0daa22043cc8d4500660ccc8948c3b04ce11bc26c8a288adb342c6868b211a2114b608b84f5155211e454a8a790c2e1854168800f067616d40038783100222dc1468857052a04aa27ac2d70b1a11e45e88611134a3ae45908fc885af245408b82d7155214b454a84f50e8e159631385691b3a15946cc44f5822e0dfc2a484f485af0dfc16b805709e90b5e296822b1b2219ec16b452d88f2003c02a833b19ea200441288b70a5a18c4146800f0f060a5400388570f26185c30a861102560b467708edd16423b92095c00f03fe0efc61d8333006617d4095880b05a114b623c800f00aa33d419d8ebd0bbe26844d28b211d7111e608b822b08f214b42aec051191511e623c822b0e8e327a23cc11700aa11e4296c22b199a2aa425d84fd8c2e306c66c8b2119b912ee11585df15221054645447988f2045c1bf84bb09eb1c5400244bb80aa08ac66689231552261466e8cd91642335223cc22b0ab90e4e3408591108905be2b1858902d5045e00f81171ca5047e5d081f6822f007c1158cd1023e045c59d80431642303476b8ed917b2055476883b30ad9045e00f822b19a22f4408f801f022e01445bc8d38822f05bc08b8005003e0e4c6ca8895003e2dd41158cd100ae2f421c9c01f0456334402b800f012633d419d8ed7100220943188fd1099e0a2c02f900900fa03fa08fc01f007e045c08f837f1ca611e46ca84bb0c4217f41c944bb803e394c1bf8ed316c20e4e25d8051072512ee00f8b751daa292c69c84150fe111e600f8e5319a2257c02a88b300aa007c1bf8cf51dae447459d8792885731245364117807e047c00f895f000a015c7298cd1022e34e420a842b1b2a11e425bcb610bf911e600f8b75144d10ae20a8057003e0dfc67a89030f263b5c769911d1675045e00f8e5300c2045c3a38d94822f015c00f837f067633d41ab88fb0f163b5c56387e31da6447476d8b3b0aa20bc4390833702ad038e38a8d32807f045c57b803f000a3df407143e1820a3c02071c37f007e001438a842b045639347508e111b1e21d4699841501c627ec3368611173612a475486f51d59038e1bf8715045634cc20a80e31d5e3a9c4c280b907c23aa47558eb1223a3ab4254893b0de237a43ec8abd1e6a0a2c4338187153d10ae00f822b1d490f3615484e10f1e264c055439f80aa02e2115c11704550e4e38a8d3886130a8c503422b807e08ac184839315ee00141e6837f0e2a2bdc1cf837f0e2a11e21cfc37f14861afc690860b073d0f3657b83cd00090f560288072879b2aa41e6837f0e2a3f8402583d50c1628dc59443cd86fe290c305837f0e2a3f84025842a8727038c57b83931caa0e4c1bf803f15ee001438a83cd08f1026e028809a88f31afc4708432879b0e4c57b83cc88670e7c69043cd86fe00fc0028715003e3f840258e5d0d7e34844c284151cae2c8472d84db0f5a1bc443488d70d66377414589c102622d8c3e580f687272aa41bf803f15ee001438a8fe100960f3423c86171652253c2918ef9082a10cc1c98b9288f33f8402583d5802e0f543d3409b8a96105425b90ad01350f3600f8fe100960dfc554871515ee) (ReplayFast.packedGroup 6 0x734107870100ba03ec38a8185067e09641b1c34110620dd405785630b0a022a1a0c2ff063a2b5219fc1fb112e1c941b18349106103ee30a805d1fa20c6403f85630b9e06242c1856101f60a2c584407f8b4a01fa172c1fb0e4a0d2428241cd8c2a083c380865500ba0cfc00585e50f9e0da42188259132e02bc020836f030e0af40b882e7039a0d041ae80ff01ee128c17286cb048e29342a58f4e808324dc020424780ba002c3e7843104b2265c0cd83690bca229c2ef89e7101a220441186b3054e07e435d8937030e05c417381cd06820a1c07f80f709460b942f682470d962802218c1fb112e0d8c275436980ba1bfc10b91f904b2265c15e80af08610cfe10787010cba0cfc0db836914de1bcc17f43698e02083c32e833f03361c2c02e8752867f01744cb817306d20dac19f8259093d1ace08986b28cbb017432e8a6f030a39e40b6872505fe02bc18f86c28cbb0fc430a805d1fa20c643a881b70e4a090c3a98ecd0e7e37b415488a915622b9c1738171030e048c16f86750cb91d4e7e887528eaf044c6fb47538632195449886b28ea301744cb82590a091cfe6448eca8e1719545e38ded13ce3b3427082a91609141602e885b017a28840fb420f8caa06c4282870b041e1c22385c1b10e161cb6190850918ed1c2e28281b100ba304c35e811f04aa048c0c3816b02da0b9c385411f90ee02f406d811e8a0b06c432a805d07e241ac6098123030e05ac0b682e7063e1c2c107851f0a0a158c2e888130b0a2d9c53f470b8a122a94153870a881b137421e867f08191c2e30a8ab08e13033c42486bd04aa0882380c6550dd3028c72846e796b234da36bcc471de5139e0518e5f1c9a3bfc82c82a709ce3772364ced511fa3b420b7c25d23f205ba359cdf91bf6230c6fa4321836201741d8816d064239e417f4607877a1f8206fc25501bd05be12e8897174e3bfc02e86050f9e181c33182bd06c6115c1a4816e8c0f01740d8827d017a142401d899c8c0b2e9c12e805d10ee1b2413d8f9a8bf317e445341c3838618121f1d1f904b21bfc10b83e30ada181c38482bc8cf307dc43b827b018119b626e86d68cc73e6442d414989be052213ec17313d605b2131c61504c501060208bc10245029e053827d1269048615d81208cbf16942b1416f82de13aa314c0511395189602b86018aa2008a2ffcbf5133d175e6f08cad1a26014403845918efa1642090c51f02422f04304406d895201b22e1ce9712e634c22dcc43d10dd16be15d87eb019d16662a58c550e0112ee02684ba8b23273c2dc88a28b1f10f430a8fa48a13168c2b185cf0a1112ce2d5807e8147028c72c4365876a15fa073c86310e2215c07340a386ca028c35084b31c9e0e042c78d8300aa2d047fc8e568b1f10f43508e4f07023fe472b835900a23da4690457f914e3d941d290eb071d028e1b28e4d0afe10f472f83810146441c00240a39b0601542598e4f0e2a348435f80a317a915fe1b2843d1c9a397c1c091071f29144e7b4831889ff13fc067851317ca147a1b2ce591ca60d944508ddc8adb1bfc16c82170c0d0d961b28e5286ef085c80243658966393c30a8365156e385a1b2c4b31c9e185421e837706ca09446018e5484a304c437f821723f20adc128804086cb04c44ce84d3157a1f3c5ce88f50ada048c1b28e6a8af311144f0456d836204c405282a7056e0acc3e787fd030e048a107c1310576033c424820f173a02940d8825e86ef0ddc72c456589a60e521bbc4b31c9e32ec21e8377105d0e5615d8395109115760d890c7154914b61db838e860f12041838b4c896712cc72c451389fe1eaa27ec69f188a05444f044b38966136402a80511b062d6469044d9897e402428990228977003406491710f0d12ce72986150966111c6c144b38c2a10f41be81e9000a015c253c54d143512966908b791c2d11e6207808c832b12cc0ca43af8d4e39721d5cf691a4d0b5e222805319050a361de899e825704ac6af8bd1022e0dfc2a480050e2a08ac58b879282570ebc1d58057000a014416b837f0e2a003c58488a7114a0a343d4889d0ff23dbc69d800f01a642f409543af8756015c002837f08f10b5e1d5805700a208ac16b42038406141c15d8ba48757045c115837f0a921e4c002871506310b461d782d10756043c30586170c2a12ec77c84a5094e367a25dc8951de112965bb8ef48757045c08782d1075e0eac6cf84118a923e421d7c2d10456336a168c10f17b20b421c9c1e90a920012168c3af0726003c168801f0d4a322435188c485a30ebc08782d1082215a444a894e88230e4c0878d5f17a10b461c9800f00aa001c2ce8921104a20041d7810f003e0eac3058631051644bc35182d102aa0ecc20842d18c2e0b42208c00f03fe00d409382268813015400380ab10e210221d7c10f17b20e4c007810f075e10446448615094a129e02a8cf4894b365c44a8ede8823043c6af83af0726003c770837f0d323dcc3c943af8726003c08b822b03fe10441478c890b32190c33e860b05ce220c45c88d9054e435c86881f903f609bc1d9873904420ebc1d6836909a6407c3314411821e357c1c98411021d11360aa83b30d1d10460ff800f17a2182c30a861116ee3bbc44a909b02aa15941d9868f019235043b5874a88132e3c204439384560e4c1a5841087270e4c08784110c2a))) (q (ReplayFast.packedGroup 6 0x1fc0af81ab03a2001402b81d31d56314475141d3929e074c69b80130f2a293c76441d383a616e469f41d385e2153c009846f11f61c8a0e8c07f02be06ac7678e311a8a153402b80130b8237ec36b9059037327dc77c41ab8606035c02c8b5900161bf470e898082bf01fc0a18747096e245c002803f1a4232ec5d6800d0b79050e03f8143000a139c728414380fe397c7268e5d1ca2385c26e80a3116211ca09dc2b7024904e666783331d89044e1de81ff040903ee08b8ea4815b045c732407f80ba3f8403f805d00161f3c0a180ad1fa203ec06c81851ef21b0c20782231ca63ad431a8017027604e40dc915f0946162c1c885c510ae1e6489281fd174e07dc0fc90050f7a096456d83e481f72cec75a89831a723b0c20a8a670a421b2203fc0ad1d4a02b402e8fd102be01fc07d825d1dfe2e9c44b82a703fa044c0c28fd705163ad40f5867c82273ad469c8ec319a21054028846681f701fc056805d1fa2044c38a8185086203ec616856c82272cec75a8d391daa299c761407f80ba06c4190807f04ba2e4479a8897023e14140d583f1106225045b3407f864206c40568b3b06d201fc08988310a120b9c6378aa480ff01fc197415f815a394a058c0a31cfd02b602e8fe100ba3f4405680b10286057a0dcc3250f92048c2118e7906e9057e75187df02be3a846f482a51d5609740b7d1f91d4d057e4508de8828702940af40bf9df633846a485191e0902c60588c2d017e1c540c281130ada10c2089c1d7064102fe058805d1fa202b405f8ea303a63aac12e85050336416477f82a71bd2137c2cd80c180a234ca05fc0ad1d4602b405f80b1018202fc4f38fa1022614fc1278de88227195461681d10ea103060d883210a3e14fc13c40b1815a02c40608eab04ba181444b83f1067e06c41908c13172220c409181ab063e2d9a07dc43106d20d8a058c0ad00ba3f441728eab1d4602fc05840c1815a3a8c05f805d1fa202c60588ea0817f184c75840b1914e3d946658adf1d5d02b602e81130162030406c8f79015a06ac05f40c1816214fc089816f014a30b402e800b0f9e17942f180fb1fa2030412e8eff174e47e441c818702861974320900306520dd42b185850ca2212c0d04143830e017415084ad01ee03fc43285830426050a060cec91fa2175c18286ff02460a9c0c3865e816301740b78c2d132e06e4089800b0bc61de412e8eff174e20e4153818702e20b9c18e831f064603dc07f813b00760304058865110962ac2052c1b1057602920b7c11300ba002c3e780fb1fa205bc0af850f1d92091c29f836921ee0e340ee4247848e3b220eec5d701461bfc10b82a7057a0b4c6fa865f09be06ec4bc896903ba258a123c94f048d057e0d8872c822703ec0898455185a057c38a81850ada075e38a85e5030a06c435e80cf0576416441887090a52075c18e87050cb9057e29f805d1fa201fc24f866304ba3bfc5d38505054e07f40cd815f0cf20a2c142881d0ff21acc728851b1d651ace18c81490cfa377233cc25d112e3f5a331cc2d0ef1175e2eb8eba8cbf37d426f81491662066c80e449f80ba06c435e82bb20b2147c3848c1709a6061c249816b11060b9c18e8323104e262c24f80a31d01127e5ab8eee88ab044c29f84550a12127c1b1836904ba0cfa1b1c715030a017487b83630cc5127e0d88c13154a20c415382e705fe0c74144915f15ea209222ac0fb05ca3b24172811301f6115402e8fd10a7e0b9424f45d79dbe23c46fa449f9d7637d444583b719ad115603f8369065f158c2e88a7e85cb0974107c2e503621412089c0fb00ba3f4419084310632083c61689970372044c7288ec904ba3bfc5d38897054e07f433e828b051e3b2c34b832f10ee19e41b8844f05fe05c40c4818d098e1c1c366432f985a01741f8898b02460c8c1978170822701747e883210862083c6168997033603ec0898455093e097477f8679054e10e43da8deb17261b7c68a449f9d76253c76f82a51be9115602e8c2d132e066c7e8832108620c641f883050246061c0b882e7063a0c8c4c584551dfe2e9c15381fd051219f440f828f101a1d5a22acebb1bea335c0818eee82270174616899703363f4419084310632028c12e8eff054e044c14482e702e2061c3e890570cf210e42eb84df0b36115472a88e11805044e40f880d02263772218c18514de39e41a0420f80ba3f4419080fb05ca0974764894f1d7637d426f8ac919ad03ee02e820f0016179407d87cf185a18547e884310a7e197c0238123030e06862ef8a4d093e220425182a7092603e407f84d302760a840d086ec8cbf10c429f820f01f61f3c6168615060a1bfc09182a7030e127a32ec0ff0b06171224fc3db1f022932107c0fb185a083c218849f0e2a06142b6c34106ea158c2e785830ac21f7224fc655185a01fc3bc44318caa03ec616805d132e07460dc8778839b20bc65740fb8caa01740e680fb06d207441c6c0d9015a02fe05f82138372158a0e8c05d01f6083c32a81cd06d243dc29f86150e023f44218804703a206e42b18583071a0a2c5848001002e008c75941d180ba43dc3e781d1017d011e5e0895b0426011c53285311719074615e812303f2061c01d81d102d510c630a86ff057a15b44ad83b314ca128c248887b10fa21e47b2886b1ede0c34759840d20890da6409865e81f7) (q (ReplayFast.packedGroup 6 0x3b8a0d0ceff054e2e9c0fe838304f209d20b8d1f904f2336c2808ef482c301ac00280570a9a05840b880231de23b7c77784dd1f261bc435b828f125211c45d491ab19ae3e0c2518b5905b505c6035800502c200ac2518b1903a5058602b854d02c205c40118ef11d763bbc26e8017055d05c603c80231de2297466b41618a9a186c266802b16ee39e42518ac309223db443c840f1ede18ec8a48f82810701ac041876501be01ac041869d17c630b402e80d502c207340dc87cf040a06840b841b9844206840e381b9191212a41d341cd8d3a2f8c01584a303a21f3c102902b0a7e0734526420585f207543e886ba83a300ac251869d17c608840dc81cd96723e0a0dcca0909be37ac2a28df082c31a745f18c2d0c360fc418280af03aa048c3aa87370a7e05840dc81cd03433e0c0d08b38839b071c0e68ebb1bea040c66b41cd98822abc6f541c79dde31046fb41b98a7e00ac382898b09460a4c1458491168626f20b0c05d0409020e02e806b01be186c06a808304ba3bfc5d381ab112e216c05e82a7089e115c13d81d504fa05ac29f85590522047c302899b007a00ec06c816103763db432887110eaa077c29e8323094612444418827203226d40e68c851bed047e30d868123f21ca432680850c95020e02e813f01be035403581b91336074c251802b034222bc08f882714c2002c28785e50f9e020c02381d512fe0d7426e8ef483433e0c30a8a48823f071c03585df10c2093c2ef88811ef606c402e811f03a2095418c81a083a707347c186151de2059476f41cd8bda3afc2a28ee2837301ac4cd81cd23f2096437f821503720f8c15e8bc112b62e1a0e6c99b0642071e0e38f831752005c49841c78bbe21841278c41087a07346f5408385ce22bc41380830eaa0c8c0e39019054e07ec0fc8259126d071e0e380171e8e1c747a141c793ce237c38d8931161238540e381d286471f3c609862e86430fc402e81b120d6304c27a40838c36202404181fb04b21dea0dcc3f1182629a40dc43198a7e06e210ac3f1063207ec0fc8259042a0754534902a86331d3c34c8afb03aa202216ac61b0d3213343a782d50ffe1934340853a862313343a782fd0622186c2668ac323ad0c463aa84cd063a262a172c4a307e20c144c581d505164354321853f10690b6e804842517fd02ae26e80ab202a06b2157c28f16362db2141c55f0ab9037e03580df0eca3bfc1538213000a153402b82791dd618445838a050832389213cc4dd143109d67128a151de9084e0d5805d04ba225c5d380bd04f607540b582130c66061c433421384ba225c02e8ba7017a09ec0ea816b030a141206fc0d500d61b4406f8213000a153402b80231dce091e5838a051d7610645ac8d3e84271b444cd85df1102084c13a85df1ef6310421e8deb1be60b6c3d0848b0ae5084e15d81b10a3e09bc269901f0371037e06f80050da2153402b8f9300463bc206fc6d101aa01ac109899b01be062c12382759bea3aec00b83fe848f310468c8df883171f3c02e81b1157a304c0c540df8bbe22047bd899b136a24c406f8d3f06223aea06fc05d087a0684123853f0362037c0dc42138da201ac2ef88611336093c21e8213188209d40e8c1b100ba094c41881d1023d09d63068caf076e0a0a129c3f1036241ac0ea8830842710f42ef88811ef60c6449881a10a7e091c1d882e715620a9c10941b9836206e41d8424f9de2335c56f8eba848f37cc4b98d14834310342494171808e048c0c381710a7e0682057c7cf00ba30b418291f9042e2a640ea8123030e0f8c7ba817102d61564057873d031908e60c281d917823f5a110c1b10e11084e2ae84b31549035603580a304261d9406a806b0146395477f82a71cba137411080050a9a27cc598887b05ce236c2668af31cb50886051806b174e097444b80d51cba08843e78e551dfe01744cd81d509d606ac2ac8e4f02d602f40b280d902c2136c0dd8f6c844339540fe822119761a1413a80c709f6396a0d5c25d035503560518eff054e097444b806b0c3a0fc4157868123f21d943b6843902461d543268239041e035472e87b11cb5084e0518eff054e01ac72b86110eca279c72e88df03a508160d891fa83bb2d1c69e41d79f663afa0e9c4dd0db9074612a81b98d7a07520d5c1b11f31044e75781131d59057e2148a028287015c79e407f8a961192035c06b01f6050c03f806b000a035c181815f03563bfc15380571db63a9469c82f100261f4a0afc3031676035c0af81ab9ed23b6c75282f10aa226020afcedb00ae3b0c69c8ed5002610f42c341439ca601ae03f815f00fe035c03581ab1dfe0c0c15381431796121c4ac89811ed23a8c69b828914462c7a0a1c06b028601fc0d580051dfe0a9c0dc81d120b2153c00b805713ca37a4178828908de20920e8c017179a11bc4128aeb1d5d06e6035814300fe06ac00281b920b207440018dfa83a3005c2e08de88373005c2a68057037106be3498d36835701ac374894f00fe001400b8c2080d701fc035815f896e00144a7854880d7074403f815f01ae024c18181ab03a6195412e8eff174e001415381fd00ae01ac75187df1a66004c2e08de9019e1d74757406b8a9e0bc4144847311922e0c412881d0b3e0cf412987e711021fe440d81570bba1fdc3d1857b0a2e06bc25884df161a34dc035879483a7) (ReplayFast.packedGroup 6 0x286c21c81a90189037e2a88ea90d2a34ca046c08d0199034e0318e4c819b018c06980a5000a015c2a880cc81a73ac4031c0d3174e07f477f82a700c6009c1c080a5000a037c2fd80d516520a3c7b4867d0026148a06acab11ed20bc406a40df90962ac41788f691dda10ac6a240d3929e018c013801f0702030476789e710463da469b80d31d66105424b826881a7009c00f8ecf02b63f44765805d051e072c00240c181a618844a78063004e0e042ef89e70fce3dec47c90df000a015c06f80c105e2154422c82e30e420d740ab8ebb082a0cda06fc94f0bbe3dec1c18b5902b60354178845906ba037a060cf690181037e77780d982b63aea069c027014a001430f8063003e0e042ab80d31d9e3b1c4218eca81a7253c454886b1ed2035422c80d281ab3bdc6a280131911034e7778d3f1dce227c08340c1929e3bcc6a28a671d81018e03180af9dfe0a9c0528005158a0a24413893d1cbd029686f8026811b09748fc820f0216009a035c1b102d5018e013801f0dd1009e01380a48083018c199402780d60104013837f02820234057806b004e00fc0208b21096e0b445cd8eaf1d5a332c25482010a92177c4b58ea7000a2f5c6f482531a6502be035802700820dfc0a0808d004e12dc1688b9b08223a82046c027096e0dfc72c861507250106013804101f5022608b8efc808302bc044808d00d6009c25b86d100823aa40958aa901be3ba2020c0411d7202be0138041096e1b441bf803f0a2602bc20987470182116c69940c18112009c046806b096e1b440958aa901be3e8c6a040b180060012057c041004e0dfc035803f0a26022438d8ea10e8e34d42c6857500e5029607d8026811b02240138041021e12dc3688ea10786177a044c027096e01043688e4f0e8e1afc2194041804e010407d40838ab207540c74041804e12dc4cd80050da2152201ec8b721ad009e0138ea50082009c7618e53174e07f477f82a704ba020c75a8017011200f44c68ed681133b4c021841316ba177c76886d523f23fb466840839ca62e9c0fe8eff054e01ac5ac905b1a72285476b4041804e3b0c0418c2d00d61a740138ed5087a029475a843d0c2a299c45485df1a7221ac43080591ed220bc2f18cd101b21f3c020808d0322103c0448405063e0cb45dd40a58c2a01ac34e8b5917c634e43148ed28107009c75280271d86009c0358ed51db2185421e80831d6a299c2ef8d3910c21e6c4178def19a2062c0028057064611e44994083804e3b5421e861500d6020c0588b591a72004c02880d31dae0a3c45488af12662b9c3cc840f03ca088c80586750cb5020e01380b11d861b440418ed51da63ad421e88a5002e104c5338f6f16ba22148b58d391da233441d9837681071b445ac8ed51da634e421e8628807710f44b9402780d6009c041803b014a1d94751803d04ba02bc7508ead1d5e24e439883b502de332a057ceff054e266c00282791d5d00f612e8897174e3bfc0358699228600ac01e80090eca06ac05e80c504f611ec1bc84c70db502960138e4c8077009c7518027173600ec04180a5015e3a84756801709520fe2057c027010601ac1be8b59028203045cd899b000a15347c48f931e4502965cd806b0056128c0698ea1002e17b47578c2d02e200ac25180a51bd21ddc43f8ccb015e3a9a052c0a501be0882069cb1900d5020e013806b01063a8c7548e4d0c22035475680d31d522e9c0fe8b59085634ca06acea9174e416c3b28ea11d5e005c20984dd16ba215475382171995034e4438ea08107009c041800500ae3a8c2a680cd80463aaa041c0271d46009c03586d11d563aa421e8a410a1a21847bd8de912e634cc5ac818b1d4220bc665403b8146398a013c06b0106035401d80271dfe2e9c15381fd007a3944765828f0cfa005c00986e71d6500f63b282d4804f01ac01d80050a9a03540418ec90c2a00f47658aaf004e29348198eb2807b3b2430a854d183100ee03580d50c36020c02e80cd04ba3bfc5d38897054e1d940d5885b017a113c22b827b03aa09f40b5853f0ab2047c1488605133600f401d80d9085e06ec7b686510e22077c29e84a30922220c41382850cca3942066c0d5010601ac72880cd0d3a2f8c7648eb30c2a005c39f869d17c63acc00b86150c3600ac3a782e509463b140698355199e103c20a8f791a6d0336035808301aa39447648ecd0c2a0334765828f06ba0f6c17382a7055237b414183b0819b08544cd81610056128c3a7861b149a0d5429f840f16a23db4066864a82c300ac2518f2b12d629345048dff0a7e134c0d88a1720562a945a6885b05f20acc0b140d581060354035800502c2394476381651dfe0a9c5ac905b14e634dc5c58eca82c3001436881611d19059650e8eb282c315345ac8ec70d2a34da06ac06b01aa1d9410940df985a0fc4182870502460a844a340d580ba020c06a8e511d8e3b2c2a38fd11d650356368805d010601ac34c8e511d8e229445d859d1fa23acc00b85730c86128c145915f0d9e29cc0e0408380d6035406f8083000a058461687650d3a2f8c0b28171899a0c441b882fc82cb015c2a680231d763e14777416180d600142a6861b02c2097477f8ba7112e0a9c0fe82d502e206840dc8165082e1db439241658922220c41390191dea3af40b28ee08373015c43b86850ce610e413c8cdb09da))))) (q (q (q (ReplayFast.packedGroup 6 0xc4758407580620224115811700ea02c40698aa91b42366c2b48d9d20ae0b4404d866b12360c146818561023e0d3a069cbd91b2102c60878da080eb045c1bf810700ea368430982d101360d346818d730e2a02c203ac107022e195407d8613029a0b4403a8705127e0f4c54284d3046244a407480d3110505361bf8bd91b6e0f4c147854b0d1a001413f8051150103ee5ec8dba811300c407d8089002e053408b82d100aa2d1419d8007100220944c7863109460a2c576812b1ded053600b814d0256045a0a6c22b19b90226115814d003e00c40448ccd001e3b04095c54b0c2e318207dc01f01f60534018810702c22aa4087837f1de63bdc168812b0dea212a0b0c10f1d8102e602680b8829b2f641158031029a0b4402a812b19ea182c0348b28829b3374087c6170255041e30a812a820b1a043b6861b20d6415c09185d30f89038e0b38bce81ab085c41686fe819b1a043b682df0ba613ea043c141010d03068af853503b102e6064868e80e707f44f6403180623a8c01880731c9a3a846c7801700aa02e459089851d5102e601f8ccb1c9a3a8400b801f1d4a0dfc75684a901720304753800501aa3aa40a0801f1d4a3ab402a801706fe3abc49d8de920d617ac38980cd0c3a415c79a81230d02211a06ac82b10a21c543db836c819b2e6c5a480e28183014c0de40b99d42007c75284a9002e332c3ce8201029a0a2c757884f10ae03543d486f7151234cc11c8e1e80e700c46c7807301722f6475340b9a0b63ab400f803f19963a9472680b9000a2de469980c900aa07fc007844c817307fc02a800f0a9a0aac3ca85b506e61aac45b912a80e700c4726801f007e332c0078d8f1d4a3aac5cd8443083a00145bc8073079240e4269840880e734cc5cd8eab00aa00fc6658e4d1d4e029c0ff81e11d522c8430d8c0d1d5a3abc1e080b90067103c56b403180e639446c1801f1ca600c4727822b00aa07ac003888310ae223472d8b211342395a018c0731ca2007c7298d83007e32ec02a8bd91fa239540608e5920b6426c72d91791cba03340028b791a42003406487870f5205541d9803300621b040fe812709a607e452f84c51791033684d8bd91caa007c729813f00be15243088e5708521d2c80485c708a2128c5e789d11bb90306082860f001a1292039c0c1020e03046c98073199e003c0668ecb16321c3476340cd999e3f440258cf480e7033476180731a6e364c060837d00f21c547628e230c1e1534764905b1d960a3c0878abd02620bcc3e183d11d99043e82d8ecb0c3a01e47628ec306fa37b435b8a431d9901ce0608073020f2f6401f810705a204ac606860b0c2201a477441079fa2012c67a8bd905a204ac6068c1a80e703047e88d93009a004c030871b00be04fc0cb8ecb163201cc76340c1819a0304083837f01f600fc0b0871500160014025810f1b2233341d3835719ea2eb430884f0821f0dfc005804b0e2a001400b8aa90006043c59091c91f0d058669a8d03155235045908d3d0c2231b2083c0cd01823acc6c98ec31a6e041c0b08ded0006388c00b8921100220945c4823882c3005c02a8921168a1e2c0038801104a21ac44181651c4618c414581d9117e04cc173816103a9059615589071c91041e0668ec3002e364c02a81071bda000c49083cd1c46001c40088251d9a220c318828b117e0b9c102816185120a9c13741078262041c76580df023f0a848db410782621a94254810716da23b424884d31c4614fc50781d914de0acc3c04107851e005c58d40df82622af411d40c1819a004c060837f01be041c6c88ccd009a33d43c584f10f6e142a083c0130e3603ec55481070006047c590816107aa36620b0c013009a1e0c00387950ff2263c41284a30c620a2c00987831ede0b44039830115da33541df8edc823f0dfc16882250d3a3dca083c10f1642041c6b98caf19de37ca087cdf7020f035416840df807e03060668ec31d66364c0268013082a030420040d5869a080a069c28b0c85033635089af019a2fbc350801f07023b247598615002e098c6448a131d8d033600f80af80aa364a052c0a500c6009c0668c3507023e5c75586150146004c02880ae819b02940138381019a1f7c7cb802700c60294069869f0026014406a8f531d4103560288013174e07f434f8bf7161e3aa2057c0af1d55034e0528e4c815f10f427e40a5804e018c0578c350d3e0e04052800500ae3da406a86bf07be34fc75d80d31ea5035661a869f17c63ef426c86d11dce14fc12340c180261912057c0df01823bfc153802700c602bc1c08f6901aa1afc86f810681ab3bfc15380270d3e0e044cd815b17ee001442580d4820f00142aa82f10fa5037e01383811ed203045d381fd1dfe0a9c03180af1a8a004c028879510022094536835b0dea3bb2057c0af0145018e031802717de037c01380630d42007c0838ec90c2a043c7598b4f021634da087c039004d041e013801f1ca1037e013806317de018c01383811ed2437c06f80d3000a028c4578d3f002616f206fc02721be0e047b485550df1034e48f86d0811b10f430a800f18f1018e0318027003e3a8c04680630fbe009c1c080d3019a3bfc5d382a703fa3da445787991d5e3a9c6998a6d1d5217ec0be408d80c6009c00f8ea300c61f7c066825d1dfe2f7c046800500ae3ac42a880df00b2) (ReplayFast.packedGroup 6 0x29f418a40df973631ea046c0691d4a01a40188c73100e3aa4757861118c901a6034808d00ea00c406f812b165a327c0a383b7029a1a6c2bf414d91aa17ec23041479b76185c0a34087870217ec043412b8256327c2b481478bbe1b5443087931b220edc41783f522d504ae64f8d951b220fdc2518b951bb5037e03a808d00d204ac2b480de8257037c82d862681bf1e4c1be896480d3023401880df00d1041e21f80551746054450d41038f42054401140df80aa10fc34d835f09a6128429f8c450c16155a034c031011a01d409f892101be058402a87871eca24043c9860b0c2e18dc77c80691349037e1ce801d00aa1e2c43587871eca1e0c7b7843f0d4a1c6c04e8cd118ae037c62284e30ae2040c76a905b1d6a041c0a68ad2820701543c38f65208e24642cb83bb0772154a06fc60b105e2ddc75a409d80aa1e4c02a8bc30f0e3d944808637013a416c3b28ebe813b182c77880691f05023604e808d00ea00c46ce828f020622941ed87f9054e0794111812b193e312c3c98d9b1b2e037c43a412b851e0f6c45287f903c60b0c1ae81e50616099419a88a915ce0e7421e801d18221e5c40c82490cc1040e30b8da1123e1d8a04ec03100ea0234081828f00aa04fc1ce8c5d12422a3c39a809d0c2e209400e826505860d7c5ab84d306160cd48728164820700c404680550206248459485de82070f7c5f78eee811b040c6ca80310206367464f808d00ea040c6ce837d032e014468f4103820600c403a813f073a015421f8921104a04ac1478c5d16ae406454787351786185c308801d066a099418582c305ee20ec41b880f103220fc114824b09762f6a095c055028e3af2081c103006201d4095828f027e0e7402a8921151e1cd404e882504ca0b0c5ab83350616007462e861702cb31c40d3412b8e360a3c09f839d00aa24845478735013a209446b826505862d5c1858335003a0bdc41b877f107d040e08180310256015421f815f9dae3bdc5948744825704ac1be842902823b5c3538ef482573b5c77489210c2229046328eef023f201c77a41038062040c76b8ef71a822ca421f854b12b9045e2a586171889040e1be8cd90206050476b81bf1de9043e26e89e082073ba46a08419120502360468d9081bf38f4397408d876e0a3c32c80df0952040c3988ad903fe215c42984d5104e22b45ab82b1203101d6046873300e9041e21f83b70391036621f807080eb023470f808d1b1e023401880d900a610fc03a8ea101f7231c665407581f62a2408f88711d5601d482d8eb081f73a94482858f15121f7c431811681b3014c018808d19963ab421f80fb1d420edc06c8ea51512039a07dc08d006203ec7528a89020e21c4755807517de3ac2083c10f006103ee02980b681b3309c8b3408d811a003c07d80d9193d03ee046800f196d03660468031001e004c00b8001074e322c06c815f099e402466a840f0919036621f8cd901b212fc4ed8cd5183603ec4fa835c81f71a844eb40d999b20df4668854d00463ecc66b8cdb01b233544ed814109460c6c66e40d98c8e201c43689f5233502360468d7d011a00c464f87ed0f1e1e0c47c8f6f032e367406c8d9501f6056c6c840fb88d20edc6cd892f0bf6366206ccbfd0a9a163c26e8d9b1b3e1d946d08569166902360188005011a041c1ab887100a6036407d80750256337207dc87110c610fc07d80e70e9903ee07d8c3f0826247c66a40d986ae21c406c807502b63b0206cc38102ca472406c416580a60842083c08d020e00c20b0cb3b0bbd041e002835710e2041c0b080750c6e3b6a0b0c005020e1a941ab88570c6e33441db8ad3125e05362518f9e820f0d5c4388053020e01d476d80b71d81041e1ab887110c610fc08381171d6a3aec48086470556128c7a5411786fa416c76a89051202182c51b8ef0820f0b5c2c783b322ae3ad2046c031000a045c1ab808d020e014c66c843f01cd02361ab8871020e014c75e8cd900ea3bdc3508c29011a3bba08bc031000a045c545882506ae215c4418053073a00740a3828f16ae4064547873505da0ba413282c311da334462b83b71a3a0c0449784aa828f232c66c41178062001454588251002045c5458825100218fc02980b71dad04ae34d80530d15047e0298a870af1045e31f8ebc821f2fd416b410795161aa207dc445105d037e2548ad281af0fcc64140b7887e2a2443882ab0a9a128c2038805123101d621f8260806301d40188e50815b16c40fd403181ae0dfc38a8075000a00c400f80b70159035e01f801f00ea00c40568cbb1b0604ac04dc00d1a4100c603a80311cbd01d603a809b1d45034e03c84bf02b61b142be409b80ea364c03a803101ae2f2c04d90e113fa438469b8c8900aa03ec0878eca8137035c1c080d3006201d404d800b17962564002805f01be005c1ae80fa81bf259c6f6813101be047c083410f8d363d4a07dcecb02b63aca074c9730f76142a06bc0751d8601d40188bcb01a6026c2a580e9002e004c7598d3706fa01e438a80d712b2001418180fb1bda0664083c35d1d9503ee02a810114560674153863d164503a603a803117963172069c03100ea2f2c62e800f199d02c68fc86ff068e085c12f8273028e094458a409b80ea00c476740898a720fb203ac0751b1e01d400f8031011200fc66587df1d4a003c133408980ea)) (q (ReplayFast.packedGroup 6 0x3e8438a800522de3b64768890f1dad03a6018809d00660df4403843f088e032e02186110e2a3bac47b8004813b00cc1be8031013a10a40a084470c2a2dd43538ef0813b1b44223403380ce01e41be8021002600c404e8141088e028482d80328143185469f409d804200c404e880700260774223409d8042004c03380790062027405040b183ae3ad2050cd390142350a04ed05b002600ce0198d15157a004c69c8d431a7635041e7828f129900ce69c8d431a761adc6a040218066363c01880670066027405880211b22032c08f90e10ad222947b780e90bf60534681812d1b2d03a604e8031006602c40108d91023e43842b48d9b14ce340a065c11f21c209b42b488a9115e229443587991ede200c14788751b32367434d85ee816302745f7809d123e00c40198021013a03ec05890e10d4221d46cd82631b3102c631390e11b6a341421e805118f102760198d8f019602740198067006202c40748d95021e1bfc82b814b0da61f440c386ff054e36840a3854b09be05244f28b310336012c80e414b9b422f346cf410f8ad2057c0878d97054a15146b984a30576052a0afc56902bd03a601880670066027406580b11b2a03a40b0876520ae367c2f68f931912128c29f8d9d0a2a0de20b0c0e90eca057e4538f651b2e367c19c8f9281d31d8c0748217029a1a045c280cd197103a63b28763021e365c3118d9e8163019c01980e9016200c4019809d0c4e366c6298d9681d3189c07440cb8066363c01980cb023f00142b48c20819700cc6ca803100ce00cc04e80fb000a00841ce8003023e308430e87631ae61334015874f1e6a0bf4561831d128e193429986830d02032c5bf411f8006043c08f8c20828f35cc54c8d9e823f1d8c0a38d7281f700cc07d410f9b2e36741478649119d02760108d910067019c018810f013a00cc08f90e1123e05840af85fb029a1f7c21f86df1806352a08fc0330702027408780670062047c2fd813702c201540b38ea7000e215c1da81ad061a134c4b0411f82c200cc04e810f123e2edc08f8a7880670274752815f00ce02740878031004201543ca800710c6220c42b8ea1006605943ef85de82cb1d940b2802b09463024792830c8067001c42b8619042e1bfc8fc8681170a051454d834707660b643c285d30065059e3ef8a7882cb059478c8a9d1e2d05964678bf91e4d058604e80211d41057e04e802107c201545cd8a7882a32c0c3c481c2829b1bfc10b81450dca035204ec10f00620084033809d070205342fd81371242209440080550c7e3af463a8ee0829b02740878021009e053448f894f14f10276087802100ce00c40a8809d00aa001c42b863718ea3b4410b86ff23f22e140a28a9b05b20d1c1d985d3060234e204eceb500aa1e5440088250c7e10fc003886312023afc1ce863905163af434b815f0e86011c43387590d9e128c18d809c82bf085c382814482a30544018805516e218dc76a4151804205367c18c5c826f04dc8a141479532035209bc2170dfe035437081448257134c473411f80a6387a087c10f0042047c02a8f4d14f22fbc425411f80aa28cc3c94113887e25ca087c0310042043c02a88b2821f01540878792813b3af404e8ec0821f18dc519408d85f239e44334021811a00846c7408d804200c4046810f17de1f7c223410f9736111a046c021011a31cc30c8c5d00aa00c41be807501563a92046c02119f501d63ef8a431d5d00860108075011a056c5f7856901d1023603a8021021e438443a808c821f01d407dc00500ae0236313879280eb00c40108bf5123100860468d95004200c4033808d01f500860188067011a0084087807506fa32142b48d7320b605047e88d9d1b3e0a3c321888307ce3022087c76301f724c46448b09051636746b98131044d01d600285c108de2004412863f1ae6087c6ce40218062019c046807900ea008431388a71eca22a4435837d1b3610f438a859910ea368440b8141081e367c45a83968043357c35a875b115221ac010840f2012133c3ad80e99912367203ac00501d200142a6805706fa008c2328dc911aa05046ea84dd092621ec46d913b00e903a602b875b0f250236018808d01d2111c59d905b18d23b5a074c031011a2dd462e408d811a24844008055000e209431f843f10c643fc48c83b322ae047c0af408d989e0154003843f10c643fc02a8bc306fa1e4c4a781411de101d658c8dd280d30df4607406780d21654033406980ce01d45bc8a1e80cf01a46c78067006210fc02a806901f5021e51f8ea480cf019c0348ea080cf00c4034807500ce0234074826b074217ec04384d30a7e2edc47f40e9887e0154074905b021e3c4c30b8350821f0df437a905b0fbe10fc02a810f087e13da087c10f1e5103a61be911d01d10236018806700d2023482d88c107b10236034813718b9019e034803100ce015421f808d1efe103c3ef893281d32edc62e408d80ce01d401889c721c9019e034808d00ce30f47894067811a00c421f806900ea03a46398bf70d46332c0338de9019e2de412187df00aa3ac4699854b019245ca074c43f19962de475480e91a65037e26f89d4811b01a4752837d011a0504018805500d201d45e180df1996044c1be81410c3600c421f805513923abc7538de912020f5c340862d1e6a41ac42c8d33081e415c09187b30eaa) (q (ReplayFast.packedGroup 6 0x47e75b8d911d7a3afc3b38e20809b34d40268d90822f03940f641138c223b72087c2450971041e3088ec6820b01642108b3681f708b407281d5036620c2079c0f5059a0242078c1fd013903a63ee80f322bd039e7bf81f114d63e3a071c52b07d9037e25f801f20fe3dfc466842121f1036600f808920fd03563718a711361034e62685f4819b21d43c940cb96b60e8a05ccec9073e364a029c4cf1f76455c4ee8a0305460e6c0bb8052816f34240068ca48163426c1f580e2815b014418940a58832125a04fc19f0e31020e1b7808280df007c037409d801a02e204dc5d5060d023621b800280f3017487b40758546089a038c0a50005018e031800280d312dc001406783b6000a013c0270005014e29b81a28093171c3954047884a132c80440338d222d92018c01f1bd9008e21e858080430ffc6fe89e307fa272200bca771a9d00164498dbe8007005c72680171b0600cc01880170042000c0118e4f03d623841c08e5f0d7e10fc38a8c03000a043c72a4033802e000c4708023004200c47278055087e300c72a8007087e01541c080a310e2039c0248cbb1cae17ec09b4023802e394c00b80030066011c0f580210062008c0298a991cbe1fd426f8ddc80a723846328e5c804723840f5800100a610fc60180f1004604ac3fa405391c210fc6328c031d21011e00b8033006218dc7294003800600c400b8bef0145000e00b8e530062005c0518765000600c400b80210066011c21f80a303d6000435f80cd06b2395a023c031002e028c3b28055000e218c4808e5c8007005c72a8031002e008405180031c9e019c1ce8069087e394c35f8765030a011c02d8e5d011a274c7d9400380ce00840188017000a01d40298e85087e15340018fb31bc216bc74840538062005c010800500ea01c47298031076a0014029843f0a9a2d9442e885f10d63e84203838922dd01d60518e71087e15347d987651cf501c60298e4f02ba18dc74240678062005c010806703d6393a033c0670c6e3a14034c05502b9019e02a8e7301b232fa019c021002e393a010c01700422384223803080473a146f08e93087e037a010c02100f20df401880170146416c30e802305de00cc79a8abd10ce1d5403385d308521942033c0210062005c051807920b60df41778bef006601a421f8fd11ca6397426e83e7227900ce21f8e5d1cb6395445e8ddc804700c400b803300461a840834033802e008403c80310146416c4038023114e236c7298e5d1cb602c472a402180660084018801711c216ea019c0210062005c05186a117ee041c011c6111cad008600b8e530066008c000802100c20df4018801711c21c5400285bf158a10fc5d9886d0fca208c7d0815705120a1c248857b0582397c35688d2806700cc00b8e52806700c400b80a30042201c0198429075d00ce018802100460df400b80a3100e000421f80cb0139008e0118033002e2cf462e403380420df40188715000a1fb405b40238042005c0188023198610fc02a80a30c3a0df4490878700e23d947428a431d162bfc2ef8ddf0c22041474340238062008401191b107662462011c031037e1c3401140218042005c04d80171975008600b80210066330c6948031087e015400b80a30f1612ec038886b04863a140898e87015a2fda019c031087e015400b80a30066045c6988cc9097601c47498bf7048602b2019c78b10d6170c4938744804700c400b80a3100e3a52010c031002e008472980a30156201c72e402192ea005e00b80331b1d005e019802108d600cc00b807521c2001401185691b420bc40ad8e1a804700c400b806701a601d200bc37d0066008400b8001006201d438a80050046027c6e3861705e2125c1ae840f1406370a04fc37d0e2a00142a6839d0ad23684608801d05e210ea011c37d00021c546ca80050a9a008c04f88070ec63e4c6cf409f86fa10a40a086a71b3d008e002854d0046366a03ac03315460082019c021002e00cc750807500ce00cc018839d01aa12fc04f89db1182111a03ac031087e00cc06a80751d4a00c40108001013901d61be860b1d4a1c5470f88f700e903560198d81004102c626e913a806700c401080330162005c06a90e1000a03a437e80fa821f27e42f040fb802e26941ae8ec11d7a15446608abe81d31a8400b8107123e28ca06ac0210d7e02c60188067006602c406984bf13b6212c22340d3873a027a058c06700f200cc0108013006200e4069815b087e26640588d651ada345c45e8d6e8163185c223409f8d423ee40ad84bf1f7a08f4257908d0ab61e9428840338042005c018803301623ad400b843f1d82000404f40b18066008400980010062035469c8b3b0161035603380330042000401880d501d203ec04ec43f013903ee1be884b0cd20bcc26f8b9281d310fc000809f087e111c1be80cb17d63be206ac43f0002027c0098d44816310fc50d8b79049a001204ecb79094e0012019c09d0eca00c403380210066005c75a80170d7e10fc05840cd819a0352058cebf016213742a6913d000a128c02d81850b222dac6f5409d804200cc00b809d1d6a00c4010801700ce3e0c00b843f0a1a2e8c0958dea813b008401980171d6a008400b8f830042005c0188c651d7d00ce033803106fa01e4019809d20b603a421491b1028240241d984a306fa2d9442c885f1136) (ReplayFast.packedGroup 6 0x3544e18523076624b44bb800d00a21384360878681430df40218141001e0284270810f1d990286034800f008602c4050887b091e124c251840320121e1c214800d021e34da058c489004e010c2ec800f021e3b12050c8db00860df40a0800f00ee3b345b48ea280ef043c021402180d20044592400f80d2003c0088076801f01a4010800d0086003c05080b10a4612d44d240a1808602841758f828163010c007802100d2006c05881410e860df44f483ca8163003c02185d900d20084006839d005e02c482d80d7085234546a08d331a7607046a140b1801e0084017804300d2006c6f58ea107963adc75f894b077a041a007c0690042003c30b845302ba397a010c0b102be05740af80b1005e010c48f80211d6a37ac6428ea08043010c48f85d9005e0df482d82ef004237a46f781a11bf100860be8021190a3aba0bec0691d4a3b4476b81c11db1057e0588615005e182c5d48f8306fa290c778802100722dd2058c15f129e02c40218069134a2cec2fd8667165224b43ef8071038205144bb415f805e2e4c64287de82bb2fbc013410f82aa0f1c1e2801f004e29441048047035a1dbc0c640d582aa0ecc4a7801f004e010c0348a51096a03540fe82090a46109404e82ad0ad230b412240d7872e4024298804300d2006c5fb85d903a60fb2058c02f172502ae5af867a80ef01dc1fd806880ef035c034402f815600bc02180690162057c7ef85d9046e043c7dd8f830022057430a8c2316ea3bbc76f83bf00ed057602180b10156057c7ef810f1f06176400f8fb9009601a400886151dbe0574764415f804e042c00140b1805e010c058894f0156010c01780b11f0602840e3855500d2308c30a841502be2dd400f84671d91057e30a804300d2153491a84671dde2c8476440b1811e057c08740ab80860734212841f033a0654058842906fa00bc0be8141004e3f440af804b021e02aa0bec069001a185402181cd084a107c0ce8195085200bc013815f021e34fa055c61502fa3b240558b74832b13e42778194833b0674047894e833b02c402181cd085200bc034860b0bb2253c79a811d14a2068c1b781fd098619d42aa8523179625dc006819c8163055402181cd084a107c058801f0852103c03483c7031a140c0138a5102f60b3c2d981d103e2088c050891d0c4d0746021895b027606b20e6d00903a2253c047837d039a010a0e9c0430c16120c31541d186fa010c0e881cd011e074601c84a3005e010c034802705d6308c5ba85550142153400689cc839b04748a18235177d06ae79a811d06de06aa08ecf611e6a048c159811c839306b40f640c981920afa0e3c46300d1047679a895703f100be01780271356018a047c00320b2018a041cb651b4500be7ef8043039207340418237048a0adc0d9811d024e304c0fc81fd005d020e0e38fdf0106023c0b5c20703d9023e0ea8123056e06cc08e816b01de07c2041c1c7008601a400d860b06e2020c3aa82f90c9a194423f808e839b071c7ef804300d2006c3058f351ec209140ea812301061d5432686510d06023e00581f106fa0c9c047842e83933f7c021894f021f3cd47b0810e811f01ac04741c79fbe010c52881c7056e06b20cec069077a001c0ce41c794a23f7c02181c7023a06cc0d641c7824e29440fe805b00ba3f7c02181ad1e6a00be03480a10c4e0034064802f0f520c3a0acc2dd1fe1044e1698cc4820f0a2c4c840f18bb2009a063cd43013a367a021c0690da203c43b185fd020e212c30880431a7a00343b28eeb02b206840e340438da203c43b185fd020e01c430886d101e21d8c2fe8107174e07f442580690c6608340e4811317de3ba43b28043018e3baa0e4cf8d12aa045a0e3cbef008507061de88ea81e3024c00180f10c2234f4368884b00d2006c0e08a3306fa2fbc17780431dd6071c0838a51213605541048baf0c660f1c3b5895701ca176c0c68327084e02420e3c43f1f66153438a8b1c838301a400881c111a2041a078c069001a18440788a3313760704640810683831844368884b003e010c5b98b251dd103c642586d1012605643088069001a000c1be8bef05de010c77581a1020e29440aa83b301e1035e1db80d708cd06fe18b82b7048906b64ab81ab848a3d9a034c1ab0c2a06b41a58cd700d218540dc8cd68377327c0f48cb683733f7c7b0876d021d01a60348071199d06b630a803f15ee009c03880630cce3b220d5cc1b007e069c08341a995ee009a0d3caf700e105e633d8eff04ba2d640bc41958d42065424e41a39f1a09140f681f1053e255a0bbc17702aa426c1e3818d0b5a297a0a2c20d03de0df48a18097028a48f435c89fe834337f426e8c7c833f45f40f7419d917217d20cdcc0307ea14820ccc4d10fb9065e1a2902a8153065c05441298c2e04a2054c245159602a20cbc21d053102f60db80bc802f005c64740a98246091405441939b6236dc8688db8831f35e42728dd483171474759417d8c2a3bc20bbc425099240220b8ccaf015a34520b3c01f1d4504de0b38a53157e04dc2d18ad082df10fc54b41678702294c26b813682cb0a8c10d813682c300543ca415f852e1c3c0f74157802a0044648414d830a016c5708a6e82970a7411981f082930034675414780a2064a09bc4c10ec104b609181d5025706dc4184033887e1e4c49983870065)))) (q (q (ReplayFast.packedGroup 6 0x75e0078c0283a7003c41441d1801e16ea0e6c00f0dd5072600782a4838f003c22541c5801e1d020e0c00f14b106b60078a388347003c2a441a1801e23fa0cfc00f137106760079140832b003c1ed418f801e29320c1c00f141105f60078a0482f3003c4fd415f801e24ca0a8c00f0715047e00789e6819b003c45440b7801e1e42059c00f081502ae007858080ff128c81183b305161aac0cf404380861c5202bc00f115d01367b48043870206a2019c00f00aa00ca014c20b0b423faa011c5d50e264792002c0030046001402b4023804600a46c94023801e008c1bf8043193e002c2ef804b1365010e0028d9d1b22000c5908052807b00146ce811f164202c2014c0051b3a000c5da8003023e00146ce8023073a02c4014801100a62652014c0051b3a000c5da8874804700146ce8ff7000500160018af7193e003c01180050702010c001804d007a021c005887500be00a403f84d30c0e02dc4f0407f8006021c1c0800b00fe017a014c00f023e008c0018043073a00a430384d300ff01fc15b815280ff04940d98152807b003c0218023015600142ef886107460134001803d073a047c014807f132a033203fc09503fa063a026c00f0086008c002811f00fe02ac2ef886107460e94269804d001e001401185df10c2010c06888a7113a0e7408f8003005236946cf869f02a2252c04a828b03fa02cc1ed4151932a21d43ca407f9b1e01346cb81c11332367a026cd77112635e2011c0050d4a010c08f8003041a01340118999012e07bc1d9828b1b1e35cc4c88d9e8047000c1068095132a008a026c003041a00f40a84023801e000c106809501990016021839d023e02c4026800300461764043817900fe37040028ca280ff003c2ef807f02f9013657b80028047000c57b8043023e000c026823723c6008c0f581951b69008e00785df0daa279c46f8fa102be06540c180231945065665088931b6101364ca8195194234140268197862603520a8c1f720d605449074195801e010c4f385df1f42237c36a8d950307000c47291670766195c1db91e5041a326c37788490cda32a20afc00f1b82329c6da84a90a590196007877080871a940c1811f1b26057c053804300062bdc0c986c714a201944a5899510ea00420afc003041a057a032c70300ca194a0afc15f03f1064e08384350b56172478441838306364a0c7c00f14b2367a03bc003010e01dc02f41838086000c0438af7003e3654007887513ce177c7d08c0502fb32ac1898d1082f3021c43a4043922a0044007811f0d4a186c1bf80031486010c0538af703d6279c45388ad113a05e411b8995016e01cc6cf41798d4a19340f887390516064c3588087016e1bc4654800d1a1d05de104861b12ae09143e2415f800607dc1a3825f045e07b2021c003041a483c85f8183068e010a0aec00f189a17ca0a9cfdf048a0722069c00f01a5047e0018fdf14a218cc0d6410f801e25f2083c833075901ce0aa807314a1040e00788a68163364c08181071b2a043c08f83b7076a32a40588dcc823f003c2798003023e082c04a8d0f002a0e3a08fc00f09e607ac1c7410f89e6003c2f641079b2a367c00185d91b22041c0878b191b39043e007800309ba2b74043810f1a120144220410f801e279c46f913a820f37046ea81071b6a003c4d14107801e000c4a285d91b91040e30d80031486176457b8d9b06fa0fa422e8107194202ac081410786fa0fa422e8657020710f44c440f380960042054c1970151035e00788a481ab003c2ef40cb9efe12fc3438152805f00bc1c08c9f0e2a003c2ef88750626340a050c29d023900be6be8d8f005e15441788003014215bc6ce40578142367200dc00f0036015c06a8dd7087a29045a0893310c2032c6dd40d5800602846ce80d50aa20bc42b740d580ae006c6d686011b5502c60d2800281570edc1de8db08143006c09b4087929602548d88429046e03cc4ed407782aa0f1c5288209078a06b402381b3056e0634281812480d30aa452d404384be1a24301403d935613fa017cda10037007c6c9800315ee006c350843d005e040c00788210b02327a017c03d0037000c1c0801b02822fbc57b8999005d00f6007843d0bbe1e844308f7b09a60e8c87283b3072e103c3f68816805f36d46538b951ba1006e00d803917de36d435088210205006e00185d90d422fbc01c801b1b920e04005804b0205006e0078003003e17a46018a83003610f40f5818f04160b1a010c9ab0bcd006e007836480231e4c007c00f0c2a004400f8bcb17de3b22008c011001e3b0c30b8edb00d2006c5ba8027008617640bc8acf1da22ccc76c8b211dae043c75a8a51077e26cc0fe803c802301a403b8011001e00bc0218021172637b45908b251bed008603b80690022003c3058021010e2f2c594912f0d2e3f843ef892d00960f32043c07700d200441fb84a30042122400780430c4207140158fe116663bd4043804b09c20aa41d4878e80ef01dc007802f00862e4c6f5810f1bd901de00786170c2a010c05080ab00ee3bcc5e58177165101de007861500ee3b2482d8eca8157003c0218eb3134a2c8475e40a180d2010c2448027001e006c35280a11d6626947c1837f166617640558ebf1d422084154811f0e2a0f2c1e640a18d4a01a42448027001e185c30a804301423bcc5e584b502aa) (q (ReplayFast.packedGroup 6 0x2f4759815b03ba3b2a05ec01f00ce076c031869f028e34da033c10b00cd02ce1d981fe80d3139403440a98086032a018c0a915ee02f40598031195e0edc055801107ea043a05ec0a9016602de57b81ea816702a40188deb040a03546b98b5915ee05c2054c071006100be0178d98814f3dfc25f82c514d6468a04cc01f07023dfc25f902308fa0fb406c8ae909ae03e2047c53f015101265f781368047012410681c3102a008c8664049809248f440a91e4811700bc6d4408580a20352024c209009101460288160806f0474047401d803a007c01b4079a1ea02ca03bc3bd1d6d01d61788551087a2fcc05b81090bc1014e58c805280df1764768406b83ce07e43cf81f680cb13944c880690766049c8a7400f81aa003c3ca403d95ee01d48ab85390ac1006e4cc8062801335fc00d8db2800f001c2ec8064800f019403b806515ee01947ef8065000e08d4004812300d600f403c847b011501ae0328009008603b4045803d808621d4021803d00e600d61e58010800f001c032914700d600d4037807383d60042037c06b00ca451c0038035008600f408f88ad0022451c2e6809505ea07c40a986f105162df4042403580ca010c01e867f10ea01bc0818f650b1a3ddc44480d0800f01948a38043007a186c0038099006a193c05f80a70cf621d404c8010806b001c01e840f006a3c1477d8361021d01ae0328009008600f430d869d00d601ca037cc1302a501ae11a875505f201aa004c22f02d5001e0048007006b007c01385d9007a2ccc1bf8715007e041c23a801f004e0dfc005815300ba0d9c0bf819307de0474037400786fe007c0138b33007e2c8401e80430016054c025805d0bb2294400281fd017a088c8018913024e1c7c06080db000e03240ce886b006a077c12d8cd717aa322a01ac2111929001e00f8007192633dc67c841509520542003c01f000e356c20a8178800f00d43c58007037a1edc4c78d63070a0c5206dc01f004e244c09385d919b63b8c064c3bf0069030600f80270bb21c7c06d80c119da03246a940c181823af206dcce90192353a060c1df0382090c1d983ad087234d425d8ccc817b007c01385d9201607c4053828b04b607ec04dc2a7032902560a48d5080ef3f7c0a9869900561d3c15184c70bb21b2c3b48716801301dc0048065046e00f40c540778012019411b8c2b002101ce3e881f90ed2255a004c00900cb009c1c08072801301dc028809b082a054c8a3800903d200143b6815f00ca110c67840099fbe0bec20a8009012a05cc29f81c680d701ac39b409b807a3aca042c36b0c361944326876d23a901de01e80770086353203bc04300ee103c48f80271aaa02148f18d56810b122401391470082324203bcf6d0086356448f80271aaa451c2548c9123c608046ab403d86fa00f4039c14100c500f601c81b9007a0df410280bc807b176401e8af706fa0504042807303d2002c03b8cce80e7026c03940bd83d2001204dcccb01363342039ccb1196632d406b889900e5026e66d819f19a5021601e8be315ee1a6466c403d97c62bdc34c82eb06fa0504042815514a22f641d983c5157607f410380ed02ee022c01e809b016302746a0409b813a031c0e08d3a812b0d9c1a486088117017412c80bc810b17641be814117c63b2457b86990c36035c066889b10d607a40588c3f081e40241cb84a30a620fb4241864b0e723b2c7628bab1d9901ae328864d08fe47ba02dc4e50399012691e860280874384013818500b6010c024816d036e01ac072829702b20762035c04914de0614021805b02da06dc02681b106820be45ac90e116ce2fc47dd819902460a5c10e4049808601242d485a5106201ac0f8921104e23da2035c0490b5220c42d2855f008608cc03c82fe8093010c0268185010a2d9c11980490b9e160c3ee915f2012468c16e806b1cf20392024c08516ce010c04580db009243842b1818d01820a5c0ea812b01c90216021808b01b601348708585010a158c0a592110259022e0248043009a061402d8d2d011608dc2c280e908590126021804d21c2061402d85d10baa041406e808b013611d48d1804909a207647ec89dc80930614696804300b60a5c07281b709d2030a021d0e1030a016c02480431a5a022c119814d012a161407d409580b60614021808b009234b4119814d0b0a08dc10b404381d60124109858509022de4216809500862eba075c04921c22d9c10a8233029a010c07585d101f7172c2b1404980862de40c2805b0092173c2ea91a9085a08dc04a810d0d8501260248135026603ec361821f175e07b2099c133052e076209acb7921c2061402d91a30686160c26882a313ba07641708fd680932de4870818500b6171c2e4855f02da06d48d184d1176a0122074c05b030a06cc262818d0fba04d407441b38842022c24283968333173c2c591a280d7085402190e1030a016c418806b036646a409185d10baa04cc14d8198843f1b0c2408b66843b457c84f81d8842f2de42164215830a016c045827716cd084e0a5814c833705647e9400f801e066a0b7c00f02dd010600780408423003c1bd4147801e051a036c00f00d9083e0078f3c8287003c0a14205801e111a101c00f0bf10806007856a805b003c01641ff801e16da0f2c00f071d078e007857683c3003c23241df801e0f020eec00f1911) (ReplayFast.packedGroup 6 0xbc00c80630072002c04c8044801700240fd81f7006e0a741c0800b002a017c10d80f701fe045424c91110fde172c0164045805e008a01cc063001200d401b802f0702002c00c825d00be05a409281f3243100d601c802f0702002c025853f00c6002400a801f0002016c392825d00be02a405f817d02de00d201cc633001100be0318015002619bc8708303005e2bdc8d385a70acd00be0318009006e08cc14e81910661006600a8063002619bc004801f0702168c00c800b21c21d7c18186710b1200dc119829d0661006624a835300320054269853f003e0e04005804b005e000433880bf02fa06840f48035a19e073a017c381001612542d18009006e00bc2b3805f0b123bfc08c80f8805f018c1c084d7053a03fa00cc063003e082c479805a80270124004c0190012004a016c0c3018a01643dc4013805a007c009402d803217640314019802a007c00c802d02b63a8c3a48ec71d923b14765800101ae226401080631d9a1bc40ae85f103fa0ecc0f68951072d00b6016801902cd00b600c8015003e0e04000802d0042018c06a8f690daa3b1c7598d3708362bdc09c402d8032007c7648019003e364c759801507ba3b1a012c015040a022a00cc019002a08141c080251dce36640f48e290c4a00e47764025805e00641028381004a366c7b481e91a7e38ac05280391de500960668ae7087a090200cc025014600bc01680151d723aec33b80351b22111400c820304162e02020c02100023a8201acebb07023da469a80151d7203547bd803a805f00b475b8edf005e03547bd8b59002a3b7401d8d3a805f00b475b8edf1b2e00542ff8edc805b00bc01a802d07023da423b8d96806b00bc0428d3a805f00b40388af703d62d72016c0151dba021400a8381076a34f47b4802d12323662016c0b700e1005e3e68fd2802b005c00f801500c6004e0108012802b005c00a891f003e3b3c7598ea3005a388c08f882303960a2c4a581ae805b005400f801707021c5469b8eb30bb23b1420a804115ee333a00bc02f00e2005400b8005001200b2018caf7006900b657b8ccd087e071475b4017802a00b4000802f00e20e047b480170b1a00d2017c07107022bdc00581eb01e5005e00b800a805b005475080251c9a00b40128e4d087a10fc75580050bf62e9c77f86671d5a08341538eaf03a63a9a016c0ab03ae332c0d28ea6804b076c0384015804a069c00a4025923e0054038802500120052012c4b5003e12fc7bf804703a2408c20f80050112437c593401b81e63f4200ac01b02ce000401080150356000200bc20b002d004e0098ea2802f07b490c81ef037e07d405e80b50225005601c84bf0ee90046079800a801317640384001802601c42ec80150d3e004c0388001003e00444d7800903d6082c014912103f2256c035829d002d002600480150d3e26bc75b4009801200540008773002601c40a58fdf12ae045a00bc7d102c6038402287cd01de1b62004c011002e00541c0801300e200047b48af703d6266400480199d7633341468eb88013010c0044011802e0e04009807100023da40088af7005d005e009838100023da400280171232005400980710cce0e0434f8ff915ee00047b48087006207ac7608ebb008601d47104017802601c4000838115ee3da4043801703d601dc6664017870200047b48011000900561c0801300e200047b4803115ee005400b84e500320d7c0024019802601c40008af707023da4017801300e22bdc00a8017006213941af4017802601c40008af7002a0e047b48d9f00230154008401583d6004c038800100c2076c018801509ca0aa401681031eca20341d28111004a0b2429280190fae04ba00ac1eb002601c4000801523c63afc5bc80a6802b07ac0008ebf1efe10844db801f16f212fc06f80e32045000600980710062013c000801500ca059402d801700ae1f546a184e5055201a414081fe802f013c0008015002601c4032816500b6007c01881eb002e003425f9023076607fc66d405b841644840fc831721f5005e04a85cd03fe016c165801680cb01940d3801280cb2664011c71f009d0056000804f002601c40d280230e3d0006027801300e2000457b81eb13320f2a000c01300e2013c01880010bf602040f5806509ca019c00a80b320fe078a034cc9300b63252032c04f002601c400080810b9a12fc7ef8047204604f4593899b03a20012000c04f002601c40188065034a07ac0338001001a02ba033c071041a07bc14581a500d226441d98025012e12f2032c01300e2013c018807309ca019400a81eb016641fc03381e2816700c40598012802b00c40098015016641fa00ac04f001a0054018801300e20194674805b00ce33aa016c02d006101960388a0d05160192039c01300e2013c03980af001a2bdc000c0010b9a136467f40af8002354c26c8d6a80e700546a1406790e604da011c0670045013e027801080cf08344cc91e303de051482f823e8027019c00f8073002634dc75980af00723b3a057c01f16f23dfc3e08e228047056c4cc802280e7007c1c08d371ed202ba009c07315ee019c009801f07020eac00140bd84aa096409140238046478a033c013003e3944018806700c230ac4cc8fdf097e3b348118af7027a333c07e800d0516316a033c061003e30ac0c580108027007c0338d370026))) (q (ReplayFast.packedGroup 5 0x2e2698a51041207f40aa83c5078e0ecc0e081831bf2336c251850320120634213859301fe031c14e80bc8013294410485e9013e05541e28fd115ee002c004802502f6134c118818309461122012c155078a0e64012400995ee3f440058a51041217a415382b9032a0a2c0018008804b261c0fd400b82aa0f141e382bb017646d4283812500ba16cc005401994a207f40aa83b31bd2006475681c11d5e033c39391b50d3a2b0200cc5e90027000c0094017802e2bdc0d18fd100960df40128019032e06ea00cc37d003100967b487151af9006668d81e91a05005e7e8804b14a2082410381fd02aa0ecc57b8093020217a401e8003004a027466c81c101aa336c7bd888100be005c00c876919b900962f48003020200f47e8804b14a2082410381fd02aa0ecc57b8c8b1a82070406a80c71ef6220402f801700321da46a2402180423adc1be801519a6009438a81431c4d00967e8804b032e34ea011c001004d008600080f0803f00040ed8026800f0004013801f1d66001c0008ec302860082003c0011a6e30ac761801f1d660df460580d502863b3c711800703d23b1c6c9841901720204667800d1241007e000838300460094477813f0706007a012c0231d8e104c06a86d513ba082c10681388047000476180231d9612a408f8fa122de388c00385271d9d008e0008ec30046128c0158ecf13ba0a8c7dd8bb501fe152c1058223185634dc0ab8175082a01e2011c0011d86176476282010a4e063c667808f1d9d007e00f80218086388a00fc0011d863acc69b8ec700da3b2a00cd21d206604a200bc123053a061c7eb4015800206a2009c4cf00a60c22005c001004e117c0c684c50312468c05080fe8013054c10d8fd68007052c528811b12ae1d2c57880030a0604ea001cb5914a2055416683eb1fc23f7c57b800300d600248d18fe90121002607a807d2011000e0f8807b1fad00061c080011ed2002c00982b50572000c0008009002a00a414e8866802b002c000800900421a7c0018013056a0ae400b921b1ec2048a009c0030016002401080010d3e46340098209040e1dcc09180172435004e0048001000607d412d82571801000600a800b004200040098040802b26640054013810a34ca005c0630bb2002c5f780088017018c57b8009001600dc031801300460a7404c80e68027002401b814b00c5002e004800b04ba18cc392400b80c6004c00a80010016007c00c8f0f1e1a3c2c7838f050de21cec06b889b0d621abc14584a3093603f4297819a8033000400a80d510c2007c012896d01062d940f58543021d002e017800900c63d8401a800b112204c4046400b806a) (q (ReplayFast.packedGroup 4 0x40048d950066000a004c001003e394c0018891009a3e740288d38800b053c06a40038002000c002801b1d69000e0008005003e394c005820d1d6a0024668800d1a722d646ca82050006001a005c001000a007c5288e5280130004002801f15ee394a002c005003e393c57b800b0012001c002801f1c9e008466683cb077a052c08181ad1eca3afc1d287f309a604846f5400b800a007c7278af7000a3334004800700420ef400280d7020606b414a8f651d7e0e943f984d3072a37aa004c00506fe0024002858d003e00c4727400983461c5471040058042002c0118009000e004c10280cd01aa00146cc8d0310d602b401d8c9f0102366a009cb79040a050c6be400b80160df40f48f690aaa083a005c02306fa3da40f480931a3603540568af7037500260008027002e00642f480131fa2012c52881fd02aa0ecc57b837d00123364005820f1c59002e02e871501623672004c01715ee0024005817b08723f440258a5103fa05541d9839d003a070406b80d318d622642fb86fb004a00a40c7859702be1504236818080533f44025848b03c1009621c818309464024207815e8017134c012800b01ae060c0fd889900fe026a012c4d302aa0f141e38df719b2140c0c68a5103fa05541d9837d0306128c70c8d41013a068c6ce81e91c59) (ReplayFast.packedGroup 3 0xd0046277415181fd0002003c00280028003003c011800d0016005400480070006000465785d919a603540f28861094627741518fbb01fe0cac4ab80371826335c4868c9e8003000400a8023001a0024003800303920864669400f8046005400480070022000a006c00b0046005400480070002000c007800d00231764444400f8012001c00a8cd900060edc005800101aa06b443087af1dea1fcc1d285651bed003625481e4801700540f58002801300241bf80108013000c01f81ea8003000400f8e5300de0004001800903d6334406a89b300963f8400780068013002401f80068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38886 : (runProg 6 (evenMask 217) (s38886,get4 s38886 0) p38886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s38886 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1010 u19 19),Z4922,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u37 Z1887 37),Z6066,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7355,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z287,Z3704,Z287,Z287⟩,⟨Z1255,Z5036,Z1255,Z1255⟩,⟨(R u112 Z2071 112),Z6574,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2867,Z7535,Z2867,Z2867⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R Z1516 u85 85),Z5213,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2232,Z6887,Z2232,Z2232⟩,⟨Z3077,(R Z7693 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z695,Z4536,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),Z7077,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z154,Z3557,Z154,Z154⟩,⟨Z1041,Z4939,Z1041,Z1041⟩,⟨Z1963,Z6162,Z1963,Z1963⟩,⟨Z2734,(R (R Z7424 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨(R Z322 u3 3),Z3763,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u74 Z1352 74),Z5071,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2135 u73 73),Z6738,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2936 113),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4025,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5262,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),(R Z7727 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z737,Z4652,Z737,Z737⟩,⟨(R (R Z1787 u3 3) u33 33),Z5666,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2410 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3615,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1147,Z4967,Z1147,Z1147⟩,⟨(R u37 Z1992 37),Z6362,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2770,Z7451,Z2770,Z2770⟩⟩,⟨⟨(R Z349 u67 67),Z3820,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5133,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2172 74),Z6797,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,(R (R Z7651 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z620,Z4152,Z620,Z620⟩,⟨(R u96 Z1600 96),Z5303,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u37 Z2300 37),(R (R Z6979 u21 21) u85 85),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3167,Z7761,Z3167,Z3167⟩⟩,⟨⟨Z774,Z4763,Z774,Z774⟩,⟨Z1843,Z5771,Z1843,Z1843⟩,⟨(R u48 Z2466 48),Z7154,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3385⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R u32 Z1209 32),Z4995,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,(R (R Z6477 u21 21) u85 85),Z2028,Z2028⟩,⟨(R (R Z2813 u51 51) u63 63),(R Z7512 u89 89),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩⟩,⟨⟨Z391,Z3856,Z391,Z391⟩,⟨(R u96 Z1456 96),Z5183,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,(R Z6830 u89 89),Z2205,Z2205⟩,⟨Z3029,(R (R Z7675 u21 21) u85 85),Z3029,Z3029⟩⟩,⟨⟨Z652,Z4281,Z652,Z652⟩,⟨(R u32 Z1638 32),Z5365,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2340,Z7023,Z2340,Z2340⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z906 u50 50),Z4860,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1863,Z5994,Z1863,Z1863⟩,⟨(R u113 Z2515 113),Z7314,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3514,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 Z1017 83),Z4926,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6094,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R Z2679 u115 115),Z7385,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z294 u66 66),Z3713,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5059,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨Z2879,Z7548,Z2879,Z2879⟩⟩,⟨⟨Z531,Z3879,Z531,Z531⟩,⟨(R u32 Z1520 32),Z5230,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z6895,Z2236,Z2236⟩,⟨Z3086,(R Z7701 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u74 Z704 74),Z4560,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1730,Z5544,Z1730,Z1730⟩,⟨(R u112 Z2378 112),Z7088,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3320⟩⟩,⟨⟨⟨Z159,Z3563,Z159,Z159⟩,⟨(R Z1119 u21 21),Z4943,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨Z2744,(R (R Z7429 u21 21) u85 85),Z2744,Z2744⟩⟩,⟨⟨Z328,Z3769,Z328,Z328⟩,⟨Z1376,Z5091,Z1376,Z1376⟩,⟨Z2144,Z6746,Z2144,Z2144⟩,⟨Z2959,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R Z586 u10 10),Z4044,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1558 96),Z5266,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6952,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3134 127),(R Z7732 u89 89),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z741,Z4734,Z741,Z741⟩,⟨Z1796,Z5712,Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R Z7123 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3352⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3619,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1169 u19 19) u21 21),Z4971,(R (R Z1169 u19 19) u21 21),(R (R Z1169 u19 19) u21 21)⟩,⟨Z2002,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2002,Z2002⟩,⟨Z2780,Z7479,Z2780,Z2780⟩⟩,⟨⟨Z354,Z3827,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5141,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,Z6805,Z2179,Z2179⟩,⟨(R Z2993 u114 114),(R (R Z7656 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z627,Z4172,Z627,Z627⟩,⟨(R u96 Z1604 96),Z5319,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,(R Z6983 u89 89),Z2311,Z2311⟩,⟨Z3181,Z7768,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4775,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,Z5895,Z1847,Z1847⟩,⟨(R u112 Z2473 112),Z7159,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3399⟩⟩,⟨⟨⟨Z263,Z3663,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5000,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,(R Z7518 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z403,Z3860,Z403,Z403⟩,⟨Z1472,Z5195,Z1472,Z1472⟩,⟨Z2214,Z6842,Z2214,Z2214⟩,⟨(R u127 Z3038 127),(R (R Z7679 u21 21) u85 85),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z659,Z4348,Z659,Z659⟩,⟨(R u96 Z1644 96),Z5376,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2346 u101 101),Z7029,(R Z2346 u101 101),(R Z2346 u101 101)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4904,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1867,Z6018,Z1867,Z1867⟩,⟨Z2628,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2628,Z2628⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3533,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1022 83),Z4930,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u37 Z1925 37),(R (R Z6123 u21 21) u85 85),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z7392,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩⟩,⟨⟨(R Z299 u66 66),Z3724,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1328 u10 10),Z5063,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6722,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2890 u128 128),Z7555,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3973,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5247,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2240,Z6900,Z2240,Z2240⟩,⟨(R Z3100 u128 128),(R Z7714 u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u74 Z714 74),Z4580,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5588,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3324⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3574,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1137,Z4947,Z1137,Z1137⟩,⟨(R Z1973 u101 101),Z6290,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2754,(R (R Z7433 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z335,Z3793,Z335,Z335⟩,⟨(R Z1385 u19 19),Z5100,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2162 u10 10),Z6770,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4072,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1570,Z5271,Z1570,Z1570⟩,⟨(R u112 Z2279 112),Z6958,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u127 Z3145 127),Z7751,(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z761,Z4742,Z761,Z761⟩,⟨(R (R Z1817 u67 67) u115 115),Z5738,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7131,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3359⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3635,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1173 u19 19),Z4976,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2020,(R (R Z6458 u21 21) u85 85),Z2020,Z2020⟩,⟨(R Z2785 u114 114),(R (R Z7503 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z372,Z3832,Z372,Z372⟩,⟨(R u32 Z1432 32),Z5145,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,(R (R Z6822 u21 21) u85 85),Z2183,Z2183⟩,⟨(R Z2998 u114 114),(R (R Z7667 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z638,Z4212,Z638,Z638⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5344,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u37 Z2315 37),Z6998,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3190,Z7823,Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4803,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1852,Z5958,Z1852,Z1852⟩,⟨(R u112 Z2478 112),Z7163,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3427⟩⟩,⟨⟨⟨Z270,Z3670,Z270,Z270⟩,⟨(R u96 Z1235 96),Z5007,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R (R Z6491 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2833 127),Z7524,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u74 Z498 74),Z3864,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1485,Z5199,Z1485,Z1485⟩,⟨Z2223,Z6852,Z2223,Z2223⟩,⟨Z3054,(R (R Z7683 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R Z669 u73 73),Z4381,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),Z5391,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2350 48),Z7054,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4910,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1873 37),Z6038,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7337 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3540,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z1027,Z4934,Z1027,Z1027⟩,⟨(R u37 Z1934 37),Z6146,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R u113 Z2708 113),Z7401,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨Z2115,Z6730,Z2115,Z2115⟩,⟨(R u113 Z2924 113),Z7562,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z548,Z3989,Z548,Z548⟩,⟨(R u32 Z1534 32),Z5258,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),Z6932,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3104 u128 128),(R Z7721 u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z721,Z4628,Z721,Z721⟩,⟨(R (R Z1762 u66 66) u114 114),Z5653,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2403 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3328⟩⟩,⟨⟨⟨Z167,Z3591,Z167,Z167⟩,⟨Z1141,Z4957,Z1141,Z1141⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨Z2763,(R Z7442 u89 89),Z2763,Z2763⟩⟩,⟨⟨Z342,Z3800,Z342,Z342⟩,⟨(R u83 Z1404 83),Z5116,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2168,Z6792,Z2168,Z2168⟩,⟨Z2976,(R (R Z7647 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨(R u74 Z605 74),Z4116,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1575 32),Z5280,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,Z7756,Z3158,Z3158⟩⟩,⟨⟨Z765,Z4757,Z765,Z765⟩,⟨Z1825,Z5753,Z1825,Z1825⟩,⟨(R u48 Z2458 48),Z7135,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3642,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1191 83),Z4983,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2024 u101 101),(R (R Z6469 u21 21) u85 85),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2797,(R (R Z7508 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z380,Z3849,Z380,Z380⟩,⟨(R u96 Z1446 96),Z5160,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2201,(R (R Z6826 u21 21) u85 85),Z2201,Z2201⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R Z7671 u21 21) u85 85),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z644 u9 9),Z4236,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1631 32),Z5356,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2331,Z7006,Z2331,Z2331⟩,⟨Z3202,Z7837,Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4820,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1857,(R (R Z5982 u21 21) u85 85),Z1857,Z1857⟩,⟨(R u112 Z2485 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3434⟩⟩,⟨⟨⟨Z277,Z3697,Z277,Z277⟩,⟨(R u96 Z1242 96),Z5029,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6526 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2847,Z7528,Z2847,Z2847⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3870,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1502,Z5205,Z1502,Z1502⟩,⟨Z2228,Z6871,Z2228,Z2228⟩,⟨Z3061,(R (R Z7687 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨Z680,Z4448,Z680,Z680⟩,⟨(R u96 Z1655 96),Z5405,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z7064,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4916,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u37 Z1880 37),(R (R Z6054 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2671,(R (R Z7341 u21 21) u85 85),Z2671,Z2671⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1014 u19 19),Z4923,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u37 Z1891 37),Z6074,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7358,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z288,Z3706,Z288,Z288⟩,⟨(R Z1275 u9 9),Z5044,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2073 112),Z6578,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2869,Z7538,Z2869,Z2869⟩⟩,⟨⟨Z518,Z3876,Z518,Z518⟩,⟨(R (R Z1517 u85 85) u89 89),Z5217,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2233,(R (R Z6889 u21 21) u85 85),Z2233,Z2233⟩,⟨Z3078,(R Z7696 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z697 u10 10),Z4548,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨(R u112 Z2375 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3317⟩⟩,⟨⟨⟨Z155,Z3559,Z155,Z155⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨Z1966,Z6166,Z1966,Z1966⟩,⟨Z2736,(R (R Z7425 u21 21) u85 85),Z2736,Z2736⟩⟩,⟨⟨(R Z323 u3 3),Z3764,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1353 74),Z5077,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,⟨(R Z2942 u89 89),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z563 u67 67),Z4028,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1549 96),Z5263,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),(R Z6948 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7728 u89 89),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨Z738,Z4668,Z738,Z738⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5669,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R Z7118 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3616,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1148,Z4968,Z1148,Z1148⟩,⟨(R u37 Z1993 37),Z6390,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2774,Z7452,Z2774,Z2774⟩⟩,⟨⟨(R Z351 u67 67),Z3821,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5138,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2176,Z6799,Z2176,Z2176⟩,⟨Z2985,(R (R Z7653 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5304,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2302,(R (R Z6980 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3176,Z7763,Z3176,Z3176⟩⟩,⟨⟨Z775,Z4769,Z775,Z775⟩,⟨Z1844,Z5776,Z1844,Z1844⟩,⟨(R u48 Z2468 48),Z7155,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3394⟩⟩,⟨⟨⟨Z258,Z3651,Z258,Z258⟩,⟨(R u32 Z1210 32),Z4996,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2029 u101 101),(R (R Z6478 u21 21) u85 85),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u127 Z2815 127),(R Z7513 u89 89),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z392,Z3857,Z392,Z392⟩,⟨(R u96 Z1457 96),Z5184,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,(R Z6833 u89 89),Z2208,Z2208⟩,⟨(R u127 Z3031 127),(R (R Z7676 u21 21) u85 85),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z653,Z4292,Z653,Z653⟩,⟨(R u32 Z1640 32),Z5368,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2342 u101 101),Z7024,(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z907 u50 50),Z4868,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1864,Z6002,Z1864,Z1864⟩,⟨(R u113 Z2516 113),Z7315,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3528,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u83 Z1018 83),Z4927,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6106,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2681,Z7386,Z2681,Z2681⟩⟩,⟨⟨(R Z295 u66 66),Z3715,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨Z2084,(R (R Z6719 u21 21) u85 85),Z2084,Z2084⟩,⟨Z2885,Z7550,Z2885,Z2885⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3881,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5236,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2237,Z6896,Z2237,Z2237⟩,⟨Z3092,(R Z7702 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z705,Z4573,Z705,Z705⟩,⟨(R (R Z1733 u33 33) u50 50),Z5545,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z7091,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3321⟩⟩,⟨⟨⟨Z160,Z3564,Z160,Z160⟩,⟨Z1121,Z4944,Z1121,Z1121⟩,⟨Z1970,Z6274,Z1970,Z1970⟩,⟨Z2748,(R (R Z7430 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z329,Z3771,Z329,Z329⟩,⟨Z1379,Z5092,Z1379,Z1379⟩,⟨(R Z2158 u10 10),Z6747,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2962,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u10 10),Z4056,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1559 96),Z5268,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6954,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3138,Z7739,Z3138,Z3138⟩⟩,⟨⟨Z742,Z4736,Z742,Z742⟩,⟨(R Z1812 u115 115),Z5720,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2432 112),(R Z7124 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3353⟩⟩,⟨⟨⟨Z194,Z3620,Z194,Z194⟩,⟨(R (R Z1170 u19 19) u21 21),Z4972,(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨Z2009,(R (R Z6453 u21 21) u85 85),Z2009,Z2009⟩,⟨(R Z2781 u114 114),Z7483,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z359,Z3829,Z359,Z359⟩,⟨(R u32 Z1426 32),Z5142,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2180 74),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2994 u114 114),(R (R Z7657 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z628,Z4173,Z628,Z628⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5330,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u37 Z2312 37),(R Z6986 u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3182,Z7781,Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4778,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z5943,Z1848,Z1848⟩,⟨(R u112 Z2474 112),Z7160,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3422⟩⟩,⟨⟨⟨Z264,Z3665,Z264,Z264⟩,⟨(R u32 Z1221 32),Z5002,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),(R (R Z6487 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z2827 127),(R Z7519 u89 89),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,⟨Z1476,Z5196,Z1476,Z1476⟩,⟨Z2217,Z6845,Z2217,Z2217⟩,⟨(R u127 Z3044 127),(R (R Z7680 u21 21) u85 85),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z665 u73 73),Z4353,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1645 96),Z5379,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2347 u101 101),Z7032,(R Z2347 u101 101),(R Z2347 u101 101)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4905,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1868,Z6022,Z1868,Z1868⟩,⟨Z2645,(R (R Z7333 u21 21) u85 85),Z2645,Z2645⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1023 83),Z4931,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u37 Z1930 37),(R Z6126 u89 89),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u49 Z2692 49),Z7393,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R Z1330 u10 10),Z5064,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6725,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2891 u128 128),Z7556,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3976,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5248,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2241,Z6918,Z2241,Z2241⟩,⟨(R Z3101 u128 128),(R Z7717 u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u74 Z715 74),Z4584,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u112 Z2389 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3325⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3575,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1138,Z4948,Z1138,Z1138⟩,⟨(R Z1974 u101 101),Z6294,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2756 u50 50),(R Z7434 u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z336,Z3794,Z336,Z336⟩,⟨(R u83 Z1394 83),Z5103,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2164,Z6773,Z2164,Z2164⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7643 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4084,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1572,Z5272,Z1572,Z1572⟩,⟨(R u112 Z2280 112),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3147 127),Z7752,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z762,Z4745,Z762,Z762⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨(R u112 Z2436 112),Z7132,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3637,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1174 u19 19) u21 21),Z4977,(R (R Z1174 u19 19) u21 21),(R (R Z1174 u19 19) u21 21)⟩,⟨Z2021,(R (R Z6465 u21 21) u85 85),Z2021,Z2021⟩,⟨(R Z2786 u114 114),(R (R Z7505 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z377,Z3842,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5146,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R (R Z6823 u21 21) u85 85),Z2189,Z2189⟩,⟨Z2999,(R (R Z7668 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R Z639 u9 9),Z4213,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1627 32),Z5346,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2318,Z6999,Z2318,Z2318⟩,⟨Z3191,Z7827,Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4805,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u112 Z2480 112),Z7167,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3428⟩⟩,⟨⟨⟨Z272,Z3675,Z272,Z272⟩,⟨(R u96 Z1236 96),Z5013,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6498 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2836 u115 115),Z7525,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u74 Z501 74),Z3866,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1487 u21 21),Z5201,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2224,Z6853,Z2224,Z2224⟩,⟨Z3055,(R (R Z7684 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨(R Z670 u73 73),Z4384,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),Z5394,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u83 Z967 83),Z4911,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u37 Z1874 37),Z6042,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7338 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨Z141,Z3542,Z141,Z141⟩,⟨Z1028,Z4935,Z1028,Z1028⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z7404,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z315,Z3760,Z315,Z315⟩,⟨(R u74 Z1349 74),Z5068,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2131 u73 73),Z6732,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2927 113),Z7563,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,⟨(R u32 Z1535 32),Z5259,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,(R Z7722 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4633,Z724,Z724⟩,⟨(R (R Z1763 u66 66) u114 114),Z5658,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3330⟩⟩,⟨⟨⟨Z184,Z3594,Z184,Z184⟩,⟨(R Z1142 u85 85),Z4958,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1988 37),Z6322,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2764,(R Z7443 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z346,Z3810,Z346,Z346⟩,⟨(R u83 Z1406 83),Z5122,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u74 Z2169 74),(R (R Z6794 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2978,(R (R Z7648 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨(R u74 Z606 74),Z4124,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1578 32),Z5287,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3163,Z7758,Z3163,Z3163⟩⟩,⟨⟨Z771,Z4758,Z771,Z771⟩,⟨Z1827,Z5757,Z1827,Z1827⟩,⟨(R u48 Z2461 48),Z7136,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u83 Z1192 83),Z4985,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R Z2025 u101 101),(R (R Z6470 u21 21) u85 85),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2808 u51 51) u63 63),(R (R Z7509 u21 21) u85 85),(R (R Z2808 u51 51) u63 63),(R (R Z2808 u51 51) u63 63)⟩⟩,⟨⟨Z382,Z3852,Z382,Z382⟩,⟨(R u96 Z1450 96),Z5167,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2202,(R (R Z6827 u21 21) u85 85),Z2202,Z2202⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7672 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z646,Z4237,Z646,Z646⟩,⟨(R u32 Z1632 32),Z5358,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,Z7016,Z2333,Z2333⟩,⟨Z3204,Z7839,Z3204,Z3204⟩⟩,⟨⟨Z883,Z4843,Z883,Z883⟩,⟨Z1858,(R (R Z5983 u21 21) u85 85),Z1858,Z1858⟩,⟨(R (R u112 Z2487 112) u128 128),Z7306,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3436⟩⟩,⟨⟨⟨Z281,Z3699,Z281,Z281⟩,⟨(R u96 Z1244 96),Z5030,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6534,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,Z7529,Z2864,Z2864⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3871,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1508,Z5206,Z1508,Z1508⟩,⟨Z2229,Z6873,Z2229,Z2229⟩,⟨Z3066,(R Z7688 u89 89),Z3066,Z3066⟩⟩,⟨⟨(R Z692 u10 10),Z4473,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5459,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2361 48),Z7065,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4918,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u37 Z1881 37),(R (R Z6055 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2672,(R (R Z7342 u21 21) u85 85),Z2672,Z2672⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3510,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1015,Z4924,Z1015,Z1015⟩,⟨(R u37 (R Z1892 u33 33) 37),Z6078,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7379,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨(R (R Z1278 u9 9) u57 57),Z5057,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z6686,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2870,Z7546,Z2870,Z2870⟩⟩,⟨⟨Z519,Z3877,Z519,Z519⟩,⟨(R (R Z1518 u85 85) u89 89),Z5224,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2234,Z6891,Z2234,Z2234⟩,⟨Z3080,(R Z7699 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z702 74),Z4553,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1723,Z5542,Z1723,Z1723⟩,⟨(R u112 Z2376 112),(R Z7084 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3318⟩⟩,⟨⟨⟨Z156,Z3560,Z156,Z156⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨Z1967,(R (R Z6245 u21 21) u85 85),Z1967,Z1967⟩,⟨Z2742,(R (R Z7427 u21 21) u85 85),Z2742,Z2742⟩⟩,⟨⟨(R Z325 u3 3),Z3765,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R Z1355 u89 89),Z5078,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2138,Z6742,Z2138,Z2138⟩,⟨Z2946,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4033,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5264,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6949,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3132 127),(R Z7729 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z739,Z4688,Z739,Z739⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5681,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R Z7119 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3617,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1158,Z4969,Z1158,Z1158⟩,⟨Z1996,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1996,Z1996⟩,⟨Z2775,Z7454,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u67 67),Z3823,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5139,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),Z6803,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2988,(R (R Z7654 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5305,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2305,(R (R Z6981 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3179,Z7764,Z3179,Z3179⟩⟩,⟨⟨Z777,Z4773,Z777,Z777⟩,⟨Z1845,Z5879,Z1845,Z1845⟩,⟨(R u48 Z2471 48),Z7156,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3395⟩⟩,⟨⟨⟨Z261,Z3658,Z261,Z261⟩,⟨(R u32 Z1212 32),Z4997,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z2821 127),(R Z7515 u89 89),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z400,Z3858,Z400,Z400⟩,⟨(R u96 Z1458 96),Z5185,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,(R Z6835 u89 89),Z2209,Z2209⟩,⟨(R u127 Z3032 127),(R (R Z7677 u21 21) u85 85),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z654,Z4308,Z654,Z654⟩,⟨(R u32 Z1642 32),Z5374,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2343 u101 101),Z7026,(R Z2343 u101 101),(R Z2343 u101 101)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z908 u50 50),Z4870,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1865,Z6006,Z1865,Z1865⟩,⟨(R u113 Z2518 113),Z7316,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3530,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1019 83),Z4928,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u37 (R Z1897 u33 33) 37),(R (R Z6121 u21 21) u85 85),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u49 Z2682 49),Z7388,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u66 66),Z3716,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1312,Z5061,Z1312,Z1312⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6720 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2887 u128 128),Z7551,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3926,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5237,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2238,Z6898,Z2238,Z2238⟩,⟨Z3093,(R Z7703 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z706,Z4576,Z706,Z706⟩,⟨(R (R Z1735 u33 33) u50 50),Z5546,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z7093,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3322⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z1133,Z4945,Z1133,Z1133⟩,⟨(R Z1971 u101 101),Z6278,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2749,(R (R Z7431 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z330,Z3773,Z330,Z330⟩,⟨(R Z1381 u19 19),Z5094,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R Z2159 u10 10),Z6765,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2965,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,⟨(R u96 Z1560 96),Z5269,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6956,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,Z7748,Z3139,Z3139⟩⟩,⟨⟨Z747,Z4738,Z747,Z747⟩,⟨(R (R Z1814 u67 67) u115 115),Z5727,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7127 u89 89),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1171 u19 19) u21 21),Z4973,(R (R Z1171 u19 19) u21 21),(R (R Z1171 u19 19) u21 21)⟩,⟨Z2010,(R (R Z6454 u21 21) u85 85),Z2010,Z2010⟩,⟨(R Z2782 u114 114),(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨(R u32 Z1430 32),Z5143,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2181 74),(R (R Z6819 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z2996 u114 114),(R (R Z7658 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z633,Z4181,Z633,Z633⟩,⟨(R u96 Z1606 96),Z5340,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u37 Z2313 37),Z6992,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3184,Z7783,Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4779,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1850,Z5951,Z1850,Z1850⟩,⟨(R u112 Z2476 112),Z7161,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3424⟩⟩,⟨⟨⟨Z267,Z3666,Z267,Z267⟩,⟨(R u96 Z1229 96),Z5004,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z2828 127),(R Z7520 u89 89),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z405,Z3862,Z405,Z405⟩,⟨Z1478,Z5197,Z1478,Z1478⟩,⟨Z2218,Z6846,Z2218,Z2218⟩,⟨(R Z3049 u115 115),(R (R Z7681 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z666 u73 73),Z4361,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1646 96),Z5380,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2348,Z7035,Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4906,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1869,Z6026,Z1869,Z1869⟩,⟨Z2646,(R (R Z7334 u21 21) u85 85),Z2646,Z2646⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1024 83),Z4932,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u37 Z1931 37),Z6130,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u49 (R u37 Z2693 37) 49),Z7395,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨(R Z1333 u10 10),Z5065,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2110,Z6728,Z2110,Z2110⟩,⟨(R Z2892 u128 128),Z7559,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z544,Z3980,Z544,Z544⟩,⟨(R u32 Z1532 32),Z5252,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,(R (R Z6920 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3102,(R Z7719 u89 89),Z3102,Z3102⟩⟩,⟨⟨(R u74 Z716 74),Z4600,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1759 u114 114),Z5610,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2390 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3326⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3579,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1139,Z4949,Z1139,Z1139⟩,⟨(R Z1975 u101 101),(R (R Z6301 u21 21) u85 85),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R Z2757 u50 50),(R Z7438 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z340,Z3795,Z340,Z340⟩,⟨(R u83 Z1395 83),Z5104,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u74 Z2166 74),Z6777,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7645 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z4092,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1573 32),Z5274,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,Z7753,Z3150,Z3150⟩⟩,⟨⟨Z763,Z4746,Z763,Z763⟩,⟨Z1821,Z5744,Z1821,Z1821⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7133,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3373⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3639,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u83 Z1180 83),Z4979,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2022,(R (R Z6466 u21 21) u85 85),Z2022,Z2022⟩,⟨Z2787,(R (R Z7506 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z378,Z3847,Z378,Z378⟩,⟨(R u96 Z1444 96),Z5152,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,(R (R Z6824 u21 21) u85 85),Z2191,Z2191⟩,⟨Z3009,(R (R Z7669 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z640 u9 9),Z4216,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1628 32),Z5353,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2327,Z7002,Z2327,Z2327⟩,⟨Z3193,Z7828,Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4807,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,Z5974,Z1854,Z1854⟩,⟨(R u112 Z2481 112),Z7168,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3430⟩⟩,⟨⟨⟨Z275,Z3677,Z275,Z275⟩,⟨(R u96 Z1238 96),Z5018,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6506 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z7526,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z3868,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1489,Z5202,Z1489,Z1489⟩,⟨Z2226,Z6855,Z2226,Z2226⟩,⟨Z3056,(R (R Z7685 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z671,Z4385,Z671,Z671⟩,⟨(R u96 Z1652 96),Z5397,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z7058,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4912,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u37 Z1875 37),Z6046,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7339 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨Z152,Z3553,Z152,Z152⟩,⟨Z1029,Z4937,Z1029,Z1029⟩,⟨Z1950,Z6154,Z1950,Z1950⟩,⟨(R u113 Z2718 113),Z7410,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨(R u74 Z1350 74),Z5069,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2133 u73 73),Z6734,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2930 113),Z7565,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4012,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5260,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z6936,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z7723 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z735,Z4637,Z735,Z735⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,⟨(R u48 Z2406 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3331⟩⟩,⟨⟨⟨Z186,Z3613,Z186,Z186⟩,⟨(R Z1143 u85 85),Z4960,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1989 37),(R (R Z6353 u21 21) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2768,Z7446,Z2768,Z2768⟩⟩,⟨⟨(R Z347 u67 67),Z3813,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1409 u89 89),Z5127,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2170,(R Z6795 u89 89),Z2170,Z2170⟩,⟨Z2979,(R (R Z7649 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z616,Z4132,Z616,Z616⟩,⟨(R u32 Z1580 32),Z5293,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,(R (R Z6977 u21 21) u85 85),Z2292,Z2292⟩,⟨Z3165,Z7759,Z3165,Z3165⟩⟩,⟨⟨Z772,Z4760,Z772,Z772⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R u48 Z2462 48),Z7139,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3645,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u83 Z1193 83),Z4992,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2026 u101 101),(R (R Z6473 u21 21) u85 85),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R (R Z2809 u51 51) u63 63),(R (R Z7510 u21 21) u85 85),(R (R Z2809 u51 51) u63 63),(R (R Z2809 u51 51) u63 63)⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨(R u96 Z1451 96),Z5173,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,(R (R Z6828 u21 21) u85 85),Z2203,Z2203⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7673 u21 21) u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R u32 Z1633 32),Z5360,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,Z7017,Z2334,Z2334⟩,⟨(R Z3205 u128 128),Z7846,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z894,Z4854,Z894,Z894⟩,⟨Z1859,(R Z5986 u89 89),Z1859,Z1859⟩,⟨(R u49 Z2501 49),(R (R Z7308 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3437⟩⟩,⟨⟨⟨Z282,Z3701,Z282,Z282⟩,⟨(R u96 Z1245 96),Z5031,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6542,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2865,Z7530,Z2865,Z2865⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3872,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5211,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2230,Z6876,Z2230,Z2230⟩,⟨Z3073,(R Z7690 u89 89),Z3073,Z3073⟩⟩,⟨⟨(R Z693 u10 10),Z4508,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z989,Z4919,Z989,Z989⟩,⟨(R u37 Z1885 37),(R Z6058 u89 89),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2673,(R Z7351 u89 89),Z2673,Z2673⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3512,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u83 Z1016 83),Z4925,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6090,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7384,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨(R (R Z1279 u9 9) u57 57),Z5058,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2076 112),Z6713,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,Z7547,Z2878,Z2878⟩⟩,⟨⟨Z522,Z3878,Z522,Z522⟩,⟨Z1519,Z5225,Z1519,Z1519⟩,⟨Z2235,Z6894,Z2235,Z2235⟩,⟨Z3081,(R Z7700 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u74 Z703 74),Z4557,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1725,Z5543,Z1725,Z1725⟩,⟨(R u112 Z2377 112),Z7085,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3319⟩⟩,⟨⟨⟨Z158,Z3561,Z158,Z158⟩,⟨(R Z1116 u21 21),Z4942,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1968,(R (R Z6246 u21 21) u85 85),Z1968,Z1968⟩,⟨Z2743,(R (R Z7428 u21 21) u85 85),Z2743,Z2743⟩⟩,⟨⟨(R Z326 u3 3),Z3767,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1360,Z5083,Z1360,Z1360⟩,⟨Z2141,Z6744,Z2141,Z2141⟩,⟨Z2958,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z565,Z4041,Z565,Z565⟩,⟨(R u96 Z1557 96),Z5265,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6950,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3133 127),(R Z7730 u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z740,Z4733,Z740,Z740⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5711,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7122 u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3618,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1168,Z4970,Z1168,Z1168⟩,⟨Z1997,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1997,Z1997⟩,⟨Z2776,Z7460,Z2776,Z2776⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5140,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2178 74),Z6804,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2991,(R (R Z7655 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z626,Z4168,Z626,Z626⟩,⟨(R u96 Z1603 96),Z5317,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u37 Z2310 37),(R Z6982 u89 89),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3180,Z7766,Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4774,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,Z5883,Z1846,Z1846⟩,⟨(R u112 Z2472 112),Z7157,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3397⟩⟩,⟨⟨⟨Z262,Z3661,Z262,Z262⟩,⟨(R u32 Z1215 32),Z4999,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z2822 127),(R Z7516 u89 89),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z401,Z3859,Z401,Z401⟩,⟨Z1466,Z5193,Z1466,Z1466⟩,⟨Z2212,(R Z6838 u89 89),Z2212,Z2212⟩,⟨Z3035,(R (R Z7678 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z658,Z4329,Z658,Z658⟩,⟨(R u96 Z1643 96),Z5375,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2345 u101 101),Z7028,(R Z2345 u101 101),(R Z2345 u101 101)⟩,(R u127 Z3249 127)⟩,⟨⟨Z920,Z4877,Z920,Z920⟩,⟨Z1866,Z6014,Z1866,Z1866⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z7318,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1021 83),Z4929,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1924,(R (R Z6122 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u49 Z2686 49),Z7389,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z298 u66 66),Z3719,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6721,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2888 u128 128),Z7553,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z535 u9 9),Z3934,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1523 32),Z5242,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2239,Z6899,Z2239,Z2239⟩,⟨(R Z3099 u128 128),(R Z7704 u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z707,Z4577,Z707,Z707⟩,⟨(R (R Z1736 u33 33) u50 50),Z5548,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3323⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3572,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1134,Z4946,Z1134,Z1134⟩,⟨(R Z1972 u101 101),Z6282,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2750,(R (R Z7432 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z334,Z3774,Z334,Z334⟩,⟨Z1383,Z5097,Z1383,Z1383⟩,⟨(R Z2161 u10 10),(R (R Z6767 u21 21) u85 85),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4068,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1561 96),Z5270,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6957,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3143 127),Z7750,(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨Z749,Z4739,Z749,Z749⟩,⟨(R (R Z1815 u67 67) u115 115),Z5733,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),Z7130,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3633,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1172 u21 21),Z4974,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2013,(R (R Z6457 u21 21) u85 85),Z2013,Z2013⟩,⟨(R Z2783 u114 114),(R (R Z7502 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z365,Z3831,Z365,Z365⟩,⟨(R u32 Z1431 32),Z5144,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),(R (R Z6820 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2997 u114 114),(R (R Z7659 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z634,Z4184,Z634,Z634⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5342,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2314,Z6995,Z2314,Z2314⟩,⟨Z3189,Z7795,Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4793,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,Z5954,Z1851,Z1851⟩,⟨(R u112 Z2477 112),Z7162,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3425⟩⟩,⟨⟨⟨Z269,Z3668,Z269,Z269⟩,⟨(R u96 Z1232 96),Z5006,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2829,(R Z7521 u89 89),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z497 74),Z3863,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1482,Z5198,Z1482,Z1482⟩,⟨Z2219,Z6851,Z2219,Z2219⟩,⟨Z3052,(R (R Z7682 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z667 u73 73),Z4364,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),Z5390,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2349 48),Z7036,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4909,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1870,Z6030,Z1870,Z1870⟩,⟨Z2648,(R (R Z7336 u21 21) u85 85),Z2648,Z2648⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3539,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1025 83),Z4933,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u37 Z1933 37),Z6134,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z7399 u21 21) u85 85),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,⟨(R u74 Z1347 74),Z5066,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2112,Z6729,Z2112,Z2112⟩,⟨(R u113 Z2921 113),Z7560,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z3985,Z545,Z545⟩,⟨(R u32 Z1533 32),Z5253,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),Z6931,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3103 u128 128),(R Z7720 u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z717,Z4605,Z717,Z717⟩,⟨(R (R Z1761 u66 66) u114 114),Z5611,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2402 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3327⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3589,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1140,Z4950,Z1140,Z1140⟩,⟨Z1976,(R (R Z6302 u21 21) u85 85),Z1976,Z1976⟩,⟨(R Z2759 u50 50),(R Z7439 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z341,Z3799,Z341,Z341⟩,⟨(R u83 Z1403 83),Z5110,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2167,(R (R Z6781 u21 21) u85 85),Z2167,Z2167⟩,⟨Z2975,(R (R Z7646 u21 21) u85 85),Z2975,Z2975⟩⟩,⟨⟨Z600,Z4100,Z600,Z600⟩,⟨(R u32 Z1574 32),Z5275,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3156,Z7755,Z3156,Z3156⟩⟩,⟨⟨Z764,Z4751,Z764,Z764⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u48 Z2456 48),Z7134,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3641,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u83 Z1181 83),Z4981,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2023,(R (R Z6467 u21 21) u85 85),Z2023,Z2023⟩,⟨Z2791,(R (R Z7507 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨Z379,Z3848,Z379,Z379⟩,⟨(R u96 Z1445 96),Z5157,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R (R Z6825 u21 21) u85 85),Z2193,Z2193⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7670 u21 21) u85 85),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z643 u9 9),Z4232,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),Z5355,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2328,Z7003,Z2328,Z2328⟩,⟨Z3201,Z7830,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z5981 u21 21) u85 85),Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z7169,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3433⟩⟩,⟨⟨⟨Z276,Z3680,Z276,Z276⟩,⟨(R u96 Z1241 96),Z5019,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6510 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2841,Z7527,Z2841,Z2841⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3869,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5203,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2227,Z6863,Z2227,Z2227⟩,⟨Z3060,(R (R Z7686 u21 21) u85 85),Z3060,Z3060⟩⟩,⟨⟨Z679,Z4405,Z679,Z679⟩,⟨(R u96 Z1653 96),Z5403,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z7062,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4915,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u37 Z1879 37),(R (R Z6053 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7340 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨Z153,Z3555,Z153,Z153⟩,⟨Z1031,Z4938,Z1031,Z1031⟩,⟨Z1962,Z6158,Z1962,Z1962⟩,⟨(R (R Z2731 u85 85) u101 101),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩⟩,⟨⟨(R Z321 u3 3),Z3762,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1351,Z5070,Z1351,Z1351⟩,⟨(R Z2134 u73 73),(R (R Z6736 u21 21) u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2933 113),Z7566,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4017,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z5261,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),Z6945,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3126 u57 57) u63 63),(R Z7726 u89 89),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨Z736,Z4644,Z736,Z736⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R u48 Z2408 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3333⟩⟩,⟨⟨⟨Z187,Z3614,Z187,Z187⟩,⟨(R Z1145 u85 85),Z4966,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1990 37),(R (R Z6354 u21 21) u85 85),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2769,Z7450,Z2769,Z2769⟩⟩,⟨⟨(R Z348 u67 67),Z3817,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5132,Z1413,Z1413⟩,⟨(R u74 Z2171 74),Z6796,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2982,(R (R Z7650 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,⟨(R u96 Z1599 96),Z5298,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R (R Z6978 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3166,Z7760,Z3166,Z3166⟩⟩,⟨⟨Z773,Z4762,Z773,Z773⟩,⟨Z1834,Z5764,Z1834,Z1834⟩,⟨(R u48 Z2463 48),Z7152,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3647,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R Z1198 u85 85),Z4994,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2027 u101 101),(R (R Z6474 u21 21) u85 85),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2810 u51 51),(R (R Z7511 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z385,Z3855,Z385,Z385⟩,⟨(R u96 Z1452 96),Z5178,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,(R Z6829 u89 89),Z2204,Z2204⟩,⟨(R u127 Z3026 127),(R (R Z7674 u21 21) u85 85),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z648,Z4273,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5363,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2337,Z7022,Z2337,Z2337⟩,⟨(R Z3207 u128 128),Z7849,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z905 u50 50),Z4859,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7313,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3439⟩⟩,⟨⟨⟨Z283,Z3703,Z283,Z283⟩,⟨(R u96 Z1247 96),Z5033,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6546,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2866,Z7532,Z2866,Z2866⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3874,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5212,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2231,Z6879,Z2231,Z2231⟩,⟨Z3075,(R Z7691 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z694 u10 10),Z4532,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5473,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z7072,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1005,Z4921,Z1005,Z1005⟩,⟨(R u37 Z1886 37),Z6062,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2674,Z7353,Z2674,Z2674⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38886 ok38886)
