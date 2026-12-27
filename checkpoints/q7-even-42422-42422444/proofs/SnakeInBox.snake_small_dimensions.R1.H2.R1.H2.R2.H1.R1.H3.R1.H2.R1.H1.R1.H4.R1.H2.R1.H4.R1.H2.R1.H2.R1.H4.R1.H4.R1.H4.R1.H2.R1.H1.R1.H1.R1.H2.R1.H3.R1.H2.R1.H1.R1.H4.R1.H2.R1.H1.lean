import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s39842 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3326259) (lf 286731) (lf 286731)) (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286921) (lf 725164211931660302) (lf 5973286921) (lf 5973286921)) (node (lf 136905372803241) (lf 8781397853597086302220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293082253) (lf 3195235) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142112670088899641358) (lf 7379517376979811090472) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027399313) (lf 1157559254988521498) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 8560181040999756775438) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295441555) (lf 1144001175226703902) (lf 14295441555) (lf 14295441555)) (node (lf 3825639449) (lf 8855337975369133785142) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 1071984263320944744) (lf 16711884953) (lf 16711884953)) (node (lf 68727732002907) (lf 8781388854094412939290) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983818403986) (lf 6862891440528599253016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325087) (lf 9298276037806919712880) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 9002758780282980319240) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 8781541983078813581350) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 8043555122140730982430) (lf 57727112241161) (lf 57727112241161)) (node (lf 1687756) (lf 1098966829294845966) (lf 1687756) (lf 1687756)) (node (lf 16980418765) (lf 9002956940865608237068) (lf 16980418765) (lf 16980418765))) (node (node (lf 43433863553039) (lf 3441009) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288703017) (lf 8855364989270316662824) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954113170) (lf 1098968479837356068) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104933028021) (lf 84665750994966) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087519273106) (lf 963883575726948387) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 7305541231908302716936) (lf 14967070931) (lf 14967070931)) (node (lf 1144052860663316666) (lf 7748524308352129875994) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1302559) (lf 9371846792941266337816) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 88519813021704) (lf 1564861) (lf 1564861)) (node (lf 1810649) (lf 9224317867551502254088) (lf 1810649) (lf 1810649)) (node (lf 3522833) (lf 1098987168514752562) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3490121) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 8855274911780210950174) (lf 128104447385737) (lf 128104447385737)) (node (lf 61029271330831) (lf 141300532297750) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826438324303) (lf 1125977980355657742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206245908614) (lf 3539321) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11289668611578937106466) (lf 7822230230848925761582) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 48934106587159) (lf 1157559255793827878) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711999671) (lf 891803990382395414) (lf 16711999671) (lf 16711999671))) (node (node (lf 10330573028833030774806) (lf 7895909104260166680592) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124077) (lf 8855365006862502707272) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 9224011622776840503304) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577273406) (lf 8560036937906308562980) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 5704884297) (lf 1157555955245629448) (lf 5704884297) (lf 5704884297)) (node (lf 1908965) (lf 9224011624975863758860) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 8781695123058330501190) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1812045835) (lf 3391829) (lf 1812045835) (lf 1812045835)) (node (lf 1351112876580175884) (lf 9371927861033094037534) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7583965263) (lf 747686059164614682) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788341966) (lf 9002749776382260445198) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443154597) (lf 9372026949020989390894) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 1157540566243360838) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710125068344) (lf 1126008766681628694) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 50031738740763) (lf 7822239221555506102288) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 9298122896727891165262) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 8781343808202534502408) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 8781596025174830497828) (lf 3195139) (lf 3195139))) (node (node (lf 1315079681447600162) (lf 6863008536317934354460) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 127008023060679) (lf 88520081686540) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8559982881516640485388) (lf 1908841) (lf 1908841)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 8855419025868775440412) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 747686058359308302) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063144) (lf 945832893065084940) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552966797) (lf 3342691) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 9150404808059149271080) (lf 12819226791) (lf 12819226791)) (node (lf 1522266157846528083) (lf 90163309215777) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846315731) (lf 8560235084195285319694) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345157) (lf 927836086473162787) (lf 10537345157) (lf 10537345157)) (node (lf 8120639513) (lf 9371900852629469298742) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 1099009161767583854) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243630651) (lf 7305658335394219212826) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 51129237069837) (lf 6862900447727854010392) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 88520082333708) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1044909887320375304) (lf 761945) (lf 761945)) (node (lf 3178765) (lf 8781596026274342125606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 8043564129339985739806) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436448781) (lf 1125988427059118094) (lf 5436448781) (lf 5436448781)) (node (lf 138554573095116) (lf 9224416948942327840780) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 43433863667727) (lf 3539313) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 9150539916047970631720) (lf 7583703081) (lf 7583703081)) (node (lf 7852433491) (lf 91270270042150) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618513076) (lf 1071941381091704854) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30238650343447) (lf 1135024762163740707) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624193450011) (lf 9298113878533520130106) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356763) (lf 9002641686692668473352) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084829) (lf 8560235090792355086362) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 34636696870927) (lf 9372080980121890029592) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 747686057956655112) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 9003083039456151584776) (lf 1777873) (lf 1777873)) (node (lf 3293463) (lf 1098993765584617522) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 7600959365160463040542) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448519) (lf 127550328414230) (lf 14027448519) (lf 14027448519)) (node (lf 13503521126143666798638) (lf 7305604285601620901902) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 927837191354310790) (lf 3277179) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656897046) (lf 141300532297778) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16309215415) (lf 1098969576328445974) (lf 16309215415) (lf 16309215415))) (node (node (lf 14563877001) (lf 7379409277394614468624) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 8855392028460266979400) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 891787497707847688) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 891802890870865956) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319071) (lf 9371657643955939688476) (lf 1319071) (lf 1319071)) (node (lf 21743960136) (lf 1157559253780561928) (lf 21743960136) (lf 21743960136)) (node (lf 1876133) (lf 76969169567756) (lf 1876133) (lf 1876133)) (node (lf 3522845) (lf 9224444002425929318470) (lf 3522845) (lf 3522845)))) (node (node (node (lf 15944059559947) (lf 3539287) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992677) (lf 7379472340983537303592) (lf 12684992677) (lf 12684992677)) (node (lf 5436448785) (lf 891801247240732698) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712428351662) (lf 7748380186566983991310) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 79724190736521) (lf 927820693310300176) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680295) (lf 9298059832039456702516) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 1098987171535028294) (lf 8120901705) (lf 8120901705)) (node (lf 16712114393) (lf 1126015363751493654) (lf 16712114393) (lf 16712114393))) (node (node (lf 10404369013426501156891) (lf 8043618164838932889616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341815) (lf 9372062995410194464846) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 738665109035188232) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 9224416962136467374116) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 7379535384781250838556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865450695) (lf 1044923633632083980) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66527500509225) (lf 6125057699778824273932) (lf 66527500509225) (lf 66527500509225)) (lf 3457321)))) (node (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999046) (lf 9372026939125384740892) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874766045382) (lf 891801246435426318) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9150666052578913616040) (lf 1125976880844259340) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828892453732493) (lf 3342697) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040583343) (lf 8043618178033072422952) (lf 16040583343) (lf 16040583343)) (node (lf 120410953392339) (lf 891802896977936420) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 8781695092272004923406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295441541) (lf 927840484519739427) (lf 14295441541) (lf 14295441541)) (node (lf 16711622839) (lf 9372026953419035902006) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 1126034058066739316) (lf 67626341195803) (lf 67626341195803)) (node (lf 13946297033705294348346) (lf 9002758790178584969242) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10537361549) (lf 6715371531134182948888) (lf 10537361549) (lf 10537361549)) (node (lf 516145) (lf 134151224172660) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 7748524298456525225992) (lf 1056849) (lf 1056849)) (node (lf 3211535) (lf 9003056034351061729318) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188972293469110281) (lf 3162439) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 92919941079177) (lf 7379517371482252951582) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 141297579147286) (lf 14027432077) (lf 14027432077)) (node (lf 138553767592108) (lf 738668406630432782) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 87420906365063) (lf 3342709) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 9372026945722454507560) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 945847192018108454) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040562678857908) (lf 90163309215766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1252030385236410391) (lf 5829855753602429288464) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107355) (lf 9298140900131284402234) (lf 12685107355) (lf 12685107355)) (node (lf 16846119067) (lf 6051171642093026263048) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227422780) (lf 8781695098869074690074) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52228882882575) (lf 6641539521041959993372) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 891801246032773128) (lf 2105533) (lf 2105533)) (node (lf 1712289) (lf 6051171644292049518604) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 1126027458379579442) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261243017) (lf 3440975) (lf 110512261243017) (lf 110512261243017)) (node (lf 1425580) (lf 8043699237328807100446) (lf 1425580) (lf 1425580)) (node (lf 16040714439) (lf 141303216979990) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 9002704740385986658318) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 9150485876150976970798) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384967) (lf 127552006717490) (lf 14564384967) (lf 14564384967)) (node (lf 15503909047) (lf 127550328553494) (lf 15503909047) (lf 15503909047))) (node (node (lf 1269787) (lf 8043492064049366286352) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 9372026963314640552008) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 1098953083653898248) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 1098968476816916516) (lf 1056889) (lf 1056889))) (node (node (lf 303139) (lf 6862963500321660567580) (lf 303139) (lf 303139)) (node (lf 1468220762757857351) (lf 76968028717068) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257863) (lf 1071933684510277644) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 9224416987425234813010) (lf 3195173) (lf 3195173)))) (node (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548461) (lf 8043564134837543878696) (lf 1548461) (lf 1548461)) (node (lf 14027448525) (lf 1044923634571608090) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323012656) (lf 9224119712466432475150) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252850316) (lf 918817891967852568) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437260579666835849238) (lf 9150666023434607001652) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384969) (lf 1044950573076250706) (lf 14564384969) (lf 14564384969)) (node (lf 16711884985) (lf 1099009158747635734) (lf 16711884985) (lf 16711884985))) (node (node (lf 102814874558611) (lf 7896107262643771342864) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 9372081013107238862932) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 8781388844198808289288) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 891803990382493734) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682362613892) (lf 8855274910680699322396) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575865442438) (lf 1098966829160628236) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789404841) (lf 8560027917512914272268) (lf 132506789404841) (lf 132506789404841)) (lf 3457325)))) (node (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 6862945487022662680606) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1157552657113350158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175112365) (lf 9002902897670079692812) (lf 16175112365) (lf 16175112365))) (node (node (lf 25839664226315) (lf 3309935) (lf 25839664226315) (lf 25839664226315)) (node (lf 8781505959783715618958) (lf 7896107275837910876200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1089990970954121427) (lf 1044925284308811812) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028083) (lf 9224443971639603740686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295670941) (lf 1144014369366392867) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 8855337977568157040698) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 5682227753418909384712) (lf 14832853203) (lf 14832853203)) (node (lf 139105067032763) (lf 1044919782925025306) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684861581) (lf 7527091320773662916632) (lf 12684861581) (lf 12684861581)) (node (lf 466993) (lf 639585916092006408) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 9224263824355973709832) (lf 1827033) (lf 1827033)) (node (lf 3408145) (lf 9224471006431507546150) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083657228297) (lf 3293511) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 128105521160359) (lf 7527109338470707314718) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432077) (lf 141298384551958) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929839) (lf 945833992576483342) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96217938911367) (lf 3424633) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 16443482325) (lf 1157552658723962918) (lf 16443482325) (lf 16443482325)) (node (lf 17114800359) (lf 1071946878649925654) (lf 17114800359) (lf 17114800359))) (node (node (lf 1253401) (lf 6641530507245635469328) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 9372026955618059157562) (lf 16845856923) (lf 16845856923)) (node (lf 6241869901) (lf 7748272096877392019464) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345000124) (lf 9224470999834437779482) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619609754) (lf 7526983236581629083676) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1450145) (lf 1157540562082611208) (lf 1450145) (lf 1450145)) (node (lf 1892581) (lf 7748272099076415275020) (lf 1892581) (lf 1892581)) (node (lf 3195163) (lf 8560235114981610897478) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793297612932) (lf 3227987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 8043744273325080887326) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 141303619682326) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452495) (lf 7305649321597894688782) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175837705) (lf 3539325) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 9150512897748741242926) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038151) (lf 141303619682354) (lf 14967038151) (lf 14967038151)) (node (lf 1117025763931635894) (lf 945864778902454294) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 50029725442059) (lf 7379472327789397770256) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091067) (lf 9372026965513663807564) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 693629112761401352) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 8781541981979301953572) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 7379481341585722294300) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 738678858970333196) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040911015) (lf 6125012663782550487052) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 9003083092232709718120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9887797112474236461066) (lf 3490145) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 61026184060967) (lf 9371729708147047514152) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432137) (lf 1157555956453589018) (lf 14027432137) (lf 14027432137)) (node (lf 16175145137) (lf 1071934784022134798) (lf 16175145137) (lf 16175145137))) (node (node (lf 1728659) (lf 927828389891694622) (lf 1728659) (lf 1728659)) (node (lf 1515577) (lf 8043618185729653817398) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 1098993766457311314) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 738675004639838234) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 9372062961325334003728) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341871) (lf 9298239996915272777818) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 7305658325498614562824) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 1098969576328544294) (lf 3514795) (lf 3514795))) (node (node (lf 10846928735012546469922) (lf 7527172387765978988572) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047028807) (lf 1157562552583929868) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 747674507313201164) (lf 132506789388457) (lf 132506789388457)) (lf 3162419))))) (node (node (node (node (node (lf 17314365450) (lf 3375413) (lf 17314365450) (lf 17314365450)) (node (lf 96218610196615) (lf 8043708243428550230044) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028745) (lf 693632416597884942) (lf 7047028745) (lf 7047028745)) (node (lf 132506789159081) (lf 9002758782482003574796) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 7600878305864728363048) (lf 11879702695) (lf 11879702695)) (node (lf 16174948497) (lf 1125988427864424474) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 8781541969884674048014) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990675) (lf 837761893560287267) (lf 12147990675) (lf 12147990675)) (node (lf 8120639541) (lf 9150485880549023481910) (lf 8120639541) (lf 8120639541)) (node (lf 9150562459341049888920) (lf 1157555961688080488) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732002875) (lf 9002749782979330211866) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952621714) (lf 7379400274593406222360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 9224119709167897591816) (lf 778329) (lf 778329)) (node (lf 3293449) (lf 9002902911963730853926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 6862972508620426952734) (lf 26940786647049) (lf 26940786647049)) (node (lf 1786060) (lf 1098956383061966862) (lf 1786060) (lf 1786060)) (node (lf 16980418733) (lf 9224317869750525509644) (lf 16980418733) (lf 16980418733))) (node (node (lf 25840603750411) (lf 3457393) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288702993) (lf 9150512894450206359592) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 1157559255659610148) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 891797393312530454) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087250788484) (lf 1080977167783411747) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 67624059232307) (lf 9150512904345811009594) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003676356819) (lf 7748263089678137262088) (lf 138003676356819) (lf 138003676356819)) (node (lf 1135045111048782010) (lf 8560181047596826542106) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 17044242358287) (lf 7896134288639582126104) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 141296371154952) (lf 1564857) (lf 1564857)) (node (lf 1810641) (lf 8781695088973470040072) (lf 1810641) (lf 1810641)) (node (lf 3211543) (lf 1126008766681628722) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187370119) (lf 3539273) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 9150422816960100646942) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322848423588720590862) (lf 115454224113686) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826438324271) (lf 6051225688587089690638) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927828394321764486) (lf 3187075) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1378131176279400482) (lf 8043591159733843034158) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 52232641470535) (lf 1125991177113255974) (lf 52232641470535) (lf 52232641470535)) (node (lf 16711868599) (lf 945847186716147734) (lf 16711868599) (lf 16711868599))) (node (node (lf 84628054252200188107210760) (lf 8043483056850111528976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 9150512912042392404040) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 693629111150755848) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 8781397866791225835556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 178126521466952) (lf 1098953083653988360) (lf 178126521466952) (lf 178126521466952)) (node (lf 16443580645) (lf 693631310174011404) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 9003056051943247773766) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1812062219) (lf 3424597) (lf 1812062219) (lf 1812062219)) (node (lf 11879686309) (lf 9372026940224896368670) (lf 11879686309) (lf 11879686309)) (node (lf 5436465169) (lf 1157516374034399258) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788341934) (lf 9224110705267177717774) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 82209907429036952849072140) (lf 711647908310794256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 9372080992216517935150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 1044943976006484038) (lf 5973401625) (lf 5973401625)) (node (lf 13872528070709319761976) (lf 1044950569250865174) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 50031738707979) (lf 8855256889685120040976) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 9371909873022863589454) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 9002704737087451774984) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 9224317882944665042980) (lf 3219847) (lf 3219847))) (node (node (lf 1315079681447624741) (lf 7379517370382741323804) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 891801246301208588) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 8781343810401557757964) (lf 66528037642313) (lf 66528037642313)) (lf 3326247)))) (node (node (node (node (lf 9798992004) (lf 3359031) (lf 9798992004) (lf 9798992004)) (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 1157516373229092878) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 1044912086343630860) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774704907479523460) (lf 3178857) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 9371765736944066543656) (lf 11745419407) (lf 11745419407)) (node (lf 185823237144659) (lf 90170758414372) (lf 185823237144659) (lf 185823237144659)) (node (lf 2007157) (lf 8781596013080202592270) (lf 2007157) (lf 2007157))) (node (node (lf 12147990681) (lf 963864884028997667) (lf 12147990681) (lf 12147990681)) (node (lf 12416639157) (lf 9371909859828724056118) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 1099009159620100206) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 7748380193164053757978) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478020867438799962124) (lf 7379409281792660979736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325167) (lf 10805583894) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 1071931485487251464) (lf 761937) (lf 761937)) (node (lf 3244301) (lf 9002956955159259398182) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 7379508364282998194206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6241755149) (lf 1125977980826238990) (lf 6241755149) (lf 6241755149)) (node (lf 138554573095084) (lf 9003083041655174840332) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 9961593097067841052682) (lf 3178869) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7583703057) (lf 9298113868637915480104) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 141298384650278) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618382004) (lf 1098962979258581014) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47830836387863) (lf 1144031961552699427) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 9371900854828492554298) (lf 67623924949019) (lf 67623924949019)) (node (lf 16846119123) (lf 9224002615577585745928) (lf 16846119123) (lf 16846119123)) (node (lf 14020102025499227619420) (lf 8781596019677272358938) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882915343) (lf 6198817663272125448220) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 1157516372826439688) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 9224443968341068857352) (lf 2105561) (lf 2105561)) (node (lf 3326231) (lf 1126015363751493682) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 7896107270340352737310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040730831) (lf 127554154201110) (lf 16040730831) (lf 16040730831)) (node (lf 13503584177088541343790) (lf 7748326143371455447054) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1187857) (lf 3342715) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 8043618181331607306286) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996333166656798742) (lf 115459526115378) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 17114652887) (lf 1125991174495322134) (lf 17114652887) (lf 17114652887))) (node (node (lf 14564139161) (lf 7526983229984559317008) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 9371900862525073948744) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 945830694041600008) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 945846087204618276) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 6862945485923151052828) (lf 1319069) (lf 1319069)) (node (lf 21743960140) (lf 1125988426656464904) (lf 21743960140) (lf 21743960140)) (node (lf 16443547813) (lf 891789696731103244) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 9224471024023693590598) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 11611185293) (lf 7379481348182792060968) (lf 11611185293) (lf 11611185293)) (node (lf 7583965257) (lf 1157533966220705818) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 8560036925811680657422) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015049) (lf 954842291477176336) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680279) (lf 9371846808334429126708) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 1157559257941311558) (lf 5973286937) (lf 5973286937)) (node (lf 16712114361) (lf 1071984262045827094) (lf 16712114361) (lf 16712114361))) (node (node (lf 10404369013426366930954) (lf 9297996761853464100880) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 9372081009808703979598) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 7305649318299359805448) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 9003083054849314373668) (lf 3293443) (lf 3293443))) (node (node (lf 810742502202318980) (lf 7527109337371195686940) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 963883583378350214) (lf 1071945231396356108) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1621357445551554600) (lf 738667308058443788) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506473)))) (node (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 9372062967922403770396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211819656) (lf 945844441963970574) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8255299691) (lf 7748524300655548481548) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828892453707908) (lf 3211631) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452239) (lf 8855274917277769089064) (lf 16040452239) (lf 16040452239)) (node (lf 133605092925651) (lf 1157533966891794468) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 9003056021156922195982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670937) (lf 963869282075574307) (lf 14295670937) (lf 14295670937)) (node (lf 12416622761) (lf 9372062982216054931510) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 1157562559563251828) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306040904549089338) (lf 9224119719063502241818) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 12684861595) (lf 7379454317788934766616) (lf 12684861595) (lf 12684861595)) (node (lf 1056831) (lf 137449759055994) (lf 1056831) (lf 1056831)) (node (lf 663585) (lf 8560181037701221892104) (lf 663585) (lf 663585)) (node (lf 3244303) (lf 9224416963235979001894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989885655154697) (lf 3211591) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 128104447402149) (lf 8043600158137004769310) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810637) (lf 90170758299670) (lf 1810637) (lf 1810637)) (node (lf 1957999) (lf 747675606019391502) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686383) (lf 9372062974519473537064) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 1157540564095877158) (lf 14832804051) (lf 14832804051)) (node (lf 17114800371) (lf 891802890870751254) (lf 17114800371) (lf 17114800371))) (node (node (lf 1252047977422454807) (lf 7379382255796850196496) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845873339) (lf 9371927876426256826426) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675162) (lf 6124958618387998687240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498824769596) (lf 9003056027753991962650) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664369572614550798350) (lf 6715326497336932417564) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 891787501667663880) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 6124958620587021942796) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473689) (lf 1099009158747635762) (lf 3473689) (lf 3473689)))) (node (node (node (lf 6198790635083801870468) (lf 3457359) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1523884) (lf 7896134291938117009438) (lf 1523884) (lf 1523884)) (node (lf 13893165199) (lf 134148203487254) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735759) (lf 9224065669270903930894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175854089) (lf 3441021) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950966136882) (lf 9371846805035894243374) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631495) (lf 141302814277682) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661036179670) (lf 130849266090006) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 17044376608779) (lf 6420223621556246741008) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107381) (lf 9372062992111659581512) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1125974681820774408) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 1125990074983792676) (lf 1056881) (lf 1056881))) (node (node (lf 319523) (lf 8043555121041219354652) (lf 319523) (lf 319523)) (node (lf 1468220762757857351) (lf 88520081457164) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257831) (lf 1098955282677153804) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 9003083080138081812562) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417357) (lf 8855220874082240544808) (lf 1417357) (lf 1417357)) (node (lf 14027448521) (lf 1044919784603189274) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 891790796242960398) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252850312) (lf 927827290380066844) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639143) (lf 9372026952319524274228) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 1157552661676752978) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 1126030756914511894) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073885339) (lf 9298059812248247402512) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 9372026971011221946454) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 9002749773083725561864) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 945847186716246054) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049348) (lf 9150422815860589019164) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 1098955283550339084) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 8781388846397831544844) (lf 136904835915945) (lf 136904835915945)) (lf 3506477)))) (node (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766045320) (lf 1071945231530573838) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16980517069) (lf 9224263826554996965388) (lf 16980517069) (lf 16980517069))) (node (node (lf 43431850270731) (lf 3342703) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288719405) (lf 8043681228427855724584) (lf 3288719405) (lf 3288719405)) (node (lf 981902380739747986) (lf 1157552658589745188) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664576213) (lf 9224470993237368012814) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670917) (lf 963872580610506787) (lf 14295670917) (lf 14295670917)) (node (lf 16711622825) (lf 9150485882748046737466) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 6051162634893771505672) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578660539) (lf 1071941381091901466) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14832345229) (lf 9371765728147973521432) (lf 14832345229) (lf 14832345229)) (node (lf 1056825) (lf 725157614459142152) (lf 1056825) (lf 1056825)) (node (lf 1827025) (lf 8560235080896750436360) (lf 1827025) (lf 1827025)) (node (lf 3440913) (lf 945864778902454322) (lf 3440913) (lf 3440913)))) (node (node (node (lf 84122371432583) (lf 3342663) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 7600896314765679738910) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738445) (lf 10804936726) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 1044913185855029262) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879653521) (lf 9150485875051465343020) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 1071947981584711718) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114800343) (lf 1098968476816801814) (lf 17114800343) (lf 17114800343))) (node (node (lf 31337759301641) (lf 6862891436130552741904) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065261210) (lf 9372062984415078187066) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 8559928836122088685576) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 747687701452734500) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 7600770212876601507868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 1044923633363648520) (lf 2105521) (lf 2105521)) (node (lf 1990885) (lf 8559928838321111941132) (lf 1990885) (lf 1990885)) (node (lf 3244315) (lf 8781596043866528170054) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454317793767399558) (lf 3277139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068316686594672459788) (lf 8855419026968287068190) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781650092566125265038) (lf 137449758998550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452463) (lf 7748371179367729233934) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443187381) (lf 9150539919346505515054) (lf 16443187381) (lf 16443187381)) (node (lf 999917878962176198) (lf 137449758998578) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144050660230742198) (lf 1044943972181000214) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 50031738724379) (lf 7379508356586416799760) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9372062994310682837068) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 7305604282303086018568) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 9002902910864219226148) (lf 2105585) (lf 2105585))) (node (node (lf 10773132750418941878306) (lf 8043564128240474112028) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393167559) (lf 1157515273583230988) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 693631311784656908) (lf 1892551) (lf 1892551)) (node (lf 3211559) (lf 9224444021117626990696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9887797121270329483274) (lf 3514795) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34637770711055) (lf 7822230227550390878248) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948557) (lf 1098962979258638362) (lf 16174948557) (lf 16174948557)) (node (lf 16174948529) (lf 1098956382189010958) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161240211) (lf 963857187447529502) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 8855274924974350483510) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 1157559258746617938) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979499) (lf 7305649328194964455450) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 837756402579759250) (lf 9372080975723843518480) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341855) (lf 9372026973210245202010) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 7748380183268449107976) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1125991174495420454) (lf 3547567) (lf 3547567))) (node (node (lf 1324083581899038754) (lf 7896107269240841109532) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4899528713) (lf 78067540344846) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899561) (lf 7305658327697637818380) (lf 136904835899561) (lf 136904835899561)) (lf 3195187))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 8043735265026314502172) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 738678859104550926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 9224119711366920847372) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552868493) (lf 3260771) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702671) (lf 7896026211044618059816) (lf 11879702671) (lf 11879702671)) (node (lf 1728595) (lf 747687708901818404) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 9002902898769591320590) (lf 2056435) (lf 2056435))) (node (node (lf 14295474323) (lf 963862685005709347) (lf 14295474323) (lf 14295474323)) (node (lf 3825541145) (lf 9371846809433940754486) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1157559260223012968) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 9224110711864247484442) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9372081028500401651824) (lf 12819292335) (lf 12819292335)) (node (lf 778321) (lf 891787497708077064) (lf 778321) (lf 778321)) (node (lf 3326217) (lf 9224263840848648126502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 891803995215036551) (lf 3178821) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 57727649128485) (lf 7379481342685233922078) (lf 57727649128485) (lf 57727649128485)) (node (lf 1786062) (lf 1157559254183215118) (lf 1786062) (lf 1786062)) (node (lf 15369609389) (lf 8781695091172493295628) (lf 15369609389) (lf 15369609389))) (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 7583703085) (lf 9298086847040151207976) (lf 7583703085) (lf 7583703085)) (node (lf 5973385299) (lf 1125990077601628196) (lf 5973385299) (lf 5973385299)) (node (lf 139104664461525) (lf 945840589646282774) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087519223940) (lf 1144027563506122787) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 67624059232283) (lf 8043735281518988918842) (lf 67624059232283) (lf 67624059232283)) (node (lf 16846151899) (lf 8559919828922833928200) (lf 16846151899) (lf 16846151899)) (node (lf 1144052310303523002) (lf 9002902905366661087258) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 34636696870935) (lf 9372026936926361485336) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 725164211529007112) (lf 1564849) (lf 1564849)) (node (lf 2105565) (lf 9003056017858387312648) (lf 2105565) (lf 2105565)) (node (lf 3227927) (lf 1044950569250865202) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110512261111943) (lf 3391821) (lf 110512261111943) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 9297996769550045495326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322920488879407095822) (lf 115459526115350) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 61030076637231) (lf 6125012664882062114830) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 927837190414786694) (lf 3219847) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1378133375302656034) (lf 9297969756748374245422) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 52232641470487) (lf 1157562554328760358) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114751191) (lf 1044926379994693654) (lf 17114751191) (lf 17114751191))) (node (node (lf 10330573028833030774792) (lf 6198817656675055681552) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 9298086864632337252424) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 738665108095549448) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002892771967038) (lf 9002758795676143108132) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 178126521466952) (lf 1098966828892192776) (lf 178126521466952) (lf 178126521466952)) (node (lf 15638241445) (lf 738667307118805004) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 9224416980828165046342) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1197971795471335435) (lf 3359063) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 11879686285) (lf 9372062969021915398174) (lf 11879686285) (lf 11879686285)) (node (lf 5436448841) (lf 88521021210650) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317645164718) (lf 747675606824828942) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 82209907429036952849072136) (lf 756683904920084496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 9371765743541136310324) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1157552660871446598) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 1071972167417741334) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404224882845128286218) (lf 9371765723749927010320) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 9150666037728258162766) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 9224065665972369047560) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 8781695104366632828964) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 8043600157037493141532) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 945844441829752844) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 9002704739286475030540) (lf 66528037642281) (lf 66528037642281)) (lf 3375401)))) (node (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531660455) (lf 9298140883638609985564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147913) (lf 88520215904270) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 1071933684510507020) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918820095555379332) (lf 3211625) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 7379535391378320605224) (lf 16040452263) (lf 16040452263)) (node (lf 185823505580115) (lf 90168610930724) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867093) (lf 9002956941965119864846) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474329) (lf 927837185984806947) (lf 14295474329) (lf 14295474329)) (node (lf 12416639145) (lf 9150666024534118629430) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195859) (lf 1157559260625666158) (lf 67626341195859) (lf 67626341195859)) (node (lf 67627146502203) (lf 8560036932408750424090) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10478164998020239958042) (lf 7895918115857467949080) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516157) (lf 141302814277665) (lf 516157) (lf 516157)) (node (lf 729169) (lf 1098953083654127624) (lf 729169) (lf 729169)) (node (lf 3293453) (lf 9224317884044176670758) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 8043591150937750011934) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1495245659191222284) (lf 1157562552718147598) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 131956697825452) (lf 9224470992137856385036) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 9961593105863934074890) (lf 3277173) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879702701) (lf 8855419032465845207080) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 891803996489564198) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150688575524852891828) (lf 1125984577425457174) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47832447000599) (lf 1144046255204073507) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455804051482) (lf 8855419042361449857082) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14698569883) (lf 639585915353808904) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619388) (lf 9002956948562189631514) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 52231030431771) (lf 6346391615862070296604) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 88519813251080) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 9224470989938833129480) (lf 1777825) (lf 1777825)) (node (lf 3375385) (lf 1071984262045827122) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187435657) (lf 3539277) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 8043681222930297585694) (lf 12550791341) (lf 12550791341)) (node (lf 14027448463) (lf 141302814277654) (lf 14027448463) (lf 14027448463)) (node (lf 13503584176538449985582) (lf 8559982882616152113166) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 7600959373956556062766) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 141301337702450) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114652855) (lf 108856349179926) (lf 17114652855) (lf 17114652855))) (node (node (lf 119309428007049) (lf 7600770206279531741200) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 9371909869724328706120) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 1044909887320145928) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 1044925280483164196) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 7379454319987958022172) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 725157614727577612) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 945832893064855564) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 8781695129655400267858) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143932939) (lf 3539291) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417381) (lf 7600842277067709333544) (lf 1417381) (lf 1417381)) (node (lf 5436416017) (lf 945844442769276954) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913489) (lf 8781397854696597929998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059465) (lf 963849490866135056) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 9371864822732938641460) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 1126008769299300422) (lf 8120901657) (lf 8120901657)) (node (lf 16712016089) (lf 1099005860212703254) (lf 16712016089) (lf 16712016089))) (node (node (lf 10404369013426501148682) (lf 9371783738148436525072) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 9150666041026793046100) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 7748371176069194350600) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 9224443983734231646244) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682631073957) (lf 7600896313666168111132) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035941177416278150) (lf 1157555955514064908) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621361843598065704) (lf 7305649320498383061004) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522857)))) (node (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 1157540562485264398) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980517093) (lf 8560181039900245147660) (lf 16980517093) (lf 16980517093))) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 9150422822457658785832) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410819158163) (lf 945846092506480676) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675405039931916340) (lf 9224416950041839468558) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12147990661) (lf 918834384642424867) (lf 12147990661) (lf 12147990661)) (node (lf 12416622745) (lf 9372080996614564446262) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287955625000986) (lf 5239505895649074839560) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140204713140467) (lf 891797393312727066) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14832345243) (lf 7379481339386699038744) (lf 14832345243) (lf 14832345243)) (node (lf 499769) (lf 725156514947497992) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 8781541966586139164680) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293455) (lf 9003083055948826001446) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188989886728896521) (lf 3227975) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318121824393) (lf 9371765731446508404766) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 141298250317846) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574827) (lf 78068681195534) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113809185431687) (lf 3375481) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686313) (lf 9372080988917983051816) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 1044926383820439590) (lf 16443416787) (lf 16443416787)) (node (lf 16712098007) (lf 945846087204503574) (lf 16712098007) (lf 16712098007))) (node (node (lf 1252047979033067543) (lf 7895891089861657165840) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325083) (lf 9150666026733141884986) (lf 12819325083) (lf 12819325083)) (node (lf 1810525) (lf 639585917232857096) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 9224416956638909235226) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550765582) (lf 6862900449926877265948) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 1157533965012746248) (lf 1515681) (lf 1515681)) (node (lf 876579) (lf 639588116256112652) (lf 876579) (lf 876579)) (node (lf 3490073) (lf 1126030756914511922) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379382255801213173892) (lf 3162451) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1523886) (lf 8043708244528061857822) (lf 1523886) (lf 1523886)) (node (lf 16040845519) (lf 134151224066070) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 6125057700878335901710) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361898505) (lf 3473789) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 7896134300734210031662) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967038163) (lf 141303216980018) (lf 14967038163) (lf 14967038163)) (node (lf 1144050661036179638) (lf 134148203626518) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 32437673631771) (lf 6715371526736136437776) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 9372081006510169096264) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 6051225685288554807304) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 7748524313849688014884) (lf 2105599) (lf 2105599))) (node (node (lf 417827) (lf 9297933718055750565916) (lf 417827) (lf 417827)) (node (lf 179225630408775) (lf 725164211797442572) (lf 179225630408775) (lf 179225630408775)) (node (lf 1958119) (lf 1125976880844029964) (lf 1958119) (lf 1958119)) (node (lf 3309861) (lf 9224444009022999085138) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185293) (lf 9150368779262130241576) (lf 11611185293) (lf 11611185293)) (node (lf 16174948559) (lf 1157552657918656538) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161131920359472) (lf 945833992576712718) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252833928) (lf 783713199668355102) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 9372062981116543303732) (lf 12819292327) (lf 12819292327)) (node (lf 14564384921) (lf 1071972170840522834) (lf 14564384921) (lf 14564384921)) (node (lf 136905641107641) (lf 1126034055449444374) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120407194820755) (lf 9371846788543219826704) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341879) (lf 9372062999808240975958) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 9224110701968642834440) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 1044926379994791974) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1157559254048997388) (lf 5436416071) (lf 5436416071)) (node (lf 128108608430249) (lf 9002749775282748817420) (lf 128108608430249) (lf 128108608430249)) (lf 3522861)))) (node (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 8043537107742221467678) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537165) (lf 1157555955648282638) (lf 14698537165) (lf 14698537165)) (node (lf 16980517037) (lf 8560235083095773691916) (lf 16980517037) (lf 16980517037))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 8855337967672552390696) (lf 3288719377) (lf 3288719377)) (node (lf 1089988771796639890) (lf 1071946882073083940) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664576181) (lf 738675003700232214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733705035399300) (lf 927853678659469347) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711622809) (lf 8043699252721969889338) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 6124949611188743929864) (lf 16846135515) (lf 16846135515)) (node (lf 1144052860663513306) (lf 1098962979258777626) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14832607389) (lf 8043618169236979400728) (lf 14832607389) (lf 14832607389)) (node (lf 1056817) (lf 639585922534457352) (lf 1056817) (lf 1056817)) (node (lf 2105567) (lf 8781596009781667708936) (lf 2105567) (lf 2105567)) (node (lf 3457297) (lf 1044943972181000242) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 7896044219945569435678) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 17247387670) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 1071934784021905422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198697607) (lf 3473785) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686353) (lf 9372026947921477763116) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1157555957258895398) (lf 1761367) (lf 1761367)) (node (lf 17114800311) (lf 1125990074983677974) (lf 17114800311) (lf 17114800311))) (node (node (lf 10330428900450345598984) (lf 7379400270195359711248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 9372080998813587701818) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 8781289765007005958152) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663455) (lf 7305658340891777351716) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 999903581619609742) (lf 7822131141761518780444) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105505) (lf 1157552656710696968) (lf 2105505) (lf 2105505)) (node (lf 1990887) (lf 8781289767206029213708) (lf 1990887) (lf 1990887)) (node (lf 3277083) (lf 9002956972751445442630) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793767399556) (lf 3293523) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351112876781576228) (lf 9150566932148176764958) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5436465229) (lf 141304022384662) (lf 5436465229) (lf 5436465229)) (node (lf 131407143362735) (lf 8560027918612425900046) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058213) (lf 9298113871936450363438) (lf 12685058213) (lf 12685058213)) (node (lf 5973401685) (lf 141304022384690) (lf 5973401685) (lf 5973401685)) (node (lf 1144047361695858870) (lf 1071965570347876374) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 32437673615371) (lf 7379517363785671557136) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685058205) (lf 9372081008709192351820) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 7748326140072920563720) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 9224263839749136498724) (lf 3162371) (lf 3162371))) (node (node (lf 1315075283132653602) (lf 6862999529118679597084) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 127007486189767) (lf 747686058225090572) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892519) (lf 7305604284502109274124) (lf 1892519) (lf 1892519)) (node (lf 3227943) (lf 9224471042715391262824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9887797121271134789642) (lf 3539297) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 61027123585063) (lf 8855247895680004816936) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027432081) (lf 1098966830100152346) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 1125977980355887118) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10537345171) (lf 981871586225446942) (lf 10537345171) (lf 10537345171)) (node (lf 3825655833) (lf 9371783759039157452854) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1126015366369067090) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 7748371185964799000602) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615122) (lf 5829873772398985314328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325111) (lf 9372063002007264231514) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 8560036922513145774088) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 7748524314949199642662) (lf 3383707) (lf 3383707))) (node (node (lf 1324087979945549858) (lf 8043681221830785957916) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 57729259986953) (lf 88520215674894) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 7748380185467472363532) (lf 128108474212521) (lf 128108474212521)) (lf 3277107))))) (node (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 8043744272225569259548) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 1157515273717448718) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 891789696731332620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 8855256902879259574312) (lf 16040468655) (lf 16040468655)) (node (lf 50033618231379) (lf 1157516374705487908) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990867) (lf 9224263827654508593166) (lf 1990867) (lf 1990867))) (node (node (lf 14295670931) (lf 1116985074618007587) (lf 14295670931) (lf 14295670931)) (node (lf 8120639529) (lf 8855364996966898057270) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978131) (lf 1157562558757945448) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243630683) (lf 747682203894595610) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 33537051025421) (lf 8043483061248158040088) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 9372081032898448162936) (lf 17114325175) (lf 17114325175)) (node (lf 1056863) (lf 945830694041829384) (lf 1056863) (lf 1056863)) (node (lf 3358987) (lf 8560235097389424853030) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 7895990176750040891422) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1125977980355747854) (lf 1679437) (lf 1679437)) (node (lf 16980222125) (lf 9003056020057410568204) (lf 16980222125) (lf 16980222125))) (node (node (lf 43433863536651) (lf 3506545) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288670225) (lf 8855392010868080934952) (lf 3288670225) (lf 3288670225)) (node (lf 6241820755) (lf 1157562554194542628) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040563618513108) (lf 1044919782924828694) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087519273092) (lf 1080981565829988387) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 34638576115739) (lf 9150539925943575281722) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070875) (lf 8781280757807751200776) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 9224263834251578359834) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 9372062965723380514840) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 738678858701897736) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 9224416946743304585224) (lf 1810593) (lf 1810593)) (node (lf 3277079) (lf 1071972167417741362) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499205) (lf 3440973) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034123428) (lf 9371783745845017919518) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929432590) (lf 141301337702422) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 693632411296284686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837191354318991) (lf 3244411) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1378133375436873762) (lf 9371756733043346669614) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 47834326425623) (lf 108862456250418) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114751159) (lf 1071947978161569814) (lf 17114751159) (lf 17114751159))) (node (node (lf 12416393353) (lf 6862900443329807499280) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 9371873840927309676616) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 74770146312200) (lf 6241755165) (lf 6241755165)) (node (lf 17114816751) (lf 9224119724561060380708) (lf 17114816751) (lf 17114816751))) (node (node (lf 270353) (lf 9297870667660967264284) (lf 270353) (lf 270353)) (node (lf 21743894600) (lf 1098953084527083528) (lf 21743894600) (lf 21743894600)) (node (lf 2007269) (lf 747674506507763724) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 9003083073541012045894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 9372080983420424912926) (lf 1450157) (lf 1450157)) (node (lf 7583965261) (lf 141297579343898) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788145326) (lf 7305658328797149446158) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82209907429036952849055752) (lf 783705503086960656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772796967) (lf 8043618184630142189620) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 1157555959406379078) (lf 5973385241) (lf 5973385241)) (node (lf 16712114409) (lf 1098993765584617494) (lf 16712114409) (lf 16712114409))) (node (node (lf 10404368998033204142090) (lf 7379535378184181071888) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564735) (lf 9372026966613175435342) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 6125057697579801018376) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 9003056033251550101540) (lf 3260675) (lf 3260675))) (node (node (lf 125905692598437) (lf 9371765730346996776988) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151111) (lf 1157540562351046668) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129453998121) (lf 9224065668171392303116) (lf 62129453998121) (lf 62129453998121)) (lf 3424553)))) (node (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 9371927859933582409756) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906121) (lf 141296774037518) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579047833768) (lf 1098955282677383180) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226767) (lf 7600896320263237877800) (lf 12819226767) (lf 12819226767)) (node (lf 185823505596499) (lf 141298250432548) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867061) (lf 9224317870850037137422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147957893) (lf 963865983540641827) (lf 12147957893) (lf 12147957893)) (node (lf 12416639129) (lf 9298239977124063477814) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 1157562559160598638) (lf 52232909905947) (lf 52232909905947)) (node (lf 13946306041455445753914) (lf 8781397861293667696666) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10478164998020239958028) (lf 8043492068447412797464) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516153) (lf 141303619682337) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 1125974681821003784) (lf 1056857) (lf 1056857)) (node (lf 3162383) (lf 8781695105466144456742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 6863008537417445982238) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712333) (lf 88521021014038) (lf 1712333) (lf 1712333)) (node (lf 138554572898476) (lf 693632409685639182) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 9961593105864873598986) (lf 3309941) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702697) (lf 9298239969427482083368) (lf 11879702697) (lf 11879702697)) (node (lf 14564368595) (lf 1157533967026012198) (lf 14564368595) (lf 14564368595)) (node (lf 9298262528114529304756) (lf 747687700647411734) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447049751) (lf 5756068777307456864272) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751533025091610) (lf 9150566947541339553850) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407855771) (lf 5682236760618164142088) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 9224317877447106904090) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696838159) (lf 6420178592157042720796) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 141296371384328) (lf 1548449) (lf 1548449)) (node (lf 2105553) (lf 639588114377064460) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 1099005860212703282) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261177481) (lf 3359055) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483674284) (lf 9371846796239801221150) (lf 12483674284) (lf 12483674284)) (node (lf 14966972615) (lf 130852689133590) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 8781343811501069385742) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854093) (lf 3391869) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 8855337970971087274030) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384979) (lf 127554154201138) (lf 14564384979) (lf 14564384979)) (node (lf 17114521783) (lf 115454224252950) (lf 17114521783) (lf 17114521783))) (node (node (lf 972878685320454280) (lf 7895918111459421437968) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 9298239987019668127816) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 1071931485487022088) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 1071946878650040356) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 8043537106642709839900) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 1157503178955145228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908967) (lf 1044912086343401484) (lf 1908967) (lf 1908967)) (node (lf 3178789) (lf 9003056058540317540434) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217674763) (lf 3318163) (lf 42334217674763) (lf 42334217674763)) (node (lf 12684992653) (lf 7822203205952626606120) (lf 12684992653) (lf 12684992653)) (node (lf 7583965201) (lf 1157540563290570778) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913457) (lf 9002758783581515202574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6493974569610265067656) (lf 1116971880478433296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93694038668630720082395158) (lf 8043735278220454035508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384981) (lf 1157562556476244038) (lf 14564384981) (lf 14564384981)) (node (lf 16712016057) (lf 1126027458379579414) (lf 16712016057) (lf 16712016057))) (node (node (lf 120407194837147) (lf 7527172381168909221904) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 8560027915313891016712) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 9224471005331995918372) (lf 3326211) (lf 3326211))) (node (node (lf 1026915284316102788) (lf 8043618171436002656284) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035945575462789254) (lf 1098955282677243916) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803303) (lf 7748371178268217606156) (lf 136905372803303) (lf 136905372803303)) (lf 3391789)))) (node (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 6715371534432717832222) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 1044923633766301710) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175112397) (lf 8781541968785162420236) (lf 16175112397) (lf 16175112397))) (node (node (lf 17043571204107) (lf 3285391) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384938639) (lf 7600959370658021179432) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 1157540563961659428) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407238955171892) (lf 9003083042754686468110) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14295474309) (lf 927841584031383587) (lf 14295474309) (lf 14295474309)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844770185242) (lf 630578716099051528) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067229371) (lf 945840589646479386) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 103914386186381) (lf 7379517368183718068248) (lf 103914386186381) (lf 103914386186381)) (node (lf 499761) (lf 1157502079175065608) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 9002902895471056437256) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 9224443984833743274022) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188989886728962057) (lf 3260743) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 101716168335497) (lf 7379535385880762466334) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679501) (lf 91270269943830) (lf 1679501) (lf 1679501)) (node (lf 62129856929871) (lf 891790796242731022) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 8043618180232095678508) (lf 11879686289) (lf 11879686289)) (node (lf 16443449557) (lf 1044926381672955942) (lf 16443449557) (lf 16443449557)) (node (lf 16712097975) (lf 1044925280483049494) (lf 16712097975) (lf 16712097975))) (node (node (lf 1252047979033116695) (lf 5829873768000938803216) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845889723) (lf 9298239979323086733370) (lf 16845889723) (lf 16845889723)) (node (lf 6241869909) (lf 7305550239107557474312) (lf 6241869909) (lf 6241869909)) (node (lf 16980549821) (lf 9003083049351756234778) (lf 16980549821) (lf 16980549821))) (node (node (lf 999887088878043278) (lf 7379409283991684235292) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105529) (lf 945844441561317384) (lf 2105529) (lf 2105529)) (node (lf 23757406242) (lf 7305550241306580729868) (lf 23757406242) (lf 23757406242)) (node (lf 3522841) (lf 1126034055449444402) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379454313395251101828) (lf 3195219) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 8043735266125826129950) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 134149076582422) (lf 14966972559) (lf 14966972559)) (node (lf 132507191861423) (lf 738668407570071566) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 44533509398543) (lf 3506557) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416622757) (lf 8855364992568851546158) (lf 12416622757) (lf 12416622757)) (node (lf 14430134471) (lf 134151224066098) (lf 14430134471) (lf 14430134471)) (node (lf 1144050661036048566) (lf 137447141163030) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 50029859676187) (lf 7379454313390888255504) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 9371900864724097204300) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 6125012661583527231496) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 8560181053094384680996) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 6862972507520915324956) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 1157509776025010188) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911047) (lf 6051225687487578062860) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9224471030620763357266) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 9297942731852075089960) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1071945232335880218) (lf 14027448465) (lf 14027448465)) (node (lf 16175194345) (lf 1044913185855258638) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 918821190502735902) (lf 1269907) (lf 1269907)) (node (lf 104465954168998) (lf 9372080995515052818484) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368585) (lf 1157555960211685458) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 6125057707475405668378) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073901723) (lf 9372026932528314974224) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9372081014206750490710) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 747672308289945608) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 1071947978161668134) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 9371783744745506291740) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 1125988426924900364) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 9224110704167666089996) (lf 132506789388489) (lf 132506789388489)) (lf 3359023)))) (node (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 6862963501421172195358) (lf 31338833174537) (lf 31338833174537)) (node (lf 14631420108) (lf 1098956382188871694) (lf 14631420108) (lf 14631420108)) (node (lf 16174915757) (lf 8781596011980690964492) (lf 16174915757) (lf 16174915757))) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 9371846801737359360040) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895442) (lf 1157555957124677668) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104933028053) (lf 747682203089190934) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954848893111255172) (lf 1144026463994478627) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9150418326558640242840) (lf 7896134307331279798330) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832853147) (lf 630578717978099720) (lf 14832853147) (lf 14832853147)) (node (lf 1144052860663513274) (lf 1125984577425653786) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8117414157133615939724) (lf 7896107267041817853976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788214909369626001440) (lf 1157503178686709768) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 9002956938666584981512) (lf 1826977) (lf 1826977)) (node (lf 3490065) (lf 1071965570347876402) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 3457353) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160357) (lf 8043618172535514284062) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197523471) (lf 108862456250390) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1098956382188781582) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198828687) (lf 3506553) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 9372080991117006307372) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 1098969579348983846) (lf 48934106587207) (lf 48934106587207)) (node (lf 16711999703) (lf 91262820859926) (lf 16711999703) (lf 16711999703))) (node (node (lf 10330573015638421454856) (lf 7600761199080276983824) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4094124085) (lf 9371864833728054919240) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 9002650693891923230728) (lf 6241820749) (lf 6241820749)) (node (lf 69827243663423) (lf 7748380198661611896868) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1318945) (lf 7895918118056491204636) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 1071945231127920648) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16242229476) (lf 9002650696090946486284) (lf 16242229476) (lf 16242229476)) (node (lf 3293467) (lf 9224317901636362715206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1006739467) (lf 3342675) (lf 1006739467) (lf 1006739467)) (node (lf 1351112876781576204) (lf 9298140884738121613342) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5436465225) (lf 738678859909857306) (lf 5436465225) (lf 5436465225)) (node (lf 140203773255855) (lf 8781388847497343172622) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443220149) (lf 9150666020136072118318) (lf 16443220149) (lf 16443220149)) (node (lf 5973401673) (lf 945864784204152902) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 1098987168514752534) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659787) (lf 7527091316375616405520) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091061) (lf 8855401038958056620110) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 8559982879317617229832) (lf 6376087639) (lf 6376087639)) (node (lf 3187075) (lf 8560235096289913225252) (lf 3187075) (lf 3187075))) (node (node (lf 1315079681179164706) (lf 8043591149838238384156) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 113812943986823) (lf 1157516373094875148) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 7748326142271943819276) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 9224471046013926146158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887797121271134814221) (lf 3162467) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 61026049777679) (lf 9297969753449839362088) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 1098962980131733530) (lf 16174948553) (lf 16174948553)) (node (lf 2007283) (lf 7748524301755060109326) (lf 2007283) (lf 2007283))) (node (node (lf 12147957907) (lf 1134993975837745182) (lf 12147957907) (lf 12147957907)) (node (lf 8120639543) (lf 7896107283534492270646) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 1157562557281550418) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 8560027925209495666714) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 6715317487938654404632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 9372081016405773746266) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 8781397851398063046664) (lf 14966972575) (lf 14966972575)) (node (lf 3178761) (lf 8560181054193896308774) (lf 3178761) (lf 3178761))) (node (node (lf 1324087980348203042) (lf 9371846795140289593372) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7047094345) (lf 141296773808142) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 8560036924712169029644) (lf 136905372803273) (lf 136905372803273)) (lf 3309875))))))
set_option maxRecDepth 524288 in
private def p39842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28d42ef81a304260a2c61250df80162fd41de85af0776003c07a90e308a6031414590dea1d30634873c7c70ef2235c39950e598b233ec3aa85ab0b3a33ac26d84c71615438e61287550b5e0ef41dd8bc901e603344b250e187620ea43ed833aa1bf005c660875507760edc651800f1792091410d8a8aa1ab1a2486a50dd843a2ac286dc48f10b7000c42d88970ecd43662eb83f08eff230c3bf50d7965207fa86ac7570eaa1c7429787da8fc71f8c82bd05707ad434e1769026a1a31d542be85b2a19f180437b50cd856a079412249d5a19a0d141a089d4a19b27441a789f486e313843a882ff06e20e7c37190ad1035432e23c8412a12342440c750b38b3a1d5485941bb875216740dd50c986ae0d8412950c78b2a1d1446d8870a183072c2a890c0a18b17140f850c3849a022a860c5730b6542fe1018244a17b20641cf50bb81ee05ea524ca490142027c5124a499492027456650b9848a092c2e98212a16f079412550878dae421c36a868700160f8c26d50b587be002a859c66308b51b5e36b85bd0db542c63bd887ca15f080417b50ad8eea22e2848c5950f822344439418ba122062a12dc39f04b641ee40c8abb91a21fba55ccab915761d4483d50ab83961564044819ea153234443048798ef221e42ca50a78fe6212e43d884aa14b0bec1cf8745102e236e46e88da8f731ee43d1c8c50f45428e124802308314236011908ca14305b442c87bb91661eea5edc6050ded2f665ed8bd9077d427e1be8254994b329465383bea13b073484485ab077d201e0c782d50f8622ec403509b8d0a16fa84cc6810b7d425e0f2835b05c542562e085bea12713dc23c841aa1231f1c1cf8779103d423e011800aa11b177c109508b839a13fc0a75089839a053a843c5dd0bb60094005508584da0942841c5d70b7d41ce1a89072a10317542df507f91661e4a83ec43d084941ee26284c10b2941e63a385d50db941de26b84a0a0eb03e4005480f91ba203a3a2c74d0e8941ce3a78549073e063c40c907191a21f02837c39f1146229440e506d90b2231e45988c6a0d709ac045486591ba2192834c8dd109d419e59481faa05322042db4b7f8baa1b6254ac7df0f4f225c3d34a938b5e0ef41dd808501e11bee3ab87550df61c0c384870d16fd2a363ad8759152a2a342f18a92967b1a1c81446fb8eae1d5437d8b330e022cf237dc7070df62cc2832c86f10711d963b280028ee31f8c247877110bd418e00c80c2a0c3405c3ec505fa0121eea82ec0030ed71db43b5505b8ee21f8a82cc3d920af1dc441d47db8fb607d434285d520511d8e3b1883307b141560d1816d015e1ee43c8c8c50f21409e0e9902703fd414e0e9875b0eb2181c30483f3042a0f540fd883910de1f82828c5cd0c0d40968128832961b1d6c3ac85e70bd22c32827c689208314ac38e503f87b22ebe2478aab9066231442b47db8eae1d543ed86850e392aa61e58a7b904a1d7c3aec75d00051f6e29587db14f62eba3ebc7710fad29ee2e38ccd03ea1d643ab85ab0b4a0eec1db83b10976336425485c90b82323c1718cd3048e087453d8aab0d1e2aa25d7cbaf0fb614ac282875b0eae16fc3408ccd19b212a424688550ebe2094314903d884e0f2a81bcfff10a92ebe3ed852b0a0a33345d78cd9207a123c42a875f104a16e481b503d83ea16f425e87590eaa0edc1d49050a05b1d6c3ab903e975f14ac3ab85bd07521f6c63385b903ea074c3ac83bb0d4e1aa416482e10236041c647800b175e0a64607825100c6095c7fcc0031ff207825d7cc8f199a07d42d785ab0b3a0eec1db8021003230f426d8cc9175e104c12284c707f6086c54c47db8a5614143ab8755205a16f438f8321207a413c67d90410b7216f43ab87590d520b240e982c10ff61d8c3ed9052960f191c31e8b06a0a716e42de87570eb21aa40e985cf19e607f410e82e1192d413e2de81f50eb21d541db83a9209e123c25e905185ee1b5a817c1d3205d413e2de85b903a61d643ab885d0eda1ffc16382c505da0b243548c58a07b1414190903d095216e424688550ebe209481b5031a0621232826c86f10b9412682485b6a09716dc2469049910a411e44b885aa08b09343155043802e07ca81ec5b90b9e33cc81e904185da311a81fc26d0c5540f60e9875b0eae0b1c3fd87630fb618ac13681fd043a325a816c685205940ee20e8628a0730fcc1f650378eb61d5c3148427206b12a41e54b298b6e1f6c4628880964f1d643ab8b270d1e2ca2819c48f058e40c642e886f0ffd40be13f81fea05b07d4814502b843a07f2806c5b7201a0b1a814c7590eaa0edc1d482f70da9409e3ed90258ec61fec16350238b721d6c3ac85af0b5617442098610a043005c005501f83a60b040ff901d9fda1fea80dc8850b6d40663fc901791861f3a80ad013201a16da809c2cf05891e264618788a0231d6c3ab8628a01f1d643ab84b50d4d4036442900b912e1ff2804c8b30ec9401e01f80f2a00b03a400c80c4a00700840055001994608746824fff918620927fec7590eaa135c3694ffb80063fe63e788c30eb93fde00c800a9feb16dc1ec8ff391023fc646288329107220c2db4fef89b61b4a7f6c8c50fb53fae3ad8755051a198a578c75b0eb217a42f38af09fd3074c0ff4fe7897a12227f2c1d505813f8e0ea82c29fc30eec1db8201048d) (ReplayFast.packedGroup 6 0x1d6c3aa85af0b560f045a884110b824042893c7590eaa16bc2d583c108222d4a892c1451626063a891c32b201944860e881d5191d447e3b38002a23b1d643aa85db0da9446e007800aa2031ac42019100a1db16ac2d784130eb61d643ab85c30c1e181c87c85bd21d9446608d8c9aa22f002c07b8532a22b03d44bb5113821e002a888c5e91561443e810824aa21b179454f410d8eb21d5c086810b0d5526862d785ab08361d6c3ac8755134a269c88189a0a21700b45de51098eae1d543ac8b870eb62e142d785ab08362d542f1802b1779441e3ac87570d52046435351058012001417085cb023a01040f851038bc61ac4880c3fb19c943fe3ad87590b5616bc209860f0eaa2d4c4d38ab3005e1ac287ec75b0eb2183c3aa8b83134a2ac45a885e9005e2ef287dc7590eae041408186aa96b7170c3ad87590eae2c14303811916b543e63ad87590b5e16ac1dd83b7048a104c2e98606a1e31d6c3ac85d304761822871c2ed04f1428e145820e8f431dec3d0504380522ef264dc10700152d6e2de86a8900f070c4034b5989da05125abc5af0b560eec1db804521452cfe2e582e120852bb62d783bd0776013c07a491f8b8a1d6c3ac85d30466182243fc87f0b6d07a686a8aed05921d5c3ad862f04ae1d5448f875916b62d745ac85af0b5616940f4868d16ae43c480885b90b76170425d8c9b0bc62cfc7fe84109937438c64d50f18eae1d6c136862e83d32bb43ab875b0c5e1d5448f875916b62d6487881e90c512bb63ab875b0c5e1d5448f875916b62d745ac8aed21aa1a3c13690f0a1e703dc00550f18eae1d6c3178257194640442e08d050bc617941e38ac903b943563ad87570b8e18a2589c7c111a21eba308c7771145183e30885b90c1d1ac65da83f917791aae35885bb0d552c461dd83b7048e09240088ff696131d6c3ac81e903ca1842582c75b0eb21d5c2e186a70b7a181a572c10100152a2e07389658f361dd43d881448b273ffc41842798eaa09e43ac85bb0b721b5213cc7550eb22c4c3ab85ab0b4a09e42c984e509da2c244cd84bb022619fc354459384f21d5c3aa875916262c542d585a50b261a2c34684bb1611164e87887550eb22c4c3ad8b110eae2c543a585af077a0eec2c989e7038615241a884930e660e641838309119e235c545899b0ee61de444f87c70cea063c235846f00ce2c144b2805101e9164e3ad87570c5218ac87887550eb22c4c588874b0b261b9445b88b9117e1dcc3ba8779119e22843da8ae5133607140a2802716162594811c2ab08de19d2572c7570eaa2c543a5810d02162c24572854112330d2c399459386120c0c4cd810b15c9124e1a885490dca1ccc45b83e191a2233a13cc7550eb22c4c13c8a8b060e12143ad87570c5218ac8788b150e964354584891921f20f84372868f15ca124c2c98b0b12ca00a4089899a961716bc1de83bb21e5164e3ad8759177a408c30444938eaa1d6c58882a90eb22c4c18390f10e96009c11687e70fd21dd43bb88a10f6619d42c9846b08de05145828965009a266a1f0c74b0eae1d5458a8759162643c4242827915160c1c86a891916121d6c58882a90b5e16ac2c684e109d219d45858b051142124c3ba85bf0fce0f841168027082543e63aa875b16220aa43ac8b13060e1d5c314862b21e21d2c2d783bd077622e445e87750eee22843f48675045a11bc013896521e7021407a50d58d1a13942a086e5215312ac85488b6923309e43ad87570c52109c315825721e21d5448c875916262c5458490d5096a341434790e3a1c60f2a86ac7550eb22c4c21389190eae2c543ad86090ba6173430885bd07e643cc164868f0d52330468690d51a26184c87550f38eaa24641e190e3905e1f5c0f0427984f2403e341900e95931f5451ac86f105909e63aa90e30eb61d5c31583b721f21d543ac8b13160a13a43ad8b1108d61d5c314862b21e22c543a583bb07521a3c1a583031a0a1b9430385d30b9a22dc45c8cc11a1a1dcc3ba88cf11421ccc33a854904f20aac4f38ac912ca022414c80b31469438e3ad87570c561d543ac8b13162a0edc879909715ca1a3c3ad87570c560eec1db902d04e628d45fa804521c6007c12250f9a12e2b92879c5af0b561a0c2df85f521e6104287ad02d049543c687887550eb62c443ac8b130bc62c142f28a8b0bc216bc2d5841b008a012483a50f1a1e21d543ad8b110eb22c4c2f18b050bca2a2c2f08757162a1d2c2d785ab0b4a0edc1d890f50b9212ec20d82e31612009c0288ae50d1a13942a0899b06960c0c5c7873311b2051487bc77b0f6d43d687887550eb62c443ac8b130bca2a2c3ab83b70c5618a484b87550eb22c4c3ad8b110bc62c142f28a8b0bc216bc2d585a50976106c0248051024e048c0448afca1e71d643ab83bb076e16fc35485df03ca091a878c7550eb22c4c3ad8b110bc62c142f28a8b0b5e17842d5841b00a2266c0278965004e1d543ac8b1309da0c240e3868b0e9643be0a287b50ef222fc37050ed85c21aa2875c3c721cb16dc41290df918621fa51aca3521be33ac3aa85af0b56002c0078bc908260fec58250df81f2439257ec5a5077a0ec457e4a358eaa16941de83b121be28d44f38afd81ee067a51ac7550b3a0ef41d490eb15fa03dc6408155037228d2875c7550b3a0ef41d480f71902438462c81b91982)) (q (ReplayFast.packedGroup 6 0xd2c5c7891919021f1c0ab877916f6235c29986f90e5d27fe3a588cf0e6526862638b7292eb0c248774861828a04fe45f810f90f61ed2058c75b0eb216bc2d5841301621704307879904da43e2058c5ab0b5e104c09f810f0eb61d643aa85a5077a0eec8808b5116a62d2c25d80f915722e34682868f15d60464089811b13fe26841848861153e0aa43ce897501ea03cc0339073001602c40598a4f06ee2b4a430d1010b5616bc20987550eb22d4c09f8ab91a0a1a3c575875b0eae0eec1db824b10c217243154ab98b4a04fc2d58755021e16bc2099101169612ec07c875916a61d6c3ab83bb076e269c1258249002e172455c86290c562c2c430827512ea2bac3478bf5019a29246124ab98b921d643aa8b53134e1d6c3ab8ab917912bd62f3910a95731a3c55c8aea9493007c005491986a2063a1e8c0f9093909063478918827f1d643aa85af0b56104c876910116a643b42e3810f07760edc87a87550b5616bc2098b4b096a43b486a84270d161d2c4d38a9f19e60c1c1e288250ebe215424584e1092627fc33f9106821f1d643ab84a3021e1a3409f8241149216ac2d784130eb61d541dd83b7179233ac1fd8b51169a40841e88a9f049629962e090f887a31d6c3ac82150bca183c6824241827e043c34683d1094616bc2d5800f048210445328d0519d60fe45a6800a95730794315420799b233041db83a9040e3162532c7590eae29262e3897884831d643ab85c1048225e633f86a686e31de40e287b5028909062e0842719d6173c8788cc103a62e3c2f0875b0eb2181c30483f3042a090465183c7104a20b43af876d0fb220c43ea81fd03f60f5c0ef81dd05360d2c1b8413f821e1a34251875b0eb204fc4bc85c10b9e181c022860892f3006c2d785ab076e0ea42088979134e313465c820719a525e600d8009000a0eec1db83a90082091c09182e118b2330466c820785ee438a09fc13f021e1a343ad87550b5e16ac2ce83bd07760edc1d4841301e625e43cc8a65179234146128403134e25d41248207040642cc0de8a4894cb1d6c3ab85c70c5525e62d783bb077a04fc07985ab021e0f4425183b70c4a42244bc49a78eb61d544d385e32221269e3ad8755221a2d424bcc5ab0b5e104c00480050eb61d6409189790c1e2c2487c49798b5616bc20987551342218487e910312ea1e7454f486187760edc85b479d8bca410a09fc009000a043c34683d109461d6c3ac87550b5e16ac1de83bb076e0ec41d480950032007c209909d023e048c09f80f50f3a433487e860f220625d454f85e5177a00a44d0479d8b5616bc209875b0eae1d541dd83b70f3218ac12485c70b9243f45e48cc11946440c10d8a9e827f0eec1d483b1076e42742d585af08261d54033808901061e644d0824921fa440c4ba846f027d1e663ad8757160904fe0e384e50d1a1d6c3aa8309027e0384071802b05562d4209fc1c70a821d643a585ab0b3a1e643cd879d0ee61dd43bb8861119e1ec443b84ab0e6605140a08485069e00ac26d8ab8821f0f442a084a30eb21d54895810f134e139c09f80050012047c091843715ea1d643aa874b0b5e16941de83bb0762067c0a88b7516fa03c42128b6912f205bc0b98a65167615b404f836d0b2a06cc3e5887096fb1d543ac875b17061d2c2d7859d077a0ea420e8b7d0a2a25e4155845b0c6619c4451877710ee16542b281bd14c92dd6004875b0eae0edc00c801f21fe2c448668b058b8218aa28ac5af077a0eec28a4af58eaa1d643ad8b830b5e0ef41dd846108de2da44bc84370a2b02d4078413fa2560f442a08515004e003c3aa8759134e139c3ad8b830b3a0ef41d4800b01ee03e4808813f03722dd42308a6502562da4623841d090e2df209fc7590eaa1d2c2ce83bd075203dc80881b916ea2994095856b027e284e2ca86b18f6222ec43a45158eaa1d644d3875b09461d5c2d785ab077a0eec20990ff16a6145407a897900561ac42e08b050c5643e45e48b092251145621b83d0821f44ac3ac875507a215048978a1306a244b43498af501fe043c28a800a90db1ddc3ce451587760edc1d883a9213a1d543ac87c914ca284c8998b69083a05f428a47c98b5616741de83b70752422400c81bc8a2b1d643aa913114ca44d45b4841d16fa055c2b2818d09521f2428a877b10d944d61dd83b707620ea484e91338eaa1d643ad8b8300760064021804112f22d4c559860f013e179c60c51318b3a0ef41d481b8a25b1d643aa912f14260d44895854109461d5c3a585a50b3a0ec41d4873311ae1de43e3818d02a244c407f810f001644b42e386a70d021a0c19d85331676056c5be51318eb21d5c3aa85af0b561aac6759131024a003c2098bc907f62d4a898cceb0eb21d5407c901119f631642638b74a25f1d643aa80fd021204340858af50d26002c896cceb0b5e16ac8968043082544b63ad87590eaa2d4c1fd83f917923414020860ea2571d643aa81c3038a284c4d3810d02162e3c894c69315e9449e021800a8f9723743e550118b56167407c84da87a344a43ab875b0c5e095c86a81e90eaa16bc2d583bb076e40442e485c10822449c3468ceb194634141e081d10bca077454f87cf048e092c3af801b001e20c41e84b4d99d61d542d5859d01f233ec26d8c59098e2d321e8c421001610f407c83d119f6131c62c512983d2) (q (ReplayFast.packedGroup 6 0x4146408b6f0a821cbc37c832b0ed9037e06f875b0eb20edc1d8825b04c2247c2e98b3b05c50a6e009826b03dd098612d82610b5e16ac20d802705361a2c150434f838a4492150c7550eb21d6c5c180fd134a13b40e2874b12e90a6e3aa875b04b62ac406f81f50eb22e0c07e89a5061213b40e283b707620b8c0eb81450f6609ac3bb8abd0fd20a8411442618026046407e805921f9096e3aa875b076e0a6c84b8abd07620b8c0eb8ab914c603f44d28757170a0d3c5b78541149e096c130434f8026046464d429b8eaa1d6c3ac8b8301fa269418484ed038a1d5c5c2874b07760edc34582e10cfe1b844ba88b7004e1dcc12585c3220e28442a4835113fd096e3ab87550eb62e141a78ab914c6037c3ac8b8301fa269418481c500ce1d2c1008ae106ee0a6c12d4b69873e050c40d8b4b91761ec259dc5c30c112b4e00990f295730464009800b01ee44c23f7c01300151e6640d839e8edb0cec59c40df802604643aa875b01fa269406f800b0eb61d542ce83bd076e0ea407b8ad284c304a413c40e1876e0ec417140df8eaa1d6c07e89a50eb22e0c06f8b3b04c21fbc4688b6881bf0ea406f81190eb61d542ce83bd037a298c3ac8b8301fa269418484ed038a1d2c013800d0286002c3d787b10ee61dd43f7881b04c21db43cc839f04e603823ccc7570eaa1d6c5c28351069628440818af28edb0edc1d48373157103863aa875b157a0eec1db82a115621e6412340df823203843aa87590eb62e0c07e89a5061213b40e2806707760edc04a876d004e0034074814312ee014c02a87b1081a1dd4123879b04d6037c1518abc8edb2cec3b68b4a96d30c2427681c50f5e05025a5cba318721d6c3aa83bb076e31341248b4a96b741ec1cf4b4d8eb61d542eb86629697088455840e182321d543ac875b170603f44d2830909da07143ab8b850e960384013800d0286002c3da8779117e2d2c2f086e50d1a1a3c5b7810715e52d2e3aa87590eb62e0c07e89a5061213b40e280e1004e050c3d787730fde30e41dd83b7189a098412390dd186909863aa875b00ce1d5c5c281d704d62af41a7826081c31d543ad859d07520ef407081bd14c62ffc6208c3901fa16bc1dd80f310162cec5a589770b8a09dc14c809f0b9a414a070cc39188203f45a6827701c2202c59d876d8b8a40b2070c09502321d543ac875b170603f44d2830909da0714033892d004e0034074814312ee014c02a87b1042a0fcc3ba81fb0f361f84070876d08c620e41ea4b4d8eaa1d6c5708b4b012a1d543ac875b170603f44d2830909da0714033802701d2050c4bb87b1053a1dd43cd80de96972cec135825096772e8c61c875b0eaa0eec1db8245186a086c5584b0b8eb61d643aa83bb076e173430385c5217e198a582c75b0eaa0eec1d482030cc20a621f1c009000a1d6c3aa87590b3a0ef41dd83b70752008401181bd0492091453185d10b8a0f8c3038b73216a04ac5b3809f17fd2bae01487550eb21d6c5c1830909da1d2c2d785ab117206ec20c83e78bc21b8a0ddc009000a1d6c3aa859d077a0ea485a802116ce2e7c0de809f14c504663aa87590eb62e0c07e89a5061213b40338757170a0edc1d88119072e0d441a5834f14222bcc55e8191215602040f4897708d22a2c013802b00522d445588b57219a07942fe802321f104663aa87590eb62e0c07e89a5061213b40338757170a1d2c1de83e70b1615242a0854514222dbc0f48191023202240418af3157a25dc34782a315d606ec5318b050dca1784545802b00522d445ab8ab0951707145454b098f6222ec3cd4b05838a22e445f87750ef21e6c40d87b501c60e7c0d7814095d71d5c3aa875b170a1d645c1811915e61a3c4d285ab0042006400f90cb10162d445ad802b17910f9e3aa87590eb62e0c07e89a5061213b43a583e70042006400f880b0bc21b8c3aa87590eb62e0c07e89a5061213b40e280670eae2e142ce83bd076e0ea445b88bf0ee61de43e087b512320504508819115a706e4531812915730bdc13c480d96de0464579480b8b5e16ac1dd83b70492106487e43e78eaa1d6c2ce83a9077a06f45318759170603f44d2830909da07143ab8b8507ce2dcc0958141149e1ebc345877313fd0f9e3aa875b0b3a0ea41de81bd14c61d645c180fd134a0c24276874b0b560f8c26d848507ce1a2c25a86e121522dba1f3c59d0b561d543ad80fd134a0ea41de81bd14c60f8c26d868700121d645c1830909da07140338757170a1d2c2d78a4f025209e440586d1093e10948598209004a009c0a289750f5e1a3c40643e38eb61d542d783bd07760f9c00e83e316ce03cc5a889770056027c5cf4a4f8eaa1d643ad8b8301fa269418484ed038a019c3ab8b8518b20504346868f0f5e2dbc406caf30ee604643e089191421202e3aa875b0b3a0ea41de81bd14c61d5c5c28759170616ac26d84910a5a2dbc3468c81184a068c62c477b8eae1d543ad8b850eb22e0c346868f16de044c57942f191820bc43bd880c8f93237440540fd87760edc1d883a9213a0034033875b0eaa1d5c5c28759170603f4005804100861f2401d80191562183c4d38a6312ee0c1c5c68c4d18320a9c0d781a320e631d40c88a1081fb0ef43ab87550eb62e143ac8b830e9616942ce83a901ee03e408080ff01fa06e45b78af30d56284453185410d1a) (ReplayFast.packedGroup 6 0x16ac5e480cd184a046c4d2802b16a20634002841308a610940b780c2831b1d543ad80df0222036c5088afd0016007c103411b8b560edc84441118eaa1d6c06d8a110eae2e143ac8b830d1a1a3c40640fd8386044206dc0db01ee03f2088c1451626063207ec7550eb21d6c5c1811116de13943ab8b850d1a03f406d815106a215240e181850e96003c0c6800b023e1f0402080430ee62ac44d388b7060e1b92088c0db0eb61d540888b7b0a5a05443ab8b8506a215240e1874b0b56169425d868b21d103f606d80f70eb61d5406d81e916de0eec1d483b1076e03f484e811116f614b43ac811b0b7616f412d90fd0956181c88743e7891a0f1642a82618ebe20941e2425b8eb61d5406d81510eb22e0c1dd83a907620edc84e89a5061213b43ab8b8506a215240e1874b031a1f043b988b707ce16bc2d5841a83d31d543ac875b17060eec1d483b1076e42744d2830909da16bc1de80df01ea25dc3ab8b8503861d2c2d5868d04b61dcc3d788b7028a1b9401585e108362d4208dc7550eb60eec1d483b1076e03f484e89a50b5e0ef406f80f512ee036c0888b7b0a5a16ac2ce811b001612ac0f4802915622d5c1f185f509b609845b9812b14c507a63aa875b0b5e0eec1de80df01ea25dc2d58b97037601cc86581e889571d543ad83bb07520ec41db909d134a16bc1de80df01ea25dc2d5859d16a243f401583e31772136c4d08bb48237128c3aa875b07760ea41d883b7213a26942d783bd01be03d44bb80db02222dec296811b16a200ac5cb8bb900e60b4e24682c190aa1d7c41283ca82371d643ab85af0b56169420d84bb0236170c35441118a0a0442130c59d07520ef40de87590eaa16ac0108fee8223036c0c2875b0eaa1d5c5c2859d077a0ea421280f702fa06f405d84530016003c0584105876e0ea42ee82f681b7037c3ad87550b3a0ef41d481b914c604145bd81570aca2f5c08889a50eaa1d643ad8b83061213b43ab8b8506a215240e180df0e9616bc1de83bb031a1f043b987af10e605142ca802701b64452088c7550eb60ea42ce83bd0372298c0ab8757170a0d442a481c30e960982082c7570eaa1d6c5c283510a92070c3a58111020a2694130c77b21d1041608887550eb60ea42ce80fd077a06e45318757170a1d645c185a5025604a45b9827904c204145b784910a661b2438f4105861213b41a8854903861d2c346818d020a1f02130c0fd0eaa1d6c1d4859d077a06e4531812902561d645c184ed022214143ab8b8506a215240e1892d06420b4c5b7868d031a1f0c63387752066218c255411185820444130800a85a71d543ad83a90b3a03f41de81b914c61d5c5c2875917061d2c2d585a509da0c240958b73092214cc37c82d30d1612ea169c3510a920b4a160c7550eb60ea42ce80fd077a06e453181551672069c3ab8b8506a215243ac8b830e960ec419d86f905822dbc083810115e62694347830309da0b4e39788cf020b1dcc08242c18eae1d543ad8b8506a215240e180df0eb22e0c3a585af077a0eec34684e50e5e233c46b87730ef21ebc43987c70b2a246421481e9083a2d9c231845f12ee2d4407a8aed009a009c55889a5060e0512088c7550eb60ea42ce80fd077a06e453181a7034a04445b787550eb21d6c5c184e50eae2e141a885490386037c3a585af077a0eec1db83b10752003c07a909d04b625dc4d2877306121ebc40c8873028a0e7c06e859482231d543ad83a90b3a0ef40dc8a630eb21d5c2d585a50222046c4d2812b16e6124429984bb0d0a171c35442618eaa1d6c1d4859d01fa0ef40dc8a630346037c1dd83b707620b0416981e9084214544bb8073179e006400f909d172e091413089a485a71d6c3aa841d05a62d9a160c0fd034606142d583b709c20b04844877b220a3092160c75b0eaa24b407e81530346000c3b387690ffa00240028155030a269408e812905920b0460744e18eb61d541dd83b707620ea400c8021003e42744d2880b025604a42e28b7304f2173c36485be85a71d543ad83a90b3a03f41de81b914c6054c0d381a301be16bc1dd83b707620b4c46688cf11a61df43b98775109e21cc2708019003e03d484e824512ee26945588aeb21f913863ab87550eb62e142a481c301be24b43ac8b830e9616bc1de83bb01e225dc23180030b2a110c3b784e109d2415a169c7570eaa1d6c5c283510a921d645c1874b05a503f63ab87550eb62e141a880fd0ee6233c2a4874b05421d645c182d384822bcc399868b01c10a862e4902c84c300a4558425b8eaa1d6c4678757170a0d442a4875917061d2c34687328233070c0c740fd8eaa1d6c0e1875917061ebc07e89a509da0c240a040fd8eaa1d6c07e8af3116e1d645c183bb076e0ec41d4909d01fe003c0898b6f09ca04641838ab10082002a08cc77b0eaa1d643ad8b830e961b8207ec7af0eaa1d6c3ac8b8301fa269408c84e509d22dbc5a8810107760edc1d883a9213a044489341198eaa1d643ad8b8306061d5c5c2868f0e96041645b86e081fb0c0c0e184ed0281037e3ab87550eb62e143ac8b8301be2bcc34780fd134a0c2427680670e961b8445b87730f8204645088191020904660e28549123104163aa87590eb62e0c07e89a5061213b43a58757170a037c579868f07521b8445b8773119e20141a5801302320ec4169800b21f6)))) (q (q (ReplayFast.packedGroup 6 0x16741dd83b7075201142f28ab50496013c4bd81bd14ce027404f8ae316d63f841ed86d6808b00ec3ab8755077a16ac1db8045135201340a740458eae1d543ac8b8709da0112026c03b007a1d5c3aa83bd0b3a0ea4007804d12f606f46268a670346027c63a8b6b01ee42d2022c0e1004e011404140e185421d5c3aa8759170e02c41de85af07760edc079824b0ee5020e3ab87550eb22e1c1848b8d01621d2c5de814500821ed443d88a70ce900ee01e83cd0eae1d543ac8b8701622d5423585e309d2020c202883f114a1ecc0708b8d007626a4184814480771d543ab803b15ee02c43ac8b8716aa178c04180e1171a11ac274803d079a101441e88bb10ea1d2c1de859d0752044c08581bd189a2dc450a8a670362150c2ca403b810602c43ab87550eb22e1c5aa85e301c22ef40078b8d0ece341423584e9007a0f34202883f114a1ecc01d83030d2205145b88ae5135103863ac875b007a174430385bb00760fbc30784d7007a0edc1d48051223a08ec17b40838eae1d545aa83bd0b5e16ac1dd83b7004e03cc4bd802b029e26a2040c6870eed01463b38bc90eae1d542d585a51772011e25d84a916e100fe3438ffc807b1d543ab85af07760ef401e80f312f61d6c3ac85ab0826011c5aa9101123e1714828803e808f16ac2d784130eb61d642558a650c1d010e4118842807b02c43aa87570eb22e1c01e85e316aa16bc2d585e1082100f63ab87550eb22e1c01e876d007a010402180450eaa1d5c023897b038e009c040887b01c222a441187ed0f6a1d645c38083156a01445ac89a881c302c43a58674810708543ad8759045607d401f85cd0b821822040c7550eae011c4bd803d0086011402080270eb22e1c058874b0fd6229c3398633007e07d411d8ab5060e08aa023c03d0082009c01d87670eae1d543ac8b87077a16bc1dd804701e2013c0268067156a26a418381c509da020c2308b710b1a2afc0408a1507be05141a487b515ee21ec07087eb03ae08b22c6c7570eb6095c31744618ece16ac2d290750975020e3ab87550eb22e1c27680670ece16ac2d280850106002c55f8a15069a0f7c5b880f909750f7e2a1834e808b009c3ab87550eb22e1c05883bd0b5e0eec2c6858b08de119c4bd8b5d01e2013c02680850106019c55a89a9157e2854183834d069d010e2d785ab082200f2020c0b10eae1d5415482ab156a013c4bd403f8b5e16741dd83a907bd00f601d875b0eb2003c01e860f0476002c3ac8755076e0ea480882f70dad00f63ab87550b3a0ea41de81bd14ce00ec60c8c4d034643cc63a403b8eae1d543ac8b8701621d2c1de85af0b3a0ea401f8b5508d6178c2748043004e00740de8a67007a306402289a9007601044bd8ab50556027c1838b6b08b618cc3e0404583821d5c3aa8759170e13a405885e30e960c2443086e2807b1d5c3aa859d0752010c00d801d01621d645c3803f16aa178c235875b0e9616bc1dd803d0c1e25ec02082ab13520114339863307bf116c14c83de808b1d5c3aa8759170e0c2427480b10bc61d2c3bd404381621d5c3aa8759170e00fc5aa85e3077a16bc2d5859d07760edc1d480f312f60114011814f037a26a4533802b173e2ef404e804305322b8a022c0450eaa1d5c2d783bb077a03cc4bd803f0eb61d642ce83a90c1e010c22d83df04060a621efc7570eaa2dac0588ae30c7e17d2022c7550eae00fc8808b5480871d6c3ac8b0b0c1d00fe23083df0cce118401f863301621d543ab877d12f611bc1558759170e1d2c0228043156a26a42f2830709da1f06339877b9146229445e86e28ccf16bc2d584128beb1d5c3aa8b6b0eb62b8c33380a1183911863ab875516d611843bd877d12f61d6c1de85ab0b3a0edc1d4814f037a26a4533809f173e30740148667156a2d5c2fa8b0488c31dec05884610eaa1d5c3be897b0556071c3ac8b870e960ef42ce83a9004e01140de8ab514ce179404f867301ca1e7e453879d90f61e7a3bec3bd0b5e0eec803477b801200143ab875501621d642d5859d07760ea4319863f15c60a64104801b210d00fe2d7859d07be116a01ec75b0eb20ef42d783bb01e600fc01e860e8ef30aac23780e28eef1d643aa85cf0da51dd662684c719e51dce4bd879d15691db61838309156a01444d447698676094a3b3c7590eae171c4bc85c7096a19fc2df875f8bb61cbe3ac87550b56167426d86ab820a1b5a346c0ff2225145633f85c30b9e16fa270c5f50b7d12ae05887570eaa16bc2d583bb076e092c20c8ab515ea2d521f1c28b0191096e2a490e7123107a607b9020827f071418484ed028204fc37241bb90f61f1a0c6c67f0b7d05be1f883eb0ba2106a08dc75b0eb2174430441178b8e16fa06dc0db141e27dc0b089c881b7036c5238157166504562ef82988223114c212410d8eae1d5439040dfa0de19d206dc15b02aa2982058c7550eb21d6c5c180db1422044406f810d134a071405880270e9613b44ba40df8162044406f801b040d037e06f87550eb6036c50880b1001e2bf400540b18222037c058811b17e902c63aa875b01b6284406f8115021a2bf4058800b0eaa1d6c4d285af07760ef406f80f512ee0f8c55890fd005206ea058c75b0eaa1d5c0588b84822b1d643ab8115022e1aaa08dc7550eb616bc1dd83bd01be03d44bb81110b4a0ec406d8a11033e) (q (ReplayFast.packedGroup 6 0x32bc21f8cbc8efb1df43d88a750bc629aa40cc1d5058d078e2ee81e28f9f0784397c5b721be1f3a0f1c5db0b7a1d5c3aa81e30e3a14ac397480d8a0a123a405caa50bce2d12402c3d90c921f1c41a47b58cce1ed434943bd8eb61d541de47f799ee131c62847c7916622523c9c21d15351dee2f48b6483c71f1c0f1872e8d57448c635449783aa403220bc6130b6d09e6150824683c7173c0f18caf19ca332413c80fb020a2c44255869305da310213cccef199232bc1d883a9067631ac12a832b04ee434c62041e38b9e17542dc875b0eb21d5c3aa849701f62c4425581050dae12f435582790fda078c65c8cab0cce105c3bd83210f2641143bec75b0eb21df23c9ccab03aa16e431d83d910660a84462900f190e1fec8098cc08ef72c442558cb90cce32ac2dc8757076e0ec440582bf0dfe0a8480782e315d22bc453f441783aa184c25e84171fe9078e3f684bd01f612ac58885b90eb61d5c0f18cd30cce1fdc3bd90450cce1d6c3ac825110721df23bdc66704a620e43db41e38fda03ec2558b110b721d6c3ab82ed189a199c3fb81e3208a1d6c3ac852d0ef61e4a0f1cb1109560bb4626866704a6202c3db8257057e18ec1ec88310542230c61a87cf043a078a3fbc52d0f691fb665e8cd505da314213cc4bd0d2632e46818cd303a609e41909027058e105c3b5d05910011aae6628d07100a1a4a24bc7590eaa125c35546d183a6435a0ffc1ff09d3000c3b587e0892f0ec41d4833b04aa09dc2e785d50da21fb43fb8497198a32e4655880d18c5125e1d484bd07620cec129875b0eae201440c8cd3104a20e42748b3710161bf424b8b2c89d31d6c3ab84610dfe2de424b8b11095613a241cc1d304ae18ec1ec88310542230c64787cf043a0772412ccd307760edc15082470956199a40cc2ed189a30c4406c32b01f2202e3ac8b1109562a343db85e70bca2c6a402ccdd05da31723fbc3b107520cec13c8cc51956318c30981d5224509e613c84bd04aa09dc3ad875703a607fc3f0886f10720f641eb843d0c760fcc57d8b0f0dfe341c3498425092e2c423f6cd0f197a335463c8c510656434a3f4c0610fc716dc001876b110d1f1e2d7859d07760ea460585d50532116c3e3476d8eda1b5a3e5c50508491f1e12a83210baa307460781050f8d191e3ad87550c8e2b523e3c75b17fe0bb48138b0704f11f0613b90268f6f199c3ad875909d21bfc5468b350bd22c62274c75b0eb21d5c27447b58eb61d5c0fb863d155e1bf455646678eb21d5405889a70cce179c5a9477b8f621dec56f47b18bca179c56847938eae1d5453c8a770dfa29c23becadf14e61dee2f48ace8eef14b4250477387f20f1a3b6c2e520191d2e1ec8003106623143b046b18e061c2401d46a5a092123a349c75b0eb21a4c5868b010bca2c0a34dc85d091d1a4e3ad8759150e2a242f18a808d1b2ca40fe467395422a8c2f18a968ccf1d643aa89a71565191e5b1863d16bd183e46288928beb22242db458d897a0f62274cb81155e17a45a744ab8b5e16ac20844618e161c1401d44178c8e18fc058441583a6419a1f1c09f014228a21efc5b71fe60f521decacd168e18f45a0405d834602bc00190090f25016e02e800500b5010e0a2840500861eda183c02b054601c454543038d361a942df429f856e03c2140c1470245081e24182bd01e5063e20a85a9082d059623c854d0b65053e3a98672827f0d4439841278f961eb2090c127000e048208dc5df0bae0a62089c4e302560502085c017218904060e380730a8e063a070c1c3069a01c40c740518e9e15043498732809f000c82f816480971a0c07c8041896a127a01ec30909da1654358814080771d543ab8041135200ec01e80190ece1d645c383bd0b3a0ea4007868d00162bdc08080f716e206e434882070bba0a2c107804b0181010601d803d004e02543ab87550eb22e1c058874b038a0c2427681450f6a1ec443d88bb117e1e6c37185e30bca2d5455a8041009e25ec23780e4807b1d543ab85af07760ef401e80f512f60edc2d5814f135244243ac8b870e9613b418485e100a222ec45c86e280a31d543ab85af07760ef401e80f512f644242f080b10e962284811403d80761d5c3aa8759170e1d2c1de85af0b5616741db83a900260384569800b01f2053c0dc80511352299c0e2830909da042c5aa84130836178437188bf10f61ed40a0812902562c545bb803d05ed042e3ab87550eb22e1c2768309038a00ec04a80b10e960edc1d485e3005e1b8c55a88b5117e237443d87f70f6a05040948b15215e0bdc57181f5053e0ddc14040e180761d5c3aa875b0eb216bc2d583bb076e008400f841316aa440430782450b8a173c30340838d0a1c7a026c7e303f9011e0e3830909da259407240458516095201ec3db07c500ee01e803b007f176c01f403b80761d9c61287570eaa16ac2d28047182900ee01e83bd0b560edc01d8045081a053c02640818b82046a026c2a10ece16ac2d283b70762020425d82e3009902063aa87570b5e0eec1de803d0076011420680f312f616741d481bd14ce027c5b583db010101363aa875715ee26a401e803b008a10342d783bb077a03cc4bd85e10ece1d645c3874b0b3a0ea45b88691179204fc0668bf5037a004c5338123034603dc640404580760a8401e87570eaa1d645c380b1077a) (ReplayFast.packedGroup 6 0x1e0a429c8a510a5212645288488fe322943f8486b91a221aa422c8d110892046468881080cb2374032487d912e22b23dec8970f791e2e459878a90ef23144464781918a1e0243ac8c3115521ce461888a8b6f221c2db459590fa1652438c8770b29207e43a8594903b21cc2ca478790e216521cfc81f073d1dbe40e839e80cb1e1c03240038ede000a3b0c761000522063ad81050eaa19820d9c1c1036503960e380e490bb075480942c583aa0b120fec1d303f907e60e981f883f7074c0fd41b5838206d214fc1cf053d01461a580508ef3071c3bc484f8ea6408a419c4f72195208618990cc9037005483548178626425a07ac1cf01e903be0e780ee81e7073c07940f1839e03c20cfc1cb033d06f60e481bc837307240dc467d8eb619f237bc7590ded06de0e481b68e931d543a447398eae1ce2103c1cf040d1ff65a6803a8fef0d8485547e7873e206c3edc8bb0fcd1f2e1cf8595216220823d8c19103011e5640b839e8efb0e7c41188208edb00841f8476b81ee060a0f3c1d320550176031805c8077079c0828687212a00ea36dc01922351aae7f887d083cf00ec0f386da809b074c02642c783aa0b9416342c388de165443b88a51146408a0f3c1050eb61d642d785ab0b82181c878841280771d5c3aa81e7209e1e5401d8ce719de184c0f381050eb21d542d7859d0586116c3438cc90daa0754172883f0d5512ae19083bd84ae094a161c7db007632bc082801f0516083c10a825104ae1e546738cef0c260a8464981d104f31cbc0ee41e7820a1d643aa85ab0b3a1dac0f342098c8218dc05841e78076079c2ce85af0f2a116c6708cc903aa339c3ed8caf020a1d643aa85a519de184c2db8887110a21bc44b885d0ffa10942828533091e12f436986d70eda19fc172832119d60b0c12a82cf04121ec20f3c7db007632bc082828b003e083c10a889305ca33240ea804504a20c8412b82c70ffa225c3e98278807700ec3aa86870eae41040f342058516007c06441e7820a00ec34387590eaa1b4c25e8b3d040a079c1de8d0719a6306430981d5087e3fd21dec59d0b5e1e5401d8687020a2cf40f3845b040a1d643aa86d507620ea441f833b09560954100877d116e0ef20f3c1050b7e0eec1db83b107520a2c00f804504a2083c19d81e701f6446c1254205820a00ec59e86870b7e1d643aa86d3097a1e542d7859d1a060814022845b109e094a102c3b107520cec07d852d04091dd62db88bd110100ee08287590eaa16ac2ce803b0ed71a147f7464783aa40ca01dc5ab0b3a136c01d859d0b5e1e543b5845b020a1d643aa86d30b761f2c6838775183210fc32388b48f971f2c01d859d0b5e1e543b5845b084a14143fb8cff18ba30b426388948fef1d643aa859d0b5e1e5422d86d705ca16ac30987f703aa40341908255040210443be47f78c2620cc21f8c0e807716743ca85ab09b6335467b81d51a1e1d643aa86d705ca00ec3fb84610d621a923e5c59d0b5e1e543b5845b0fb60eec1d48cbd198a32ac65982991816184c21f825506421db425e87cb207d1db60ea87590eaa1db23b5c795020a16ac2ce83b107521b6c145801f1126095417283210676136c01d88c9087a1daa464c42502ee03223b5c2e5119233fc66e8c5d03aa131c3b548c985ca184c24b88338eae1d546668c3d098e40fc1ec8833118a22042db89290dfa24aa01dcd0f19aa33dc3fb81d520664034383870100751a6e0ea81050eb21d5436a82e50d3522f6462883311730fe41eb48b7887e30b2323c75b0eae411432348b58eae1d545b08b1f0dfe2d8a44ac43f207d224e145801f042522262e381050b7d218e19c82548d3716dc443900d10de118434d486185320942427c625084108162dd84250846127c21e8427094608141ec48438b6e221c416c86f105a20f61fc83c88fb707d40828b3d0db51ec60f48c928df71d6c3ab903b0df5020e3ed83390eae1d540414795820a3fac3ca810516791dae3b582c68f2b04147f586db820a1d643aa85ab0b3a0edc1d482f709b61b6a3afc3f907851a4e19090268ce70fe41ea427985420774649426190de1e52102c3f904c220c20f1c513091d04160f183b70bbe04141dd85d104f1078e2ce85af03c6025433985d908b60414102875f04aa20fc41e467383c602542ea859d0b5e116c3af883f0752078c04a83bb0baa0a6441e8254882f003c12241058bba078c04a83a9077604142ea8298877b1d6c33983bd0bd217945a043bd8eb61d645b285e7168504162ed81e3012a16bc2ce8105077a17542e7845b0f621edc65c43bd84aa1d7c0f180950b5e167487085d508b620fa082c25503c6041465785d50b9e32f43d883bd07e60f5441988c5110232ac41e81d5082d041612a82510baa04140f1827f19aa339c87081d306421d643aa86930dae0fcc25e83d70fda409241fc52d0849105e19c8417198920f61d883a906761d7c2de87570eaa410241cc52b067507860e881e09017225c46447b78eb61d645368ad90bca2b5a3bec7b70cce18ec405477b8eb21df21dec09507520eec14c859d0b5e116c3ad8759197a32e43d883bd0cce19cc31e877a8d2716742d781e3012a175422d85cf04fe340c34981f70ce602840548421084a2a4c0bb89448ce71d6c3ac867290171edc3ac875710161bfc54785e51645209613982528f63))) (q (ReplayFast.packedGroup 6 0x12f43238c8e8ef71ffc40c40818f6e00ec10481050b7e094431284230842114c2e08ac311120a843ac875503a202046128bf500be1dec3694a6f90161c4a3bdcd0508a6309408283bb076e12f41ed8ac114de0b9457b8247198209fc3bd4ac18a56344c30987e294df141412a832119f6191c66c464384fe07ea040c03b007e0202058c06320b902063db803b041204142df82510c4a108c12b85c1111216ac2d284bb016200740118b0303ba02042548adc81030eec15083b7048a1edc01d8209020a16fc12886250842114c0408a6e81630744282825104ae041459984a9161e1f540f082c9158216dc321863901612b063ac875715812cce679825104ae041456e81dd042a08741078cb2961f413451a84a90ffa29e41e44add8fa6402c12a832115b7217466647fd895212223dbc03b041204142df82510c4a108c28282570b82222415087fd193e340c68687b703ba1f5451a904d007e33dc25483c909120fcc20184bd178200741f74ac7803a446a562c0f70db52b0e1398250954f43941e447ed8b9216fa3dbc03b0ffa08545878b328f6b0f8440e47718ee23fa22d7c2cf1fc90f0e0e98882841300ec01f8208810316bc2d583bb076e09b4122808108360f0c65c827f18310f0e3ad87590cce18f45b68aa70bd22d22104c5a50b5619fc25d803b04120edc00e9089001200143ad87570b7618ac1d8812304da0b8a104c2a10f6a16ec3ab875b0c521fb4213803b020a1d643aa912104aa0c841e18af715b6020434286d715861dec1f983db0f6e08248754ac39972341c6698c4d0c261b26176849687871a142dd87570eb618a4315825506421ed433f8257084e00ec08283b707521b241f8841d0786083c17b43c3820a1b241f783f305ca0edc1d882e30eae1d5410a8add007e0f0c6668cff192e0b3c5638ac30dfa2b123dac5bb0eae1d6c314867f0c56095c213803b020a1ed410a826d04aa2b6c19082e50d920fbc1f98add078600fc66688ad192d2b765338ca2878712a41e1882f0fae20040ee8819191d1ed63428105041e00ec04085bb0eae1d6c31484370cfe1fb43158257084e0ec41d482a104aa0cec56e841d08a643cc89087590eaa2cdc17286d707b6003c3da827f17be2eac59cc05f11651ed66168c0b0f6a306259bcb3704fe303c60388ad18492cde6558c87115a330256ec255020a16bc2d583ed084a106c0bc911a95b7041457b875b0eb20eec1db8247217210343034ac195b62b743478ac0966b18d42db47ed8ffa00ec2dd87570eb618a43f68cd5084e00fc342867f19ee343c686846189520f2c417882b1002411c40c846109192cce0408d028fdb1ff401d810505ca2bdc3f64b238fa23fb40fe4b1f89d207f258dc23116152c663cd8b15969605121b8c371073d2c46282871c961f041410e8227042a32f45858bc0961b10dc2104b0b8036083a583c3f9078e2c162c983d496072c0c5de821d17552c0e10d822719712c0668281d7020a0854800822719822f24011820f15fa0a2c011875b0eae109c31785af0c5216ec139829f001e04143ac875500ae0f6c3694afd884e108257dc19f06ba048a57bc02304252bd627b84ef07d12bce1f9860a95db005c0f74aeb8192030c574c2b101e92b966268c4b077d2b8e1f090bc95c30b941084adf897a2b66251849c95af17342df4ad5897a128c24c4ad183720322567c35b055a0efa566c5d707d92afe5f38be5077d2af66378c6d077d2ae62548696956b08540fd4ab3859207c2550c5d315412ac61fd8d2e955f0fec69a4aad87f6357a552c3f91da12a8e23a83ec954308cc1074a9381ee3c22547c50509192a3607b8f0e951303dc7884a87897a122a53fc48b14f30fcc25e83ee94ef008c0108e5494eb008c0108e6894e700340054a71a016447a536c5370795299e1e38a6595920772527c2771fd1285611081fc8a4703e4259849e8a37146c29185b29423405c4d24a0f8d1212824ffc2db0d5927de53d83c693931a044d4c5c30b7d269e18487ca934b086c0ee49a1a08e123a4bcc7cd073d25de3e6881292eb0b3c0f04965902242f24a2c2cf1fc524b61fe83d69253100c6ad491f846207aa44ac8950b6d246609a87a7223d237682e87ff1fc5234623e80f2919f0b740f948c58e2a16fa461c21503b922f611381dc917712f421e83f0916f0a5c10748b584ee19ac33248b3819a1d943c5807a915b0b3c455cfe3114b40640f048a38952122a44bc19101252256826848a911b3fc41eb42c18582122a3d8c0f70f61222e338861110e1221e2a69116910b0dd4852404389d6010a3e7c1d10f9d070e0e190908317070c0c5430788da0c1a01ec1c50079096e0e1825a900f0d2440344938e9e124a43dc1c320e50a06007828082270714089413f8e9e04fa120c751048121be3ac90ce90cf0c3485748238eb22f6a372c7510dc91b8e3a886e28e831d343a047438e9a1d0a370c7510dc11cb63a7872c83bb07440ee41df83a2077a0edc1d103b5039e0e380e681c7071c07146758ea619d20a2c1c5028905060e28140827b071409e4143838a050a399c74f0e651cae3a7872a8e631d3c39846718ea619c23fac8230fe9210643d8866902b21ec42047cd90f61f32001c8150005200640a88008f5720543d54785902a1e123dfc86f0f7d1ea643787a88f1b21bc3c6478390de) (q (ReplayFast.packedGroup 6 0x7440ea81d31e762ef4145801f17ae0c345edc5dd04252f5e1c081d103aa080c0e98f3b177a0a2c5e7c25117930ad41aa83be977b07540e881d31e760a2c00f85dd041d098e1318250976b007c5da4bb998662e844d1c1cf039a006c0088bc88407268c10181cf039607340ea81d3002e2ee408f8ca9001203dc61d8c65178230345de8bad179308c40294bc1839e07245da4bbd839e07240d180cd11c52ee60e781cb03aa206c5f04203840609b44d14bb585160302101c9a303aa074c00b85c903e632a400b85c92232094410181ee975740dc2464ba387e6016a5cfc4c7207d2e5e10d81fb142328443ec4b8f8042114c06149a383aa0744645498d839e07240e689a3126a027c4c64b8d839e073400d800f00a52e1e315862d06be155e2ab8738970711d432b82b30cf92e061fc85eb07aa41944474b7d8bbe0fb25bdc5b90c622de63158b7788f619f25bac28d04a92dce09b83d916e31eac41d4b6f89de2db62bc85b296d70e042bb8177037119160e98827146a3fc47f685b707aa19140fd4b1f83a60bb458f4b67856209425b2c3110dee1adc360909496c717344e448238636208a2fecabb04bd13862fe84e096c306645afc01302392c4e589814096bb1f3443c80d10365140628086f696b317140f64b578a56108a5aac68521012d4e1468ac296a309441bf8252969f173433b8664969b15342a9849e9693024c04682b701e52d1e33b862c91771e443d180af117604da567c23905e6084201dc03b159d146e01d851a82cb00ec0b24b45807643022d9c03b0b650efe01d83be968719f41598b4184ce094259ec03b04a2083c1098267061a0efa59dc50520f92cde2138b33887a1082593c32104a92c0e13f9026950f2a1c52f49f582ae27d2580c05f20b92b261e48ac903bd2bde25482c095b72b6c1e54985937e04a44c24a21936604ac4bf4a1f940229440aa8b1c8a5f03ec297817c935b26b4510815b143d2bc619c825295b707448724ac1844207ea559c2ed1fc52a9e1f983d4950f2cc40aa8a0c94fb004c0474a6b85ca1b52532c79101591a3e0e8868e8e5f405c0ef468f8d1e1cbc0ef4a4789520f224d0c023042125d680d88b3a0163f8a440ca6507911ff613b82508f73004c0c880f702491ede0d1806302da1ee409b476783a62ca4817475b80c641523acc52d08451d5e0c8817c8eab28f4517812d13111ac637e8a468d372a7454f863d14d5199e25e83d28b5f008c1f745ab85ca224a2d2c6890b7d0ec600883b088c312f424743bb802603e484743b7843a07ea1d8c23103dd0ea681882c4854341840fd42098036446a086c2151565041600e8a7281070744553403f9ffe0f2201dc03f007502064068424807f020410489a10106041415085c9007e04341f683f1084210941f984bd084e189428283c704a620bc41583211002411c3fe8adb192d04362d285ab01061a2c01f84bb0542172404082091342041408682570c4a09343db84230a0a44841d8888109522c3c3ea83a9193e184c65343b1820a16dc43f8b0f202e1d9a1d4c1e1059e2c9c3588cdc821b08240408453010600fc15085c90d3616ec2e0875b0eae18bc1298427083a0c84086868b020a1d6c3ac875507760edc1d883a922420b8c36986d507b60b9443384610b5e184c6528bf91a0e30b466e866700be0b3c31a89f715e229f22d7d121203616dc8058a35079612a464b85af1999118667b8d0f08c23352440ccf70c2633fa34dc75b0eae09cc21b862e85430a84041803f0d361d6c3ab862b04ae18a4213808104122684082888111660f1c1e583f309520fb467f841d021922ce45980830eae1d6c31484270c56095c34d803f110220bc41587d7208e07841678cdd199a12a4547810c9167020c3ab875b0c52109c31582570d3600fc08283b107762204040820913420edc1d48c97194a12a408683cb083a20ac1f89047150d220630991210b6e21fc51a9017079612a43b3cc9712ea333237dc3c71592078234dc75b0eae18ac12b8629084e020c04082091342041434d82a1193e09340e885bf0d12343c66a82cf03c21f5480b8a3510fe0f1c37d90388d3708243ab875b0c52109c0418cf709520f2c4159047041233dc3ab875b0c5210dc5f6862b04ae109c04089a104ee041466a81d5091612f41f8843d08a622ca2cec45316190826082875b0eaa1144330408381061d9c04083a9110200ec22884530542328c0e88d0d0c262684082875b0eae167480d9047007e336467d820907e60fbc25e869b091e06f42dd85050a2618ac640824d0ed508260418767110200ec22882a11946343430981d110fe405c2db8a350eb61d5c10483c70c5e18a412b85c116020772440c08111022b044d0803a9583020c3b388811a1a184c0828ac108412b7610a825703b92b06213803b07da0fcc1508ca303a243aa4d0c3bb0752008401182989167307402f88b31782003c00580f718f2017462840838ece020c689488986421c7a104c427078d020e082803b01063304011810d0f6e10741f683f304111ede040875b0eae1d543178629049a16ec38f410d81021d6c3ab87550e3a04342dd9044841300ec0418cc100460414210842507e2109c282852b097a0f1c67d89a110550206104803b020a1d643aa82a10b7e095412883210c4a108c2828081007e44743698c9705ca) (ReplayFast.packedGroup 6 0x8a42ee88931cae081c10982770c7a084410a81970bf603340098dea8bf700040568035056b1dfc3c7419787e6009c0ea81d103a63cec11485dd040e084c14188931cae080c1fd84031e923d345be83ef09ae13442bc8f4b032e11c407985b3086a154c28a8deb1ea2033425488ea832f07540e883fb1e920fcc0e98f3b0bba081c1f78eb108063d34567802709a2422426b8f4b0452084c141820305120efc25e863d04ee224c72b8bbd00020ad41e0848b10ae1e4405680af0196068c77c8197019a37aa0cbc26f032e024215ac8f7122a04a4478420783a207540e98f3b00463d243ab8207100a0f644188fff003635a415a85050846109c2dac3fb078d0ad611481d503a2074c79d85dd0eae083412882b504aa0c840118f49040e20141ec8835118e3ac400d88931cae2ef42da903f1e961a1c2df831b0daa1cec3898f5310c614ac47e8ef886370c6c2fd824a900b1d5c11481d503a2074c79d85dd041a008c7a48eb1040612f42638f4b0d0e1b7436c831b04aa0e0c5e7475783a207540e98f3b00463d2475880090bba08a4144828d0eae12f42638f4b0d0e1b7425085750a561d223abc1d103aa074c79d863d04ee006c6b480231e923ac400482290bba224c72b8bbd00020f6441a907f015a02bc06681a31bd63be43ab81d103aa141481f8c0e8fcf23bc1df47a589ea422231ec1d503a2074c79d828b1cae0a347a78203087a10fc7a4832d8046177c1f88c071859081e0e881d503a63cec114908d1e922ef421e8207040a006c72b8213087e17647a7420783a207540e98f3b045242347a48bbd087a081472b832d087e23d47a780a10bb2199410388e28453080c0ea81d103a63cec114828b003e0bd42ee82f3181508a60ea81d104523ac21b0c5d313910af62958a0e84c309541aa825084530af40e881d504c2395c5de81d31e76080c11482f50bba0bcc1b083bf050609445e782b704ca2c2c4718deb019a35a21b0c1d503a2074c79d8f49177a23ec2ee84c71e961a1c72b8361087a10fc7a7828d0cca16fc241c61904a10d865de88f903a207547a488fb098e3d2c72b81d31e760d8477c848306420ccc1ac83551ea623fc31e86fd120215f43a48777851a094231ec7fd0eb5120e138825286c32ef407d8331090508a60e881d504c23d2472b81a31df20cb41b082288907064c0bd436183aa07441988bbd04a60d840bf85050a5a2e7c7a5432d83aa074472b81d31e7610f421f809f01523d3c14685d90cca1084473847b0f4908a60ea81d11cae068c77c82bd04c23d241728229065a131c7a580fb0d0e1dda196c3d916e204d2114c1d503a2395c0d782bd03a63cec101812b124208a413b809d11da11dc3d28927065a24ac1c382f3077e0adc128432d8e7609dc0ea81d103a63cec335863d1e9e1764331422983a207541308f4907b220d483f82bd1cae323464481d31e76080c00085b5121e02b41418289051a08041df8f4f120a0c2c40282a90452244c1a3833f1216093448d42bd83a207541308f491cae0b940e98f3b040600042da84bd18620f6441a883720fe1f1c3d382bd04ee0a0c144828d040202bc0568f4f100a1934155837b09063be441c8135183a07440ea81d31e76080c60c81d103aa3234644833d0d8608a44818907065a0c244b2422983a2074c01483050fce08a241cc1d103aa3ac2241c00103aa074472b82611e9212f461883d9106a41fc15e827717e90af60e881d50d9e074c79d8203057a1764331825504a20df41aa82b918310af60e881d504c23d2425e8c3107b220dc36782bd0af2411c22d825508e209441be842306aa14142478f4b0a5a20e215ec1d503a2395c5de81d31e7623e44868925013a23a461a8f4f0c7a248c2ee8483040e0af433e8c3984762c2a61ac5d90cd130c60e881d504c23d2472b81d31e7610f421f8f4f051a1764367866898172f3c10747a5857a2b0c078426183aa074472b82e503a63cec1018261097a301c6058ef917ce09dc616843d1d6200040d18137015e41fc3d24c2d985a1092607c52d1e95302e0ea81d1181e301c0e98f3b0406147c6058c2d804610845be8c2589e20592607c1d503a22ef40e98f3b0406303c2118be70ab20a0c144817f183b0cc460cc2f3077d303e6038c0e982b1a0c08b4c0f84061094605c44909a216ca603c5710af210925ffc28d10c523f60d188fc84c307540e8826103a63cec01185df089e0fc25fcc3110dee1adc08b476b86721daa477c27111cb0ccc129426197f214140ea81d103a63cec01185df07e210f41f784731cae2ef4101841d08a22f9c13b82830512080413085b30a3e14742a78ef91ea61d2475881a30eb623fc37f890084c307440ea8f4f03a63cec01185df07e210f41f784731cae000427e840908163d346b480f311ca226413080ad019a29f46f548e583aa07442da864914fa37ac06688e50bca23ba53ec27314f92fe60ea81d103a63cec01185df07e210f41f7847307e6395c10180010846109c5f38277078e209c3c880ad086616cc2058d69019a10dc6f54bf5815e068c7584be78bbe008c5f34bed84a20df41868bc897cf083c186825506fa2f3e5e7825497bf15fc0de4bbd97ce2f7c0ea81d1177a074c79d8255051206f25efcbdf17cf15fc2bb842497bf0e045de81bc97af0e040de4bbd83aa07440e98f3b008a))))) (q (q (q (ReplayFast.packedGroup 6 0x27340a98a1a817b2f745f18be90b5a0ed42d883b9003202f45ca8249083208841fe869a952f2f745f18be90b5a0ed40e781c90b620ee40618019172a092420c822107fa18ee54f8a970c762a7261ac1cf03920a4c22c80c6971f073c0e48b8e9863304c2968c00927b00742d681cf0b620734208893d00b530962968c68983b41840ee4be599be2f6e1fd8b138436299a540c3b5075e0ee41d38abf0a5a2f52538ca710a5a337c1fd8bb694e331a41fd8ba49457073c0e481cb01160244002841d0185229645282c4944b004c04649d9839e29f24cacba1043630ca4c1c6e70d51252619081cf039609dc126808b1291256e2ea89598d0e16fa4a4cbd317ba434c5f0493d876a0ee4125801b048d08060098200926705045a58798882f0e341c78b130231082e0e7843714f908060e781c9126625240e589b7082e28ac518820b1232286c1008a25000a03045e68099076a0ebc1dc83a7002e2f6410181cb039a2562499c20b001e2e5449e841717b624cc48c895a92cf29c440c495b874e0ee41da83af002e2f6410181cb039a30744acd05d00061f544178a809267003c5ca893d1456105c00b81cf12ce24cc5f081cf12b60e9c1dc83b5075e2f647f282e30ff61e0401a8215044e2fa42e985c30dce1832499c00f172a105c00b8005039607341648121094624cc3c283c892670e9c1dc83b5075e2f640e78215044e2fa42e9820f03b209344ac4919839e073410a802900b62e52105c007000a073c0e481cb039a24cc4c1898b082e28ac4ec8997132a082c5e98919097a0fbc5f184c717ca1a1c24e84a3184a00fe01f8830984b0f5400281cf039210f404f80c3179924661018c1d12312f6e00381c903960c840aa817b17a928ae20b800505ca2f6c13b8a2b042a17741084bdb800a2f6a515c0171456003c5ca4c1d812e30945e64a2b874e0ee41da83af17b207245e98c0f082e009c1258c1d0f0200dc01a812905fa30c4515851505c530c60e68bd31712080c0e582c906920484251888107920a8c4178003184a2f3404d805d03160bac5f04c25800a2f0260ec1cb039a1f444138a809833128c0904c0f8392073450d81291325105e1da81cf03920ebc1dc83a7039a2f7420b805b172a005c5ec821b12ae286c4c989d91832303c0fc4c19839607343f087d9146a405c540c3c903be278e25182c90241276600281cf039227624aec1cf039a2a044cb802912b9276613b809d01822f3220bc3b50772005c20b493d804e0ed40e781cb0772073449e8983005227344ec89e30402005c12249e3839a072c4c181c9136e278c607c12917a527660e581c9136e073c49e80050182276404e8bcc80d7073c0e5806b00da24f2605c40307f22ec2603c4370c5e1c642114bf5803608dc02d8bbd861e0842475c47711d52df611b814d00b5233e189830b042109a613488ce929f103400e83ec926b253c094893495af170456b4673887e19ca0a7c2ab08de053a584c30909da050c58480e496e30c34157820104912d6e18486e096b3144c2464b0b89ee13bc1f74aa3884611242278b490aa214ca4b2c48b125740dc1e4492788a6108241ac835154619f2492c5df0046238c1f884f10835248e1598b83106a238a45bc01f0bb222da490c5d30c15247e2ee909a923b116421042dd85ba0efa48dc77f0069245e263848a922b128c08f4913832205ea488c2310022006c2e285d3154207c41d8890f84220e14185803a921b106c1f748f58946048a16bc2d703d50cf6141824d0679097612e81f0867b08cc2e2825104a60cf45ac8289061623d20f9c26b03e5242e5c19084921309b42e4862c920f153c314490584da07ba481c6850fd924062e288ff8b9e426a47ec5cb031907ce128825316a207ca475c2b1016e03c2103c4a905a501de03b826d040e01dc10185c911d623cc57648fb87160e0c12a48f9870a427a47bc42111db10941f683f10eaf15c4612429b84da172431841f3802a09ac14d875711da07ca47ac353077d23c6002825304a207bc0f988e906a623c2476c35311d923ce129825111e30dfc476c2af077d23ae03b801711d307cc18981ee91cf100c1e3475784d6005414d831303e5081e03b82690eae081c46748e380462df241cc0cd006920d623f867c8bf7004411885fa900b007c2ec829704251e163c280348eaf172403b463d8332024a2fdc1ef06b607c219ec2330ba607bc12ec005042108a601183f0840f005c03b41978022247a03bc07703aa07440e98f3b0452177410382130506080c1448211032e35a411b83bf067a08ec31e828d177a323464488ef04e2094c1a983590bf618ac2dd85c704ba0bec2bec6d50dba13cc37b42fb8afa1d2212ec1d1122e23e4484892312220dcc152825d05f62d6a2fdcb83168611ec48e407783a207542fd8deb03a63cec2ee8229040e08440cb8d690476084c1418203051208dc1df863d084e09c4129835706b218bc5c1890900ee23ca2fdc1d503a2074c79d82290bba081c109828304060a2410881971ad208dc1df826f001a20941ab84370125065e0e881d503a63cec11485dd040e084c10882150c7a09dc4498e57032e17ec0668deb086e1d5a3c2c785105d1d5e0e881d503a63cec11485dd1126395c103821304ee18f41088215032e17ec0668deb01961d5c139808e8eaf07440ea81d31e76) (q (ReplayFast.packedGroup 6 0x16b41da83af0b620b2417182c50ffe413424784bd07de145420d406d839e07245da406987be10744ec400187be10740e781cb12be249c34d83df083a249c1dc83a708a20a6405e83b5039e07240e581cd000214144ec82550d260c8417b8949179a2ff4176903312c22884095806d00d2252a4b0c1cb039a2664036897e9293017c4a48bea92bf0f7c20e89d9195a0f7c20e80bd076a073c0e481cb074e0734000850517c601846348cc712c205ec19082f712be30fa4b0cbe300c203dc634495f85da40cc510806d00d2257a4a4c05f04fe409c1768bd29233246402f806317a924665e6806118011a6e604805f144a2f721efcb0f039e0724061801f12de2e3c2108427017a072c5ed894907be206c515825718160f1c4138ff107ae131c61b899512c10f7e4a48bdb0b5a02f42428b0f171e167c0e781c90186136c1dc896f07be0ed400f82490b62106434d89fb12e22ea448c8c3693f72e94617891987fa131c48c4971961e25bc1ef81cf0392030c00f8b8f12922f6c61a85ad017a12142cf84db07720ed41248009000a031c13b85b10832072c1d385050a6205ec3a482f70642093436b86f70cfe1b742dc81ef12e2316c62789950c2610524b8c4c714e224641fe8bac92932f6c58781cf0392030c00f8009018e09dc4b78b8f0842109c1ef81cb195a30fc4b8869b18d205ec4a48cc692e32e3c5d881cf0396206c5158c9104ae302c5894919839e072c0e68971133e27ec54c806912312f6e58781cf0392030c1da83df075e0e9c1dc8ae5003e32d44b78bbb171e338c0048421084e02f40e58505187a31c434d881b1456326412b8bda987b07240e5817b199e0c845384b0f87be2c3c60b805f161a2fa2618c61f04a130467f48b9590322c9e13b8b26961f108421383df017a07240e581cd0a0a2c34608805f00c62f543498b95161e0f1a5cac3b5039e0ee40e683f307f2100c5f18b9511c6007402d80550022091a608c421084e073c0e68bcd00c230043498c11078e0fcc1fc8403154e2e6c00e8c25801e0152608c1c903960734587c82f10562004823848d094603dc090817b05920c8416242018b6216b4033800d08362e6c2018200957f01ac1004a53839e07240e68097025e24d21efc5150b9e425428280bd0b4e167c24286850a660f7c24285ad0b4e073c0e584bb075e0ed40e6881b131b0b8c090496194ce30ca1efc421084e0f7c2e781c903962e3c349896117e22f4c4c68a53001205ec1908647103212f43ff83e9146a0fcc1e34a53961e1ffc608498d876a0ebc1dc83a705ca0bb45ee802311c608441f98215046612a44c68bd892c3017c6108bfd12c20b941768c090046238c10883f3042a08cc2548c05131b0b3c564496180be2ff461084850b5a0ed40e781c90396169c1d381cd131a12f41f8802305ee12ec51084a900d225824c6c1c9039600044c2903287bf12142d6859f0392072c1ef82050d262a9c26d898d00be2ff4263848f10be200455f863b839e07240e581cd0c7526365538bcd17a612142d6859f039e07240e684c709b6123c4c6885f1002304449a81290136294a608c1c903962afe4c28818954f2f8c02f8c1087bf073c0e481cb07be2f8c6568cc700be304406380c304ee00240bd8c3f12930c8486943df890a16b42cf81cf0392072c0e683df17ba32a402f8c09018600240bd84db186e0c84263863b0c8d0f7e34285bb0392072c1ef8949130b0c8485d49498d2625244c28a7117f92a06309901a94e3131c1768646930b073c0e480a3014e02644a649498d26409c1768bd300be2ff2349cbe100be30321efc4850b5a167c1da81cf0392072c1d381cd186a25bc06380c30e9209dc002800902f6136c17b824d12921b5c1ef84c7091e215c7f68fe90c772614034893487bf0ebc2d3873918b6313c309862b0c0207bc4ca8414817b167c0e781c90396169c05e85cf15022ed41ef80c7018609dc00490950d0a1a1c6658cb10a663114176869302f50f7e31d8a81186a2e3c10583b5075e0ee41d38001087a29c455f8be317d62e542958bf70c260fec1ef4a71883a018431d8a81171e16b42d8841314e201aa31dca81171e25bc20e863a95032a04030805f18612a061058bcd00c62a024b7c1cf0392418a31dc0bd0b9e082c1da83af07720e9c31d8061153e2afa31dc0bd0b9e25bc31d8a9f8d0e425231dc20b1502017c61881cf039200640608277186a2ed4210843d039a00046368cb119ea14c467e86130b6e1054832821517460f5205ec20b0b5a0ed40e781c90b620ee40e680bd1502017c6188b8f176a18ec00c8a97953e091c008841100a927e607b8c6c8c7702f41058a8100be30c45c7896f186a073c0e48bb50b5a167c1da85b107720734124841913f201ac20e863b19622edc67884db188a088454c89930256286a31dc3b9076a09242d8867d0b3e0e9c295852d0e9231c46308c77174a088431d49f9952e14b463883fd174925be6128cde80d7073c0e5806b12de01a44fc4a97976e0ff467840bd8416167c1da81cf03920ebc2d883b9074e07340318061179a2afc5c78bb50a562f8c5ee8c3517d61d2433e8a97087a02f406082770d362a7c10a824703f600443f0805520ca2a9a54fc5ad039e16c40e6841100b51a6e0308bdd17c62fa42d683b50392072c2d883b9172a092420c822107fa) (ReplayFast.packedGroup 6 0x21c21a4c153039e25a430e8627165a2c74039854706921f1408c4349839e25a423781db909210b20a9c17f039228fc0a981cf12d207344ce8395072e0d340c3834906a22adc5738b310c3a2cb434e802903b62a4434588168d3b073c4b4846f039a26742d680e715161e7427384ed114e2c9451786750bc227ea0edcab715ce073c4b481cd133a080c1da83b9004e00a40158a91162e41740f287d50496076c270869d194131de39984690f69037e155846f01bd31c60e581cf128627bc0bf82a30556274c30e8a08989b167c1d38749174719fc8404aef8c362912422c46900e62074422842c8e5705fc396868b0392072c0e68aef01b630f40e481cb136a0dec2b289f5148a14ec5d1872a8e5b1a2c0bf81c90396056c0b08aef01b61c2c2b1836f14b6271c1a2872d17472334597c8db0e81296e0e681cb187928260e481cb1412055452d4b2b80520c1407381870ef92be62d883b90cfe1b9c840867c95df1ae408b4a2f82fe28bc5974a8782fe07240e58a8694bb0dbc3a04a2f8392072c52e49e182fe07240e58af9145e055c4f048c58c4223123c9c5dd0b7d05fe0bf842504aa094c21186270e421c1e32f8c4c8e0b0fcc303417f8392072c0bf8c830b5a0ed41d785a707720e9c12a82770e0a0a342ea8c610f26045c63e842504a61144211843d0cbe09b4634862518be16fc3438ba3157a12ec386870709522caa3c9c7050baa094c211826d0c4a2bba382c1c9039605fc2d683b50b620ee4382825304da317c211862515de17742e785db18c231c4208824718d20fe43c94aef8392072c0bf8c5f0b5a0ed41d785a707720e9c08b85bf18fa1a1c55e84bb18ca0b8c25482cf15dd1c160e481cb02fe095413b8705180207240e5817f04a609b462f8c77008a31846418613084a114c21e8c691747080c0e781cd205210547f8821504360f545d18ba48e0b07240e5817f1906167c1d3874904aa20945ea83b5039e0ebc2d383b9012a0a642ee811718ca1ce463e8705019a2e944d18c5f059e094c2118257084e18940f085bf0faa1a1c51a90351579320633b85cd0cc531e62ea811698eb1a1c83b4a6188b210924d3c2ab0ce1222e155846f111525b627689a692d710dc211470592d61c1437e896c92d725ac385897a8d631ac438286ff14c11ac63588a3e98df203c1974b15962a207a499c1cb039207344be84e309da26fc35d89c48ef343dc0a241ad835a11bc15587cb073e06243ce810f0ef2068c0a041ad855606b201ec2ab09da0c241a8803d035b06b40d3893298d7043c0a0403d86a2152423782ab09da0c243e581a50079319e0e48a3f03960dec1b980db0d7a2be2631c10f09d6310262ec5ad03920c141808a1d145a1a8c41148e191c21d0262cc1c903960da41b78a3318a31af406d4c31860a30c2626c59f074e311e5f58748988300ac0a24c198396073460c4c3d8d421a7c0904c3180520a9c1b84bfb804e10625f5c6850e452f6e0e481cb02c2056c38289c697a3073c0e4894705562902506c1c90396290c0ab89f293eb07240e589f49417073c0e4894708de118c5208653147526060e481cb039a26040ab8988864b073c0df81cb039a27bc5068a0b1286261c504832506521d3c18482ab08de1df4454867094bb282c0aa8a5c96df05542a48a5e931f07240e581cd131e05544c3497982520bf44bc81b4961f07240e5870b0dfe2a1a522c1c903961bf44fac9f514892b364b8883b07a92afe004852b16ae12642a98aab961616ca553c82710563fc482383d51676123254cc38b0cb6177414c4a5380120fb41f883f3097a259223fc41b08fe11e4317490d92c22432515cbfb00be2f42513c1c50382131c0994a258f76059a510c551033d27ee18b86a30ded0ade15b80f49333018c001497f852609524bbd0d90eae2b324b8c1d3000525861f7847307e1257e22884211862199208bc67f022d1c9634287249297078c28990a09293108c2388424926b10bc3ac48f18d021cd439147638c9e11d623a867c8d370a3c14283be82e3001c0b8809282df16642cd816e8d27078425582c48c771724478448988e21a245a68689141e2dbc24f43df801a3fda0f4c48d20da1c4205ec14700a501b61b6832f12ee06ca035c76310ad01a64008c10800300041ef841d017a141403481e900da141405e83df083a00040f4843d207e131c007806a80d30f7c20e81cf0396289403441e9887a073c0e5903f098e07a40468bd283d30f342d685b117a600342098ba107f62afa04cc3d915561222036c00107be018421e80bd0a0a01b45cf8c2e80db00041ef8459083a10f405e859f074e14142988749207e16b424283cd0b3e136c1da81cf039216c41d381cd098e2ed417b86d700d6006402a80530c0a1042035c3cd0b5a16c42098ba107f601aa034c5b10b3e0f7c00083cd08b602f4282891901ee246434983cd090a16b42cf81cf0392072c0e6817b064201a45e684db17a6131c5388647126a2f745298099051a289a034c919039607240bd83210d26017c1e684850b5a167c26d8bfd098e18ec3234001800201a40368aa71232008c0f480bd000201a403689190d262a9c2ef8023090a16b41da81c90396169c1dc81cd0a0a03dc0bd800b0642003c34d8121094612ec246885f1002206417282110a2a092a34dc919039607240bd83210d26))) (q (ReplayFast.packedGroup 6 0xbf418489e5145e1af406d856f0e8106b60e5803d13de07244e0836d039a261c0e7894302fe16b40df83b90b22162c234846f08c6287c5048a030c3e186c54389d502021cc446c877d060a0bf418489cf13ca28bc300876317f104060bf859f0392072c1d386f90dfe038606d86530e9100f60bf81c9007a263c0aa8101035a03841c7832918b228bc27681bb150e2dbc09f88d3169605140bf803d02aa07240e78951131e04040d680e1071e0ca40dd8b6f150e04fc46b8c63149a2354308836b14520da45198027005228745b885e10c06213c50441bb82fe00f44c78155020206b407081c903960dbc06d836b14520da451981cf12a20d0c0dd8a0908de096c4d686270c46294403985470692229c425842c8693073c0e4895108de167c1d389a7060f18cc3a486cd2135096e237807104be1fcc55d879d113e039c33a8027005217845b88a1c8377167c2d883b9074e185432a867d11fe1d220d6c1cf039205fc01e815512a2072c3a9874f1412297c30d861d14a202440398b888203073c0e4817f007a05544a8859f03960e9c151829d055626b45148a090c3a04040c4c655188d04060e781c902fe00f40aa8951055628240e582a3135a187c528861d16de2a1c1a186b1027e235c0dd810081c307240bf803d02aa0d0c4c781bf03960ebc2d380e10b06138c27384ed09d6296452b8a2f149a1aec62e80db0efa238437c8b0f0d3e1ce2070c1c902fe00f40aa898f0396038417e8309060228cc5178a2d0d7a036c0a98a8716de2c3c09f88cd11b61d042b486c314b1054e1d785a70d420466392873881c3073c0e4817f007a05544a88343131e16b40df81cb0b621dbc3be90bd073e212430888d920e2043c6318a4d023230c40a980e10f962dbc2a38a1f028a186c0138a090836178406f40e182fe00f40aa81c9143a29340e78951068616c41dc8581031219c450486030cfa038454387310d62194c32a83e314a903860e781c902fe00f40aa89510396187407089ac8313160404a81c902fe00f40aa81cf12a2167c0e585b1074e18cc2208a5508b60f6c1ee8a590ad2036c3a486850e46231452880730859054e0df803d068642f408c877d11b21dbc308886d039e07240bf815512a2167c0e583a70312038c2c0807100e626b450f86270c3e2a1c5048731134e1be435886330e9104660e781c902fe00f40aa89510686072c234846f143e282430f89ad00e217f201ec17f039e07240df81cb0772073451f899d12d2054c08c825b060e28bc3a884ed007a171c4788c4d01b60dec0d68b2d073617841a48b210ec6045a1a4c1bf02fe072451f81cf12d207344ce8307145e1d44276825b02a6072c01e85c711e2313406d837b035a2cb42b7811908c6027c0c482a3156e1874543854910f2235c39941898ede1f2c436818901c500f60e6899d060e28bc276875104b6054c0e78969039228fc0bf81bf03960ebc2d38349165a00f4155846f035a2cc41bd81a9034a0ddc1b9873901b62c2456589e10e2a009c014802b15222c5c2708b708693072451f817f0b3e072c2d883b9074e0d241bd837701b62b2c32a867d0e92124e2e784178d0a42521a4c1cd133a0c1c51784ed0ea2096c08c8153039e25a40df81cb0b620ee41cd85e10cfa0d243be87c511b22adc0388bf10122186c54385490e650d260e6899d060e28bc27687510232054c0e78969039228fc0bf81bf03960a8c14e8ab715960d2430f8655150e2c7406d85490e6611a42b787b487371d4424986e51662230430e877d05462ada183c25b0232054c0e78969039a26740bf85ad076a06fc633830717221bdc2f080df165a21bc2ff8a9100b600a45e2430782fe319c12d811902a6073c4b481cd133a072451f81bf0396171c4788c4d01b61d341838b2d055606b43be858909ce236459287330d3e2cc2183c5c715f1096e08c8153039e25a40e6899d039228fc0bf81bf03960e6c17e8309060227845178ae70d7a036c2b783070d421a8c5438b250a92139c399825b11ae01c40398879156e287c237861f16590c1e0e6899d061228bc17e89e10b5a2d9208cc1cd133a16b4345811905fa0c244f08b65145d04660e7896902322adc1518153039a26740bf81bf060e163c2c484ed01c228bc0dd8c67073d0c1e1d785a70d16105c5988739039e25a408c8ab700e20a8c0e6899d0b5a16c41838b170d3a162c2a18a8b164a009c0148a91083612ec34484e08d3b073c4b481cd133a046455b8307162e01c4151868b02a6072451f817f0b5a06fc070834f0f8606ec0148b4b1522050441181a5145e1d441cf4417839e25a408c8ab700e20a8c0e6899d039228fc0bf85490d3a28bc276830910f6069420b469d8d16073c4b48119156e0a8c34e8b2d0e9e054c0e6899d02fe16b41da81bf0dee319c43785ff15222c5c1828c63073d04663458153039e25a40e6899d039228fc0bf85ad076a0d24543874f0a921f141cc82a705562a44596886f0c3e28bc58e84ed08d201cc08c81c30f86069c5a581408f8b0d245438549039e25a434e8b2d0c3e2c74234807303b6073c4b48349150e1a74596861f163a054c3e281008d3b15243a78153039e25a40e6899d039228fc0bf85ad076a06fc0e5803d08de28bc37b8c670bc2213c45388a90c221e743be8b2b05fa2a444f088230d7a2c5c06d84eb0ade) (q (ReplayFast.packedGroup 6 0x1bdc2e78101027a039c0388073135a28e4313909513ea1acc35b86b50d0a1ac43aa8c5a827b07240e78947076a16b437b81010bc207344c48029054e0c143cd879d1696229c33a8a410bfe054c51b410188de11b452085ff146d034e01e817f0b5a0ed40e781cb02021cac37b80d30282260449d813d034e11bc23689f10bfe27a20d3c1cf039624ec4e58029054e069c072413d839e072c49d89cb00520c140e489b5076a16b437b85e1034606b44f8884f114e043c09e41ad839e07342ff805b1741069e0e781cb1276272c01482a7060a0ed42d686f70bc21e6c3ce8b4b114e19d44f885ff13d2054e275814482830ed42d6803d0e561bdc2f0817f039e07240e581cd02c224dc4be814113560c14153802902a6270c2ff867700b626dc5df84eb08da069c3f5822b035a2c6407241ad83ea07240e583b9074e025413f8299135d069e0e581cf039224dc23681cd12fa13ac2cf85b10f3a20540728405012a0f3421f845b1375054e0e481cd039605fc01e816112fa073c49b8029109e227445388db02a624cc06d870b14b9054e08783050289034e0bf803d02020ed42d6872b0dee1784069882302a6080c0e781c9037e072c4c0893b136a27c44f4815f0aca1d4c237884f09d6229c43c85390a6e2aa20a9c3b50b5a00f439586f70bc205fc10181cf039206fc0e581cd02c6058449b897d138626dc3a9846f109e13ac3088003105e0504438853914d9050601e817f0392072c2b1855f01b61aec4df41018392072c50681611389034e01e85ad076a072c06989f30e5621ba069c03d02fe16b41da81c9039605844e2872d10dd00f60bf85ad076a073c0e5803d13de250c0a082a3054e0aac4e989cf141218640698a2f15f221ba069c03d028205fc0e589ef039e250c1558a0901a60a9c4e7829d13b60e640e489c1039a261c1d384ed0202050c094886713c9040601e814118e22a1c0e581cf12860a8c4e9817f13de0aac504861f140215142348397073a07244e081bf0f5e2d2c1f0881f0e6215b40808a0281b3068c0d58a130285034e0e581cf12860a9c4e7829d13b60a8c4e981cd130e0ed42d883b9004e00ac06c80d313fa180c12582490cfa09d414b8bcc828307240e5803d138207344c381cf128627bc0bf81bb034e02540d1809d013e276c5018349035a0e5419f89df02a628bc2768141039600f40dd81a7012a07244e081cf128602744ed809f14060d244f7817f01b60ca40d5836d165e1eb20d6c1c9039605fc01e81bb034e02544e081cf128602744ed809f14060d2406d874d065206ac0d189ef06da07344c381bf035a0e6c517825b07c72cbc3ca439b89da0c245b443498b3e0ee41d3865f15321d24192c8c5084506b619481cb007a07244e081cf1286069c04e89db02fe06ac04a81bb13de05741b681cd130e080c1da81bf0772009c014802b139e27f482e81ad145e1d4418487950f32236c85683250e82036c38a8a9909c21fb41254329839600f40e489c102fe06ec4f7815d04060ebc2d38328834f06ec0e5803d13de05fc0e489c102ba080c1d785a7034e0ca637c87390b8e313406d87090fc5069e0e5803d13de05fc0e489c102ba07344c381cf1286080c0d380270052273c82e87d506520d0419f89d303ba277c41081e5008a3012194c1cd039600f44c381bb039e250c0d38029139e00ac4fe81ad145e0c243a889ef02fe07244e0820302ba4174013836d0b5a0ed40df85b107721e543cc88db215a0c94392871509c21064124824b0bbe1fb2192c1cd039600f44c389cf13fa06b4517830909da223c4f781c913820db40bf8203075e169c39c868b0b8e313437280db0ade1d0c59a85ea835b07340e585ad187a208a0d3c1cb039e00f44a181ad01ca1e5c46d879d13de07244e0836d039a261c0bf8325145e2c24094812b034e279450387410d9e036a192c1bb039600f44f781c913820db40df825b06520e7c1a0833f13a6277c31181530d660c92194c1cb007a27bc0bf81c90ea61d345c98a0901b61c5430a83258d7216fa12dc1cd039600f44c382fd060227944ef86bd02a506ee0d681cb007a27bc0bf81c9138205741b681cf12862a1c0dd85810a8a096c19280db06520d240728b2f0f2d0d260e681cb130e073c4a18343840600ac4fb4329864a1c840e481cb02fe06ec12d803d1382068c62d43258396072401e89c1039e250c1928a030652027438389da865300f40e5832514062a1c0dd8541140a07240bf8545143e16044f783450e9e06b44e0836d039a261c0e78943037e25e44f286bd145e0c243b7839f10da1f3407281b5004e00ac09589fd140e0f6c4194325839600f454381bb0a8228140e4817f0a8a287c2c089ef068a1d3c0d689c106da07344c381cf128606fc04f897913ca1af451783090ede21b442980e5004e00ac4fe8833079a110a12dca870392072c01e89c1039e250c4f7817f0b3e0e9c37c86ff0e52040406d8a030e92027c2ea811718420a4c06341bb839600f44f78a87068a1d3c0d681c913820db40e68987039e250c0bf81bf03761bfc06d81011406027c2b6897912da279435e8a2e82031be42cf83a70392072c0bf8a87007a27bc37f80db0e92175431985ad076a040408b83250dee1acc56b41bb839600f44f783450e9e07244e0836d039a261c0bf81bf0e62233446c88db0efa) (ReplayFast.packedGroup 6 0x7240e5817f008e171c4788c4d01b600f44da8565039e24ec345807313020c242768751037e027406989f101b20e5c15189d10c3e18744f58c7713e903660e581bf1302073c49d81c9136a159406989f106f604fc234811915de27aa069c2ab08de04fa04ec17f008e23c401e850b0a12012c67e404780e605fc01e8981061213b43a881cf037e072c069856502ae24ec07089f1055611bc02389d1013a04fc29d853913ea189c4f5409d839600f40bf80d302ae011c4e881cf127603844f8856500e6260427687510b5a06fc2d88027005627a404e89f50c4e27ac29c82c30bc2106a04ec03d02fe034c0ab81cb1302073c49d80291396009c02389d101c227c423782ab0aca01cc18484ed0ea20ed40df83b90a760b0c2ca80e70bc21df4125834b03ca2772023c03d02fe034c0ab815f1302036429c81a502fe00f406c853b13ea034c0ab81cb039e24ec07089f108de0aac0af807313020c2427682030392011c04a81a3013a027c0a189d713da1ecc1a4861101b619c431a87e2834b072c0e783431275011e0e781cb127611bc155804681b3073c0e5803d02fe034c0ab893b01c227c423782ab0aca057c0398981061213b43a88203037e06b444582c30f0e165443c89cb0bc21f243d080e7073e0d1c06c810113ae18e43f140d981b20392080c03d02fe057c03989810612080c1da83b9004e09245b8905d03ea27843ff8129058a0bba073c07302fe00f44c084ed039e072c0698157127603844f8846f0ea215940df85950f420b0c2f08309035a272c15581a906ee0dcc07289d713c2009c5b840e1839e072c01e817f01a6055c49d856500e6260418484ed0ea2167c0e481bf074e06ec07089cb0202165443c87a121ee235c0d389d10546039c4f5861b034a27d44ea86f90dfa1f2c06d83770e9219544eb41a78376073c0e5893b13020c2427683b5077218744fa824113ba07940a280270056092c30189e881cf073c0e5893b0b5a16c4151807501ce009c01589e90c06106a0d2c1bb0396187c30d89d50e6227d2080c03d02fe034c0ab81cb01c2272c0e7893b00e626041848751039211a4231846d13d627b44f4861f0c06274408082a301b60dec0d3811881c305fc01e81570376073c0e5893b0aca01cc4c0830909da1d442cf81c9037e0e9c0d6846908c627ac4f6861b13ea069437c86fd01c106960ab81cb039e24ec0df89810aca06ec0d6846913d6186c4fa861f13aa00a415381190e6206944698b4b028506ee0e5853b0a7227d430d89ea835b00a4153813f81b216543d080e48233073c0e5893b037e162c23489eb0c3e186c4ea89f50efa236439840d380e605fc01e8981061213b40e781c90396251c4da853d01a62864014813f023211a42378a391482187c4d6834d00e20d3a09fc1c901a628640e7894700e600f40bf859f074e04fc234846f141628e452087490c362faa09fc9810392073c4a38029039626d429e830909da1d440df83af0b4e1de446c88a90b2a14442b0813f147627d439c87150282290408081538b9e42520a0c5e5109d034e0e481cf128e05fc0e585b10772034c5e882a3053a26b4511861f147211a408c81410caa19f2069c03d0392072c4da853d039e251c039817f13020c242768751037e034c06d8563027a28dc0a981a7023211a423784631472290451d861f0c362e0c4d689f514460d34398837915c504660bf803d0392072c06d81a70ac626d429e8073130213b43a881bf075e169c43c88d7027e04644fa41a7875e169c37c87391489054e0e481cf128e06fc2f0860302a504f6015846d1629034e01e81c9039626d429e81cf128e01cc0bf8981061213b43a881bf01a604f42f0814102a70b0c52041418b3e0e9c33b85f1082e1d2209ec1c9039e251c2d681bf0b620ee409e8a410cfa04043198a0b0caa28ec3c38595144641a487b87790142111c6208027079a106451b413d8b3e0ed40df83b9074e11bc44585950c661de43a480270d0a092412585dd0fd9034e0e4817f007a2604039859f074e16142b0855f147628f40698101148204f43a486c50d960c94391413d8392073c4a3830909da16b42d8863308a2269c45388a918c61de45fd8a36820316c41dc86530cf9034e0e4855f147a16142f080d30cea29042f886c52129034e2f08981061213b445090ad0dc501ce01e817f0b5a0ed40e781c9037e072c0e680d302ae14f40ad89471312290c039813d10461bdc4378a370bc2040452084eb0ea6213c4538c6310f20bf42b18c5113c104f6039803d02fe034c0ab81c902b6290c29e81cb0b620ee434585c711e2313452d80db13ea158c52283510e66233446d813d07222f443a186010c6619f209ec68b01a605fc01e815b02ae07245218a5b13ea0d4429e8733119a236c0e585c711e2313406d8a450ac604f41c78740827b1a2c069817f007a056c0ab81c91486296c4fa83510a7a1ccc46c88d70396171c4788c4d01b61d3403981bf0efa04f41ba89e0827b07240e68989039e251c2d68c63146e18143608bf880e700f40bf80d302ae07240ad8a43039a26240e789470a7a0ed40df81cb074e286418282a7005201cc34585c711e2313452d80db13ea1d3452283510e662f2c46c877d06ea27845c682f680e705fc01e80d302b607340e481571312073c4a38029054e290c2d683b50396)))) (q (q (ReplayFast.packedGroup 6 0x178a2f2ce9709523a2a2f1c21b134a14f420a444783a6111a2d7c00d0b221704586844912d610dc412827315862d0c5a882990c5e301c1d680728b2310dc586896b0ae6163e22d847714f9162e0c88589097613ec08e43998732412a04cc4c7086e02622c4c54b0aa6108a2c2c5b9081217dc2d985838aea19822c0c013024515be2258431084115b6832904d0ac70f64040c43d010115861fc8547960a0f2204cc4230842141421e80988a83086c4d281fb0a7b095c3fe453b83a20d42244c52b16ae122421245378a9616ca288d0170ff22172285c01d081a0fba284c4d7093914061678ab289db03e43f744eb84ee2b0a220c2cf0881139e4b885f488c712f40ac44478bea0bb4221d05b092e2c9c7f4444183c2095c1298321048110d680b900b0d25101625e82e5073b1b7c36c400d873a00321f1c7f707c3094c1d9cb51067500361a0800c873b20945868ac304e6195c60340918e761b72006c437104a2b0c4b58273012200341bf817306750e6e55383c8873314144b5439784de23921cac32b0a26191a1c8c4350b650e3e2998028871b0b3c1bdc32b0a260ea21aac757084902461d6835506ae00362118421001a02421bcd08921160dde27a83e886df1144586436b90be2d621a8d04b15b60d3e282834d884e108a1a4c42706870fcc4fb432589520c921a0c265050e0942194c4c7064b122c42b88551fe23ffc1e58b3707b10c1e21284210a0a0c1621382068607071c5ae42ef838e2112161c1c512f10a760ea8974852f1d3444242758ea60b0a131c1c71115096e0ea90da8483074480a4043838a010a06fc2a301bd08ae0ea8998845330b40a1420383a2417206ec5cd01b90276155809c83cb175c4af41bb97ce42320d6c28304c5069e00f90a2834b09b431d418989da2d6a0bfc013112d056e2e78ace82b31a1483c41438bbe08a20a0c5d1129d04fe2ef85ae827b268c488411989fa208a080c31d0a01039e20183c881c711dc07840e18bbe16fa06ec6770c11036e1468e9681b30e941d982f681a714fc216409d88de038c3cf89a680e7153c39c404786b21c5c39c403d838a0c0485e400d88ee03cc078800d083a024a014c59f0392072c1d3817f007a00a40ad8161013a036c06980470b0216142b089bb00e6271c1a2873111aa184462381cb039e072449b86330ca6269c4e140738392072c0bf809d01b600f4014816102b6034c023855f137e1b2c03987150b7e188c1294073875e169c03940d3875e169c37c8bdb00e71ce42e38c4c808f07240e5817f013a036c039803d0052056c0e6816112fa13b40e789370ea2167c0df83a701a60e341b4836b136626bc06c8047138e1cc446b887908de06244e1404780e61d440bf803d0052056c0b081c9039a072c4be84ed01a60e3404e80db06d226cc1b589af01b2011c3fa8391039e24dc2cf81bf074e03744dc80df135a187431189c3060e222a06fc07504bd0376313825281b307240e583af0b4e14ec29c8537138e26e44de80d90cb62314181873881b3167c1d387490d9a2312069c1c9039605fc04e80db00e600f4014815b039a05844be830909da073c49b87510b5a167c0df85b1074e034c45480d9135a0d0415180470b1614ec29c89c71372186c4e180df0ce217842f18633136e1d2446285db0821011e46c81c9037e072c2ca8731008e271a06cc1cb039e072449b81bf01b21654234846f1372187c4e140d98392072c06e40d380e605fc01e802902b607240e681cb02c225f418481cf126e1d440df80d9135a034c06ec53b0a72271c31389b881a705fc0e581c9007a00a40b081bf00e61d440ad81cf126e07344be830901b226b404e80db09da167c1da83b9074e034c4e3804710e2184430e862313860aac44582c302821f2c31985e113560cfc3a489b10e2a07942df85dd048d03661a082a30ef9034e039817f007a00a40ad81c9039a072c0b0897d061213b40e789370ea206fc1a287310efa235c15582a310f2270c4d684690c3e26e204ec07302fe00f4014815b039207340e5816112fa0c2427681cf126e1d440df870b0ac60dbc04e89c70a760d1439888d711b221e43be846908de0a8c4dc89c30c3e26b204ec02906de00f42b1870b00e605fc0ad81c9039a072c0b0897d0612073c49b8751037e027429c89b90c36189c4e189ad05560d041f1409d82fe00f4014815b02c2011c1b785630e1601cc0e481cd039625f42768751037e2cbc3c340478396073c0e4893708d211bc4dc861b138500a60398751007a05fc0e781c9037e072c4c084ed0612011c2e388f10052055c29e8947189a036c2b1813d007a07240e5817f008e171c478802902ae313406d8563039e251c29e8073130213b43a881bf108a00f40bf802902b2080c4fb402982fe00f44c08203039e07240e5893b136a057c04e802b005214e44fb4029807a05fc0e481cb136a080c0e7893b130202740af905d005600a402385c711e2313406d837b0aca1a2c039830909da1d440df80d301b222fc46088790efa11a423789eb13e2187c30d89d481b3223c18484ed0ea2080c0df86e50bd62cd444540d38396073c49d817f007a260404e802b13d200a44e581c9136a011c2e388f1189a036c1bd856500e613b43a881bf05560a8c14e80dd13e227444eb878710f2180c30e87c911ae27d41208100813b) (q (ReplayFast.packedGroup 6 0x1f843ff897710f624442e38c1105da227a43dc1d50b8e21ec03089af1d921c6c71f8947113d21ee4bc89ad1ba6131c43d49af83aa131c44b49ad9c061c6c6df483d895220f24d5c06120b920b607b85c70b8226ac753882d1d5526ae4628977114e3cca416c4a9105a25da4d3c0f71df9267607b8f168f7f05b43df87fe931f1ffc16247798ef210924c4c3f9130f419451a8936930310944bec277087a01724bcc0f902e1253e4a78063034610f43b28ff9084a1eec12b850504a60c840b646cb887e0b7613f805c847b04e409841eb8fc23fa20b8c5c1086e2c344b58273104a2b0c0b88573170610ec6038532832f1b2c34d41038206065c14c410384d6001c15882af1036040c0f54197800e09ac38581ad032e1c5c081819903d608bc1df4197847a0b740cb4443888617d24bbc2cf0d2525d678b8ea51e161876167861c92db14c42124969a1ca1dca4a7c063129d257e2dd85b90dd21b4a4a8c2ed04362c8c0ef494f9ff214f402e494b80c61f8a4a3c3f900c626644fb883b1287109c59983d48d271f543ff869292770fe441d882f126f0f5459b8772926712b424c492b8dbe17b221dc0070875024e2a880928e37002442d466988b225fc14984250e3619a2491d05d122308743ea87e111cb077429e83b691c316e4004860091a70bb440c48d191f60cea44ec21d1139231626388b3a0ca4134040c0810f49213e42a885f202e213a454c7a5026e02a47f447af8656252a16bc86b0f5d08f611e82d6914f0fe4406c5af106e411c4188fff098e0f1c213880d0845227e2e08eec913b0bb40fe472d8e5a0f1a44bc74b1676096a17ec595026604dc87b82fc91170bcc1094885826604dc17ec2fd028921ee115856290eb03dc78c486f80c621b600185639076217c2b147fd8ffa02b2433c4c7175e16ba0bac00901d240140618175071215dc0dc485b978216e41458893034e2fb402248538fae213e400869290972c142da484588b21094004897f052603265b580c8906b083c109830d049520ce7a682211e7510d6167901b086a21fa047c0070436269404780349047100c1138a669043015402983f3042a299a40bc8570c8e1e8c40ac15d026d1fce17285908fd70cac1204175801210740ba80c28f930fec3e2c4a90e851f0e1fd83d48ef300243bc47b587f6151a3bcc0e90ef215dc06147b38a26184c825477980121de23d2c4c707b1023e12b80cb011d01ae263806b122d1e8625483288f3b10f42a3479b94f6039a3cbc5b7209617de51a85f68ef303a480280c30eaf0e240dc42d3884a1084282842705a51d5642d89168ea310f457e89f68e870f24396c5930b5f131c1eb4591851a084a04cc0990b2216bc01185b9119e20941a982e28d9f16e435886ce8e573a242548e928e530e442d9844908411c9621284210ae2153429947239cde12a47344721889e0e4238bc08b11a2024a1aec2e306ba047a38ac3150f491c2e0e581cf01151c1e0c2816a8dff108437ec5730a651b9611c820c8d9f002446782e28d630d6c1a982528d57245c1fd892a8c3b0bb430e4591801a164231ac6ab07a918767f188ab0ff6095c7f68a4f04a117961fd8ac8813316bc04c8561004613b460c85610bca17c221dc43b0c23066c04945e583a2004c01185c10bfa10dc586896b0bca1124227850509661844746861d091e12f409f82730d62024c27e8b448c3b1704823901b0c26187474d4611895218d430882408ac310dc586856112d51b3641d83d68d97004c0cc826f01151b0674284a91cfd12ce73a84a91cf50eee1be83be872310c41c840998b5e02641dd84b28d7b16ec2dc86bc8d771c6435d46bd899a2c2c24e46bb86b21ce2259c0990b5e16ec25980f9094210dc2b08b0c896712cc248896a8967170407c80130ce212cc2dd8581093e040427a85710b6603e400985bb0b722c34295856f0016006c84483a305e60bec36a46b5884a25245b646b18b7616e436c82f515860a0c351c5bb0b721b6436982f30fce1d2234fc3bf05e61a7a350c01b04211a7e11b8210836f15dc0db469d871206f2259c0f9002612cc0cd81248ce307340e5811c8cb70ac40794655842a0b94106463b899e16ca30dc1df11661f4a30ac38b0e91163e14682608ac315cc5a9858e813316bc04c85610c363a342e0802303a210dc586863510fe18541678e748c6b304c2fe8b0d1d161124309861d1d1d186e04c86350b8230840e8836f12d60d4474b86131d3606ec13988250e32186a31ac0990b8218d231cc7d710020e6231ac02303a20dbc21b8b0d12d61124282904b091a215430a82cf1cf2184c73e861d84e620945a18c068c370dbc21b89230c5d18562dc901710ea077c0f08697042a095c393820f170618ba2f4c2cf073115862f48e7f0b822c34744843d0ac117a62d780990bd23a141948e3e8bd318542e0896b1d0214142468855202e3ffc43a83c91ce60b3c2f481de8c2b0ca42e0896b1c7614141fc8bab0791184619088248c13405c7ff887503be0f242f4c5e90d29180e1a7848c8c031f543ff83998732077a2ffc1e1095621721ccc21515c23f8a04cce5b013217fc03b83988bff30140fa8a770bfa397c2dc86131cc61704139882515860a0c41a8c068bfb114421289770841026672d8e59013238c22fbc34f079517c673084a91cb5178e0e885f50fae) (ReplayFast.packedGroup 6 0x28160c2812091c319bc325487b961e171c5484303859206142438121027204ca0d8c1cd075e072c1da898c819f2c64067848502e206c403b8b151566000c02f80f71bad06c62dc80090952171c65080f711ee01dc7a88f03087a297402e8b211e89033e58c81d1019e2c5424281710b8206c40e88a6d15662444001805f060603dc6ed430381ee21ea0d8c1d114da2acc0d8800300be382a0d8c9771409033e58c84850b8e05c425384a509522c7406781d10b72002466b8e0f01ee23dc02f8f1d087a417402e891104ee06ec7bc40cf83a216e40048a5101ee295c6f28a8918fa31ec63f81bb11ee017c13b843d0eca417483f88e1015e02b416582cd036206bc0678303073d2c8613b81ba963b12a458e8a0496332c645908307165639cc7a485c10e363e747b88b2d94da2442595c485060e171c2e0817116562b2c3ce8dec96570c1c536897716563a12590c30709522c842548485060e171c2e086c11eb62cae7e1871b14a23e0a58cc077060e03dc5958077060e2c642e38fa114ae3d6a595c4a9162a2b2c5848b2594da25da590c5c71f412c7603b8a1f14ae27d258cc5c71e491a7e144869e962f217c4178aa90792109c1f9842307de14147f34b1580c6068c88f8aa90f7a109c21184210a0a10f40b68b2700b92c3e2dc8b0b80122a3a4dbc9b715512c2607b8f14960b1c84292851d0e51248e031892295f302646da4af780c627da577c16d025e2062573c7bd02d92b8e13b88ba959f28d44bb4acb81ee3bea55dc251156f0c843e04ab38b72002453f4721884a1c842114aab89a2102c1f74aa7834642842464aa585da29b44164a99971e0d52548c0f71ca1040e1358b5102060942547c453171e23da545c8f712fa06ea543c0091a123a5c47b81bb01ee10f413b805d1e6d29fe42f882f14f129ee51a904d14f329fc1e44a7780c626ea536ca35209a180e30183ca94bf0bb481748ed9cbe32744764a5d85da16e400480630346296e82e87610ffe2e5445d4a599eae170c7ad4371826207141b84a5780c626040d1894f13761d843b281850592128c3d187bb024204e40998131090e0afc0b64a55847a0482521c5b90012290a522c5b900122912528c21d05da22743ec87df202e402c0ee84ab89562062527c6d9070e0bea526c40909a20fba522c5891555290e4fb8a7904b523b6493845311d90d56493845311c60d540a1495f89a2257a520c0f71df11bde07b8ea086230c4437b41b981d2002480280c104aa15fc1c081b8947f03e47674a3d898e2bda4cec0f9133928ee19b825490e303dc74e4849909221c24f4c1d513d128e63938696946f03dc74f4a3381ee393a517c89d145b407440c4a2981f203dc7854a238b92171c75d4a1f8b92171c2e08f66943b03e47734a1981f23b8a506c4a91129282e2e385c11f2127be07c89ee941303dc7534a0781f23ad22d7c3f90b5d281607b89e49407171c2e08fce93fb1704753489f8b82227a4f8c4c703aa277e1768069105a217c3d4905d091e057c09b49798b923be24a3c2ed00d10c1e07c830680d3416c034430793e20c1c4a389df12f126060d1911f009e1ef4190816704aa14144c049f180ee27c24a3c97913fa01842e48947060e269a4fec1d513e327c44fe4a019e7e1c6c72d49fd8b92251c18385c11ebd25e64a3830712f217246f749fb80c6377a4fac5c70b823eba4f9c5c70b82389a4f6c0f71bbd251e07c894692eb3aac2e18ea6928f0c1c4a38ecf12ea27b44a381d1060e27bc03089f1800624ea4f7c0f71d4925d64f7897513d927be18389471dce170c77149ed928e0c1c4bc80f91b9927ae2bf81b893d341744bb49e58b82171c79949c59e52170c7964947938a251c07c81d1060e274449d800313bf01844ce49d18b823e924a3c0f9138a251c4bac30712ee074482e806100be03dc725871b12e927164e280f912f20c1c70449c581ee251c0e8830712f225dc4e280b101f20c1c4bc8db90e3618746fe49c581f2377a4a3c1d1060e251c4e289891276000c030805f13be274407d89e18b8e3ea24e8c91113a1277e3f08307113a277607c80f71c961c6c78549db81f23e924e2c3070b8e170407c8fce935b41743494947860e25e44a389db0b8603e47104947860e25e44c489471c12271407d8dda928f07444c487e1060e25e444e85c71c4226b407d89471bc9276e183897901f238724eac05f1c85273e10e8c1d076d0c1e2e0830712f227546e480f71d42018403b8ed1154a251c2e389d7079220bc4b889ce93ab0c1c4ea49d789523b524eac5c10b8e229c3d08fae93a712a448b49c592f201dc488894713892746783871b1c8d273e75f871b1c69272e0e88eb0938f018400149c59bf21c6c6da475583aa1d52183c5c1060d0aee02a80590576038a4e1c97f0526116446448c5918a2706176882d8fc21ffc6084307905a075418380f713820fe440685c907f23a7403089471c621c6c75787518ea22b324e0c5c91d6e3bfc4d9c061135d1e7603089ba860f20b44d983f9101a0fe44bc8dc50b96374c18384a90f3926ce4bc89b31c4e12a44dfc3291b9d26f61a7825a937707544dccaa9000626de21389b590be2a3c21149b38b96170c6f849b19f223a4c4028fd8913f171c776487b9bb223842e382cf1bc920b641681d512f221ec462905d00c226242e08dce90f7))) (q (ReplayFast.packedGroup 6 0x3a6c4be8ef4971303dc79b4b758e4e1c425b8c51316df0cac573c06303462b9c88f4b6d81ee3ce25b4c8010fae00241cc4b6581ee3cd2527ca4f0da52d7607b8f1296b703dc7864a9189522a425a2c0f71e612ade0ea8063156d2cd607b8f1a96531e9c09b4b2186561d6a0cec6b1033a16240904b1b981207cc6d94b17975207cc68e4b0f8a260cac0b64af9867600a2118c9a304612b8633f8f44956719fc5354aa180c2018c6de4a6b8dce1ab252ec45107e216fc342872494b7074c1768a598012296a522c0f71d59290e07b8ea884d709ac59f4a2381ee3c7a50ecb591332217a4ddc0091d7230cc2fe498d8e4a0fc24a7c0f71e09248e07b8f008887074c221490f992a2a3c0dd88f712fa396a1a4c00908a229741f68349084117ee83f80ac8763018c5478e5a846317ec58d8231076208440f882ad070a233c1df487b954208cc0f8890f03dd0e1e1c382f6821b2ca4086435583e609ac385429d80122f041aa410d85da0a7408681fc8fe3074c4a5476f8b121262397c7270d9f0b2435746a3884e249a0ffc0f71e5d033e17681fe817b0c1c06780bd06ae3b342dd85b90fda171c7598edf08d312a4592435781f23b620b0ca590b9617147e140bd819e02f437b80bd019e28fc2e389d7161e38d40318160864f095c578416182c207442dc800900062c5a112c1d1043a253a0b0c0cf017a172475840bd819e02f44f781610b82171c504817109520b3c55987d710f6077c10e8a3682e303dc7554161817a033c2e4887082030e2c32f82fa817b287405e86a3143a16ec2dc87ed017a12a458780cf14ee38c2068c1cd0b4e0ebc0e583b50b5a12ec4c640bd943a121406785c702e22c3c51181d7113e17840ea85bb0b72002471f8c5500c6248c47b85fd1d92113c22486cf03762914144828311d604041df80bd1aa2089c3ae80d10e5d0406778827111de094c77a874906420d5c3098121092e040453540d1819e171c62a81d51446227c5878e3f12463b240dd82770b72002447b843d00c6315c6298a1d0eca26ec068907f094a0c9c05781610449034603181d50b72002488f80d1201608545708818844b033c51182cb059a018c44f8a1d03aa1d944dd80d1148641fc2538225015e02b41cf81ab08d221e2068c2cb059a018c0ea875d0eca26ec80b907f094e12940ee80af015a06a40d582a30ede1f2c3f880d104bd28760678b0f15f228742dd85b90fda2c845034a1d8b8e2872500c7ed14012cc60ea87e2965703e47724af981f238e238dc321103105560aa82c485df074c55440cf8b921c6c17780cf060e2be258ed05d13811c6e07c871a956f417441648dd85da23724e8cac3156e209238dc2ef0b92033c07b8efd0e3632540e985b90012274447b85fd087a0b747b04af981f23d524b3c2ed12cd28062e38f6a82330fbc08c86d893db100c4fb49d1961e396a38dc2ef019e1c6c2e48f3e8e371c6c17780cf13a2172450049d18b9201dc17780cf0b72002464a88f7037610f413b805d134d1c6e067830705de17247aa42ef81f227b417780cf060e3e6c38d8063161e39d238dc71b019e0bbc0e8905d1222274238dc2ef019e3dcc4f680cf05de332c1838f9b03a216e4004871b037639d413b805d087a23da4f6c2ef019e267243dc7d7100221ea4eec5c11c290bbe07c82ef13ba2c8457c868b03ae033c59589e905dd277617782cf163a0bbc06789dd01f227a402f80cf02e227b257cc2ef15f22c8407c80cf060e39fc2e0871b1f7229447be4b2f81ee3caa595c061161e02646dc4b2180c627a257cc0cf15f12c7617688ad04ae094c128832104ee407a57cc30701ee2be2177c0f905dd2c667d085c31f392c5625183ca95c7171c737451b8b8e170474941e5851a0792258c5b30a3612c424c4a5d801217f42288001084927860048211041e0b9457149818b8e17047e142ef819e0bbc4f0494f89d2190a2a1cb2100b90bbe58c8b1d019e2cac52e81d100c61d9483f911f0f7a1e9c0d185b90012253c58a89810592128c0c28543024204e40e68133026223dc25e84dd057e10f41f7816d01560fcc2af82ef15ed2c7618380cf16392afe00485b907e225842dd8abe9657171c67c4b1d8b8e3ef255fc44f157d2c6606780f70b8e03e47964af981f23c8252ec5c7161e3a3252bc0f71ded25de07b8f1c91c302646df47bf8f7e206244cc32116e921ee2dc80090bd11f9e3eb88c28f3b07443f140cf8b92033a34fc53108450d46141869e819f2c6406783508e5714f40ee46a389522acc349c2cf10a50d461a88b0f1cae12142e385f102e236c407b879d1c850d4634981d1161e2acc2e386a306a2271c57c4351890a05c42e085c705a6114453681d1161e25dc7498c211d2e36fc52880611cde0d443cd81bb0c2634fc144828311d63a6c05e87e68d471a4c5368b0f0d4603dc72346a392ee21ea349c4a3161e12142e384b303621a4a05ec009000e08dc05e4693890a2c3c2e385c10e56294439181bb05060a2413b84a9001217f474b85b911ee113c224843d10f605c46df8061183e308c25384a503a2000c82e87e30d26184c25e8e9b07de23bc351869f09fa106a349c1d10b6e184c34982cd059622643ff87d510be20bc24785050a1e108c21383c707fe21e446f8a5710320bac3e5874111c1295e190832704a61f2c12b822503b9) (q (ReplayFast.packedGroup 6 0x2f403b81172136288c4bb84a914a6114459a86130f2d29768238a8094b709441428b7a94b3095c4f0cabb04a526b633b860a934f0d64315498d842a2bca487c4370c612186139882512d610dc38c86308fd702f43f087d914da405c2518bae8f6f018c3abc32b12551cfe3ab80c48e7b075405e85f50f2e214c367c4a30d9d19be13984370c5919b6336866f0e7e1cf43e5466b8cd619223b4ccbb11d110d639a86ae876323a413683a7077221821a4ceed04f309b459f41ff874e0ebc3b4410d9aea184c6b8409384da1dda02bccb511d101462ed80bd0126015c2df8685021a2c2c02886131d1e018c0ff4051817a176c02b85bf0d0a024c0048051021a054452e890f171907fe05e85db00ae16fc342809300a204344878b0b03aa3e3474782ed034629620d8cfd70c263f4a086c00903fe27e430985fd165d015e04980510bb6075405e8009000e426c08b8b0b086a054452e898d0892113c487810d06920ec455581b10b6610cc21185050a9e18c4314825704e6099c5a180e3081a142c02b84bd042a09e47b18e5b1e7e0cac17687b6876335b46d087eb1b3d0d2602880bd0bb6426c08b815100122634487810d1616009c43289a7135a0ec40308063069236ca4d6c92b1e7e25f64f48f8a821b075405e8007021a25f2487c0510bb62c2c08b80bd213600244d6890f13c22aac1a881b18b4e12ec0d849e19ada278469c490f817a176c84d89ad02a226345858117004e2194487806100c636e2487c0510bb62c2c0ea8009121e278421d82cf1d1926b60a8898d089e09a647482690b4e14ca1a8c0090bb62aac47b844f08920d420b6c1a302d9269e190832b1ec63e3412982ed022e095c4568fd692fb32c44744435812602f42ed81d5022e03dc6368f2d11d210d44d3443b83aa26b2049c09314b6002405e815114ba176c58585bf0d0a10ec2548a7f045625f4309838d183623a4476497d985223a43498e62887700242ed80510126296c05e85bf0d0a19fc0a88a5d161626342278449087a075421d886512fa0cac3098aa112562a1a4bec5db161607544be8e9b05da2ada52dc0bd0bb616fc342809302a226342278449087a01440ea8a91172610ee00485db15562c2c05e85bf0cfe1a1453c8a5b00c2018c6df8c2104e610ec3944a5b8bb6075455181a317221d9452d8f990f762c3a551c0090bb62aac05e8e9b18420cac4958e6f06a306ec5f383ab06a129e658580bd0b7e07540048a78952302f42ed85bf0d0a05444c68009161607544328a91095229fc115869302a202f40018061123223a46d84a918bb62c2c05e85bf0cfe2cc403080631b7d29e654880630346017452c8a5b04ee0b941098a7884d323a41d3800711d209a457c4a919cc230844744a7995c232fc4744967884600a421985b2925707544b348cd825a00da346c1d50eca447c12d87bb20162bba081cde30c26379a049c0f7017a176c2df867f0d0a01440ea8009119a2c2c52e898d089e26ec2548a7f20b628cc001805f0126184c52f8b5d1bce1a340818f048127001c495896b086e09cc04985329467394c3098e4e93773ce43098f36936f35943098d60919b03dc00480bd0bb616fc342898d0892113c5988b0b0cfe07544668aab0f2e12a45488c7d00be16cc6f28273087523364668796925728cc02f8de290cb001c43248cd800e12a4548805f1bca219621b8aa28d1b0b3c5b445358892113c5ed85b289970b2449586ac86930754176821b0d1909d62548a7880a3014429a85db017a002484d8ee9022e3b9c13a81510656297477282418c26090213ac9ef00a30d240a880bd0bb616fc33f86850a6a002402884cb071a2c2c52e898d0892113c71f8ef1087a018c112861304e9132e1a480bd0bb616fc33f8685161626da028c34902a202f42ed85bf0cfe1a1429a83cd001226ec1958513071a3b245858a5d1c7e3bc4031861316762fe442f88cb03c62d643888713094a014439e88cd10ca132a5fcc1d500052cee30981d516750e36254838c93773b2c77a88f389520b3c5b4860390be20bc3014535817a14d475a8c4511d3001c47445358bb602f45e283490b7e19fc58588f284eb144c0ea8bed0bb607540048eed18aa314c71f8ef1149a018c115827f0b66217c44d876504b614d4246864d0c9241fc2b484a504ea02b2479c009017a054452e81d5000e26dc2898bf10c2626ec62788e984d209b40f788e911e52fc64a58bed1c7d26de0ea8ef51c8212a4031822b136d0d265e285db03aa02f42df867f148a05c425487970692184c5214bed8952412a1c7c3a70b4e0ebc19d838e97cf16cc0dd843305060a2421183bf0a9e09c43184bdb8866147c2114bd1946a039a5e2c0bd177f176c84d4b23964607725d7c6cf03bd239610e88e49757266473c4b958af61d2259dcb690be929762eb8a5c93c3177c0e8806303461d943b0875d13c21eec80b821503ba095c128825304ee0c8459d45439cfa336c2a14b9389521e5a5c6c0091f122a3c5c68e8a972307440318b90858f0b1c44941ff81f207fa597c0f9165d2ca603181a31652447a543c009151e2a1c7ca498d801226325a2ca51168926f64de89f6971b018c5c64b918346447c3b0875d14b227843de901705ca085484681df04ee0afc59dc05d167605b25c6c1a314b525f62ed80091f32344454788f70376) (ReplayFast.packedGroup 6 0x1fa203dc1b5063a01ec047832b0a2601dc05e873d0c262e8c76341b5863a01ec0478151017a0a5c0da861317461c4a0dac297063a01ec047868b00ee06d2182c3491d6d06d619585130fc6412c80d84971296018425387bd2016411c40582e705d20b140f18711100e130c1a5816905aa06d43e68808852f0c7403d808f052e184c18280bd17450c16182851520ca28d477583f9126d0c1628a89111dd50a5e289832b00f601dc12cc0bd0e79023e195851300ee131c538848f208e144c05e901b0c26219c1fc8ba30a2a3e3a03dc31d011e01ec12c82970952054403b80bd03fe420414e80d71b890a5e18e808f00f6096405e8aba84b30cac28983c3173e10f4182842080f7023c195831d0a260e341e1807b1d91035e0cb882512d6153c023407b871a01dc18e832b0a2618cc0a880bd18a6315c4228b0b1c7e374c031899901622adc14e825b0eba232c3ea87ff12220b9c17484a7094a130c3c482c51dda0b3433b807b0e1e0a5c10b825903b901ee39387330c5618a446b88d904ae109c43c877d01ae01ea1e1c4c714e2096c03188451cdd023e195831d0a26054405e808f0786184c2da8a710e2707fc75c43c3811e144c03b83c317da01dc05e8ebb18aa16dc4d581f31ba516d63b48f4287870c740dcc51300ee1fa2047c32b063a144c1c6808f0c263e545388ef0811f0e3418e851300ee1fa40478ec8832f09cc487408f863a0e340eb832b0a26054403b848501a20f0c24b901b0b6e40a42fa8bf1118e0b948238783146a26ac7f687d70e26078c6e9873b097a239436b8eed0dde065c6a883fb0b6a109c047419781d2065c0dc47e9898e1a923c9c5d310f51cf633f85ab20951cbe33f86e70d4d1c1670381f31e9118f6004858f051a176412a8705042516ae251901b2016202c162872f0e21165e2e986fc887319fc3c9431d82a209a405e800903fe10e418e8f4906563acc63c85d51eb612a45ac885f1002206417282ed0b222a8a18ec43900ee09a418e8c791f4212a45ac885f13322114739431d88720c741c685d504d231e40048ce91dbe29447c185910b1e0a3417a8b3c887302f40a881ff0a2601dc13484391e923d6419586131d661b248258bed15461bcc2d5443980ee09a421c84a9071a2d6452e8f9e88730c742f0815100ee09a405e85971f3e10e430987e91c0d10e64128ac304e618f41bf843906762d0c4d346fd8516098454845ab8656144c134848515f223442d545978b2e0c740a8807704d21bf42de88d116161774195851304d22bcc39e4b0b886e18f239ec2691dba3b0430983c30e7a231c5ba4af394a23e046fd86130fd123461958fc71dbe184c36485dd1f051bf6289807704d2121437e811715f11bf619581170b573f1c76f86130d92125c2d58f828b2f2d6442a8fff0796109c2cb46f38bba045a2cbc31d0bc202f40a884850b2e108c2b985330b46153c5a186288d330a4c4bf826111a2320231ec007104a2b0c139837f0c7a0cea18ec6990de60c742548af312d61bf2579c31d09522bcc2b98b0d0df92be63608fa116de3b7a579c31d0952054405e84850a6610cc2a7863104e61bf628a86fc95230114449870586fa0cea37ec51304d23e8470c8edf06560184346431d96b221547ff831d207a108a18ec1510b2e121418e86fc8b2f2d6442a8fff207a108218ecb5910be200442a9017017a05440ff851300ee09a42cb85a30b4e10cc2c4854f0aa21084318845b04ae09cc1388a9103c20b2418e85bd0ba61abc82586131dba3e7c7e385011f010c765ac88551ffe0f241f9901703ba08540f082c910be200413480bd0e0a069c3068121063a1a6c12a83210a2a3e847c188d31dbd2a4603b8269053a37b2382c07704d20e3414e8e068de709a405e8f9d15223f041c686131db63f0c08b85dd088e3dfa34cc15104d2121457984a91616109c219842f15f2173433b8583084a116422a867715ae173405e815103fe01dc38286990de6181c72c896787e62bda382c077017a1b0467485b30dda1c1457b46f3884a115433b8ad70b9a02f434c80dd0c0e08541f98a6704ae094c128862b06fe1cdc19d46998d321bcc31585b312ce09c4587c3a70675160e20e85830a652be61348af89617054413480bd090a108c21085730a66153c314867715f331e47e14af384d212145ac885510be3ffc81e8151017a108c210857308b214cc2a786290cee3e741158e8083ff23a413681fe95df31a44748efa95c330dc4748eae957731544748eba954732b44748f3c9523338c4748f56950f3f1c28a8fc09503416c47247f38bb21fca529cf810c263e12134c48504d128762a7853290cb3d3c3098f528f2f3dec3098f768a871cd431442698bb609a2259cfed202e23921a8c4a913710b7639a8a5a853b01844dc42698f2e054405e8077022e426c0288009053a0d4413480d1151e23dc228843d0a860b745ac885f208e2a045d542dd80ee12a42598f7905ba3eca2a1c0771ef63ed416e8e7c86a301dc05e909b00123b5c4eb851316b2294c547845110be2eac3098bf0853b054405e8077022e426c0288009053a287413480d10a86217c4cc800300c223dc1a888651b69150e0dd8277053a01dc028800911ee10f42a1805d09662d62134c8e90b3e09a250ec29d00ee3b5c4eb8a1d1c691e5e028879694f309c419882528f2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289c4428b4b19a2207a0bacb9f087a10842128d891cee05d470545958b2a02f448f804c8b2b1654177473d898e205c24745958b2a229c03d459580f61654399c3fb1019165605e804d11fe074425284a700f6131c44b8713106e1e9c8059047144e123c282850f02c6057c2118819110a109c17690f70e5a32dc1fa85948e27018403184c70f4a10f421084250a0a123c42b87a30e260bb440a8a708e2735f473581751bfd09ae13581b4807f0fe401f85ae84d7382c1358f4c80af015c7a042ef865201ee177807b009a09a405e891f1ee11c1679e8cad03e637ea177c07b05de013413480bd2136177455142ef809a02f45aa82ee8dd70a0c5a042ef80f6013413480bd213617742348f8305de128c13480bd009a426c2ee8cad0d0a23bc39a86a70d5e1ae418b86e90e3e1c7419b85250a3a0efc2d98267085e19ec31642ef817a013484d85dd04d201ec2348f83195a1a1417785e103aa180c4cc885311de1cd473382c914b61aa413386b90dd61c7c19b83be85df01ec0268269017a0bba31ec8611c310bbe47f909b0bba3dfa040cb0d086e1cd4314863105721d8a03dc07b09520134134808105de018431e80bd10c2381a31ec0bd04d201ec254808105de01841768a5113a22f8c4748dec87873d6c67481f31c310bbe0e9905d046224447d082791e91020605e8269009a0bbc030808085df08c447f8f9c8463074c58e407b817a29b4118807b00c209a459689c1198e1c12118c07b00c2013413480bd010323fc4308e1480f70bbc21381d3000626d2026c07b0102291403d80811446020403d804d129e18f41e18b5d114e020403d80bd0012001c5b285d3046214543e48b6c8787231431e404d810201ec0268b5d017a0f0c254843916d9013631e84c7010201ec176804d16ca173c389404d87f20874026471380f6020405e85bf078612a433f8b6c87870ca431e423184622f2c1e1463d84d2020403d80f71e4d165e02f8dc4888b3acc61f88e8852b13bc36c425985ea0a5410941ff98f23d620e0c1c1038a04c2040c07b017a020412c81ff1481096622280bd00f602043998597118a18f412c45978e6601dc38986130b2d1cce0ff88708b2f07fc491425983fe295a040c08100f61bdc22280bd04b22cd463c85d512ee12a44e98a3d10ae21542138ff1202e3ffc2d783c910ea0fcc33b860b15ba18b212cc07b0dee131c03b8613112a1dd425488750a2a25da040c07b00ee02f4040859704b231e452142598c2640a443f8fed202e10e428a8a3711ca2822040c0810c7a0962389c4c70e250966222807b017a10e412c86130e1f131c03b871284b309645c44081888a01ec387808104b231e45444081918a1112034c4c700d20202387c445098e01ec03b870f151a184c389c8b30b6d1c3e03d870f0a2a111c3098b448e1f111403d84470c261e845c4444584d201ec34c8b09017a111456581ff81ee07fa34cc0f71d45165e2348170888b09a403d8597088a2a4a31ec0f70c7916d607b8f22888b01ec13480bd0bba10e447984448b2f09a403d8a510aba1114223861318f22a1a2aec4a90a02117e53687fe888b03dc79243c390f608c46d341b99ed2165c731407b83720f0c0a8807b0aba01ec03b80bd053a12a421c8ef4837306e41e18445135e01ec05e8329095201840a88439161638b21e1c45f03720f0c2da4197832e25aa2dac07b02a202f40ff8ebc88bf06e41e1807b1d960f0c03d815108be15765858dd488bf01ec03b829d135612a4488834887870f0c222c4c700f602040a88077138e2c2c70843c380ee0f0c263807b088a020641d885f010111160a88077138e2c2c70243c3898e277a1a4ceef063b145477a42978a2a3eda12cc9d3059e213a0dcc07b04d2054405e81b903fe3d720dcc07b04d202f477081b91f0a096425484391f95096603d826902a22c2c70d80770539023e0a88077011d06e603d82691f4627045288fc50a2a3f2c0aec4a914d9023e4cc8e870bba1bf203dc08f0372184c0ae807b02a218f476941b9811e0c740dc807b0a2602f412c848d0872275a12cc0772091023e03d8151017a023c14b808f00f60c740a88077017a131c0f1885f138e07fc12c408f811e05741a441978ae628740cb43498c2601ec05e8ebf1da60d245d189d68693184c03d8ed302a201dc53689b91222018c76886991c69057618e84c703c6215c3d18a2700ee217c001899910aa3ffc42c88c7090a144c43383fb07ee2e7c22f843d0c2600240038421084a109c44383cb0aba129c222885120d22d2c3c388850e9a1d3c0ae870e811f01ec047831c852f07fc7584259961637aa0dace0f1ea2335c0f9408f811e01dc05e81b918763ac42db89ab03e63722047c0770372144c75f8bed205217d476a8fed0fae239428a8ed080f706d4309808f052e01ec0a880bd0c7a1c4a0dac2590a2601dc5f6807b036a0c72047c07b017a10e418e851300ee01ec047886707f60fe45cf843d0c26131c247885f072a0b94004899906922bf451e4297817a01ec14b8151071a184c1e184390c7a3bc21e1c2970c260e3403d831d0a2602f400484c710ce0e5412d83f907f60b940318439069307d44d885d30426084406d823b100a36a214bc31d00f60e340da825980ee144c1958258836b0cac03b808f0bba16dc24b80b105ca224c71f408f8a26) (ReplayFast.packedGroup 6 0x1d5c7c1408f8926023a1a8c02309520b3c31c8a7e84b312a41678695091610147f141e9834e0a2c12c8bce81af003c6b5408f8b82035c04785150b9e07a4228848502a20ec40ea835109523a6c2108725084e259c1f4435188a20544163c485084a10843928505084e0fa424683f3078907a62e785e11f9612a416381e91f090b1e163832112fe29dc74342c785da117c40c40d78b82023c5d185cf01ae12140a88451084210942a686770b05042e1958b59070e217c400881905da39541c68e6e81af0cac28985cf090a035c1a88233116e042c23c86c082170dec164810a81af035c16385be89d3018449542c78cee09b4129862d0c5610cc02340d78656075416382ed10321ffc82689ab16b212a470c80d70b7d0ec622987250695023e2e0808e86a30cac289815103aa1bf41d884a9071a0e1c72c42c79e7a0e347c1408f8b9e023c1638fc903aa16fc182867f1d323f7c0318350858f023c27482c70a92008c19585cf16b20e1c42f880110320b9410882330b7e0c14476867f071a3a5a163c5cf058e12a42ca42c786562d641c3885f1d06200416344e98656144c2e784e9095216542df83050cfe3a5c7ca85b580c6068c17687be8b2b173c0c68fc689d30cac5ac885f100220641768f81070e0c1473643878656144c0318aa6811f023c254838709d2173c0ea8595004616fc182867f1d36344454545958b9e1652274c5cf0b2a173c0ea85bf060a19fc7cc8e9b00c613a452f4595831a3f2a1c3c08f070e152619585130952173c0a881d50b7e1bf433f83b100462b9c1958513095201343f7868d00c236fa1d8cae71d090e1e19586130d92144c25185cf076212f42a4867f0dce29ac36c86d306160e1a2a4c4a9090a3e0c1a5872308f3018c34643b18c26144c0ea86a48697114c3b641699ce2114c7c2408f811e11e42e785e102d2184c0f441698b9e17840b481e98b7e19fc0a886fd009a29dc7438023204229fc1d881b882d3131426081d50a260cac5ac837b03d2216442a885f0e9e0d2c3dd8fff1002206409789c702d111e60e185cf03aa013428a84790b2a0c142a480631371152661485488b2b33b42a4c1a5204111e6301905b1002111418283b11e8e297c73143b183aa214c4cc82cf1d350c160108a8e838707543d9416982d215241e583c908ca070a047c1d5091641342db8613060a122c42f85cf009a10e404783b10b7d0c160ea848b209a16dc309847902a20c1223cc48b10be20042e781d50b7e1454222847901ae0a746fb44798916217c0ea82c110a60b3c4cc8427124e3a6a222cf851eba14047e5408f811e008c810425d872a0dec17282c904b90ec60a881d501ae1bf41d8844500c6068c14e87af1bed11160ea829d1b610ec6245885f03aa214c4cc82cf053a36fa182c26d04a609441bf833b06b218c421382c085df19fc4c1426b8cd603fa02bc7350c610136026805705de1bda134c53111e105d633b860682e341944a1404d85de015c02680bd02e209b44748af1185d05c613482ef00ae1a64438846902e205d4026805705de09a434c80bd16aa23fc521826b14110bbe05e82ef00ae01ec61d88e885df0c1405e804d123e013403d8057017a3afc4e588611b920bbc1fc88ff1da10c16134805700f63b3207fcff11fda0f544c681fa80f703fc02b804d017a01ec48f8ae085df01843a842e19b9e312c0f9407b809a03fc03d80bd10c20b8439a868b00ae426c0fa81d516aa23fc18283f907620bbc3a843b184da296c1d842ef80c23712170c0bd00ae2aec25481d5053a0b845e988e885c3015c6e242dd87f2261c488426b87f20874488864520ca24da0dac7f7084503fe07f804d08d201ec02b80bd036a05d60268735017a4264340805716aa23fc48f81751d8a3b1c1fc826b09461abc164885303c220ec12b867314b638ca135c0bd009a426434086030792214c41582c9208e1aa424686b9162106d648f8ec881ff02f4026886108d2075402b81b5009a1cd40ba80bd11fe4264340886100ae0024003826b09461abc35382c901fe1ae437481df03c21c7410a821d0436095c292851d1a9a312c318805908f216ca135c1d500ae0a745968dce836b02f447f8eed122226ac6e9407b84d2015c05e804d123e3b04222846904d2015c05e804d11fe3b6c10e909b16aa3b743428edf0e6a1fac321817503ba095c03d4175817a013484d86850faa1f4c536900b0946058e35786a705921ae444482c480f738dc16e8ede80af058c03d8057009a02f445388ff10e9058e05e804d123e23fc03d805702c6229c5ad4163918a01ee02b8269161201ec02b804d04d202f45658aef04da2bc203dc04d00ae09a405e88ff123e16d45288a9280af015c0ba82ef095201ec26380bd02c6229c0da81f180ee21b20dac06104d5058e03b805702ea0bbc251807b098e013405e886d00c2058c4e48681000e07c44308dea82c712a405e81b480af02f402681d500f60b842ca8505084a10f43d28837201620c47ff8423084e247c0ba84c7112e1dcc0b188d300ad165605e804d123e075403d84c7091e219c42b904707f20fec7f88713223d0b8602680bd11fd07c617081f10be61ab20bac59505de01ec399807b114e01ec26381d1017a0134436806100c623fc25284a702ea1414287815f08461094213843d0e5a1e941fa88370f4e)) (q (ReplayFast.packedGroup 6 0x10a047c13911e9013e02788a702be0bf400f801b009e069c04783c300c634ec2ee87c911fa3a4a1e1c9af009d0bf617e81a782be013c263808f03aa070c4378e5d08d23a4c28d843882bf013c453804f13e2023c65a815f034a0bf20afc04f114e069c002804f098e023c0ea804d13e23d042b187ab1002266442980031cd60f0c7fb82bf1afa0fec0af41a7809e229c02784c7011e075402689f10ac6271c0d343bd851a176410743b188aa10921cac287077d0dee17689e08607186433142c78d02171c070429d84ee033a0b3c7350e39033e0ea80ce80eb171c84c404f809e059c03a829d004617741158a7f095201340ea808f00c61d8401185dd00160c0c1dc837b0872172c1638ac704ee20d21bdc01719410c0e0118a8a85fb0134810429d804601d454c85dd022e0134005829d05fa018400b87ef1b610bf6026800b03aa01342428017158e17c43cd8d30853b023c02690211cb905a616482bf02d108f62018227107101d62ee8351009a2a64011800b00ea018c0308117060501d6047804d1532008c00585dd06a2075c0ea875d0ec2447c80b900b047a09dc14182c7053a045c0ea875d202e1dfc026800b060608cc201822713da22f403a8034858f008c0d1805d117610f417288e3065a08441da804904950a762ee8351022e3a4a119cac71a7d035e00b80d682cf013c0e1816700c601842b08db682cf013c0b3829d038629dc25485dd022e08cc4818f5a853b070c0ea84851cb226e436085cb0871059e02781c30bba11a40b380630539059e02781c308d217740ea89b90eca1d743b0911f09461eec80b87a3201608f413b829d0346017421e84250a0a2b9c0b38321030a094c12b8ff905920afc52a429d822e3a1211ec25504a207ce190825703d3206432a81dc838717740dcc01f05162f0444581e8834f1fbc6ff4169847a048a085c0610461020610e8b22809f02042ed8169060a042c02785c91caa29dc25485c71e8905a608580810bb6054418285bf213619fc0dc84a9058e29dc2288169038639b2085c081009e0bb42ed8305021608c403180610b9227446d841979cc6184c72f410b8bb60c14176909b0b7e19fc11889e100c609b42428e630be2042a040c04f0102065c2e48f3c832f0bb4040804f046201842e4816393a237b2040c04f01023cf40ea8705053a12a413c8f8281030bb40278081046201844f0886104da37b2040c2ed009e08c40308081065620643ff904d05fa2d642ea8ba30952069a040cf5d19da07cc70d404f8102065c0b185b9060a11a4027806315c5013e0ea85b9060a11a4505804d15c629dc3ae90170b8e2b1c0278d8106530c841de88bc809f0754031911f20161e9c25181a3009d058e2ae85b903ae0c140b14197832e020423485c71f05065e047804d05da065c11880631d02227410e87df1646402c25541978462018419441638462018c03085c711c102060cb868506f6065c040868503aa426c23490811f060e54733806314ee417425187ff0e6a058a1cac39500c221846fd439588d23e0c04781d50e6a296c12b89b90d9e3fe2040c08f009a157484d823100c6018431e8329010236da194c2ed072a2064190825304aa095c13b8b23139e086c194439585da1fec1e28fed113a0ca670a83df1b25065e0cb867f06520dee2ed85be86ab114486c4329832e19fc0ea8ba306523e147c085130656184c2d581c286530bb4118806105fa274470d42fd8656125c30989d11c2d065e17e85db011e05442428469060a06e4194823100c636fc0cb8b0c8653075427489ab065624447ee42fd811e11a47c18fcb1f860bb41958a2e802b00541aa425d881a1832119cfcb08f23a120d3c1a7060a06e4176823100c601844e88dbe83733e6423c8e6e834f0ec41bd413d839a072c08f408f8652174c04784c70a2a06e42e2813d046624040d3859509521f2453b825d1a8106e61948515011e131c0dc891f0cd61a3417e839509521f2431c43959ae639841fd80630a910bf6263846905fa0fec2a4806300c2238217ec395094a129c23484c703aa2f1c5e18d3f00c6068c88f825b0a921e9c28782fc8d1b007c42d466b86521916026820883730ca42e9808f098e17840a886fd03720b9422f859509521f24234863994ee34c22cac63900c634fc74d83fb0b2a078a31cc25b0a92144c1fd8dac872b11a42638a7712ca0fec69f41b982a207545948395037211a474d415f8b2a1d0c24784a302bd0ca628a8328849f095c190824e82bf057c31c43298652023c0ea89f10c8a12a43e4829d164a359c2e28b168c8b023c4f88329098e36041fd8595091e141421184270e5918e63d58801058a04cc2f9c2c90272048a2cac85710aa3fc47ff83d30b072cdc1e3454983aa26f21e1c81510310ca62e7808f009a003c7fb89b306520f0c2548a3d0eaa29dc21384230a0a1cf41768e550b8a2c6a1e1c08f0b9e0ca426381d507862ca453b82ed0a9224047a243c39cc20f0c6df432988d2075c26381d50652152484d886f11c115260ea854908f22ca41768f988a9312143918e9b05da0e5217ec3f505f914f62e287928607004c6df404f95ce013c18182c488f307545b8445f8ba608ec35044059ff626921e2c21b0ff61fe47f6901703f214f44d243c38b8a0d521d8c06107850e361398dec870f075446e437b9f96) (q (ReplayFast.packedGroup 6 0x397c09d823080cb064c03285d1060a003c1194065801e35ba01ec193007a01b4176855d000a013c0d3807f00ca270c2a4406585da278412b88ab0592069c118855d009e074c036807f00ca1524043805f034101b62eb806c810f01344dc860300be200440c832104aa094c1488087037a15dc1d8408782f6021c0078d2080ff003c6c9406d800a17f4228842500020752032c00500ca17f42288b9b0282305a032c4e91d0100f61768193034e00f2021c0df214e10b201ec55d05da013c22189e10462095c4558b23059a0b2c10b803d098a13040218613021e0254084832100da095413b8fe90fc21e343d48a3514da070409884a701fa05143d68b4b101e01941978393103e10a41e3846d00fd042604a800505da206481387fb04ee09f43d18255038204241cf8127060a114c2e888c918e5049e0078bb2821f0bb40fa81270642095413b82ad1fd20a643f087dd06ce1ea43e3832f0382204c407810f02121e540a287530e9a04c4052864a824f0bb440c90270ff609fc13e87a3038204241cf800f1739042608787cd028a06cc098404385da27840d7804301b3176c182404389620bb40fa804300be0364190825504ee0ab47f482990fc20d9c1c583850f52062c0e0839f0f2a043c46d81450e8a279c084899a81b30bb440c90270ff6028c13d87a306e1010e74b85151d2100f617689e104ae22ac16582cd0886013c026815f094e129406c861305ae010c42f803d091e1414211842508a6189c093832104aa02fc0c18beb1e4d049e1768819204e1fec13e87a3026a04dc0a28565024e06ca021c2ed0f5620041b681371032161c036403d85da057c25284a713c2095c591821711560b34027804d03ea217c417848f0a0a108c21383c700860c8412a8277055a3fa414c87e106ce0e243d4832f030604d44088c030079010e1769027008609dc60188631855036606c81af060a17440078da2835f003c6ca40d985da057c25284a713c2095c591821711560b34221855d009e07d44a3885f105e123c2828423084e0f1c258804306421c3412a8277055a3fa414c87e106ce1ea41978135102200f2021c2ed103224ac3fd87ff0ff21e8c7f6878d202e04d409b81c100861cac0fc404385da07d410c8217008611ac23681af1156095c128825306fe0a6415882b301b2258a0d7c14516961eb416681d901fa1e6403f81af00c90db617681a70f56416c4008853026a04dc0e08819059a0b2c1b68321028a09540878277073e085c0fc44b19a021454685419383ea23140c943738d1212c2161c3730585164655f82bc8b17074c36542638ea6098a100c5e104010bbe2e182ee8b0b170c397450b8b9223a227fc5db155510262ec859086df174452640dd8b82037216ac5d10a150b0613b80ac83ab10942108505084e07520c9c4090326009c27f804d0016008416a84510842109c21285050bae0bb402781d50002081c19f805f0b0a149c160836f1be10b06213850506020fa425e82c08b0b27446eb433f9cba145473042d5809a002c01082ed046204ec72f805f043f27446f9413b85da009c027804d13c2110c0cb827f14be409c3f083210f0609541568299074623e41c48a6d048a12a416a821f0276285c04b8030832f390c0cb82670a62218c19c818307120a6216ac2ed0886184c4f0804f04fe297c81387df0642402c12a8fe3055a0a6419f82d506ce31bc401440d881a149c39044ff809e013477d8f570016009427f83c308b20a4c5a743c39eba0bb41e18f5889ff14c44b683390176060a222c445091d0dde27f837683ab075412d89f7088b12f41f983e88813064c17681a68343152428a81a0834f086c1e2881906420954129827704ae28440fc41a189461ee470c4193888a064c0d08f3d003a359a0d0c1a1003a35f423485151b0106867bf84690a2a3e0a0c9c2ed088a013c0268193034e00740108d551ade2e9c69885d10a1e35c4228842508421414293830107d212f4247825b0c8e215c02f83210f46346c129813701120682180c40902c90b06026848f0582217c25183008a1f0bb413f8231204e017c19088251a35069e0c9804d1ad63fdc72c816385da08c402f8162832711142ae8193003a00840d38da508f3176c08b41a78aba013c0ea85d1034e12f41198451084a10841f484270a9a0fcc203840913ee00040b285850a4e16fc33f8d62846714541198d3e8787184c221423385da36a413f8231204e017c19088251a51069e2ae82ed009e01340af84a3094e12940d38451084a14141e141a1834205ea0d3c1a705ae14546d441a78a2a08ca0c9c55d05da111423c81931d0208c402f89d11c29064e012855d009e13a40d385490326017c28a804d1c32162c30184a30a1d162e24288530592162c2874193809e15742a481d5009a26e41c3892b09460b24190825505220a1c28a8ce9024a0a040c983be8a93145479241a789d20bb454382310886184c02f827f14be409c3ef8321201614540d3450f83221ee408f86b1062a0b8a16bc2ed14be110c4f087e10c26095c3d4904d115604dc09a848f05960b5a274c5151d0911e600c8d930a2a365a222c04d00150b5e2b2851705ae0512206c7210a3e1ca21e1c48f10be0c0617687ab10020bf609a85f31fc5069e7928e19088a14c43d8415f8c06259416087ab1002119409a8fe30602) (ReplayFast.packedGroup 6 0xed41d382f7198e30fc65682ed078a06f420c43c5987e0bb448085e5078a32422f2cc3f12021454648850119d107ae12281ea8b1b17942958ba1039e07245da8ba9175a0bb42f28029064220643fd8ff11fda16345d880210f8203022c6c1cf03923fa413b80c1018e002421e858d141d17965d081cf03922ed45d48bb70bca00a41908bad05da20644008b8f176217c626385628bcb14145db81cf03922ed45d48ba1171e2ec42f2832114e22eb22f2cba1171e2ec426381cf03922ed45d4850504aa09dc3b88ba105da2eb22dbc77f068516ae21e86668b2b15dc0fd4587809a332a2bbcfed06bd07fe2bb81ff196915de10d8221193115967f8827a89d313a4247455d884e074220cc5ad076a16c41dc8419049225722adc22712ad155644687fa8aa707240e5817c8a2f12a42f244e789ce21721d4c1cb039a0b2448a83a88a1f426c1c7425b84b6091428287ff0e3600a2184c3090dc231ac45f44e98006217a068c5ad0b4e12ec0e581cd023e005c06844e7848a1ffa1c7c59f071d131600186cc825f07240e684c5132e262c097899e898b131457f812b1461131609681291495074e1ea8003107506ce1f98acc82af09143ea413d884e09b409e82570366074c0ab80f9009a2edc0268cb1199601445f241d3839e07245da804d03a603e466541d3809a074c07c8c1283a7013407c89f900a22edc66f83fb0729055e02681568367013400480070366055e07c8c94827b09b40e481cb027a055c014842502fa003c2cf83b5075e16c40058ff7127a007422d81d305c619c20abc13d04ae109c00081570983073c0e681d106860fcc80b88c300b512c6309836c80ef01dc580446b80ee2832233c0771371111603b89c6885b01dc4d5440580ee139a1e1c07713d90eee03b8bec873f01dc594439580ee2bda1c9c07712d10e3603b8ff8816301dc058438980ee26621c2c0770f350dc603b877486db01dc3f1436780ee412a1afc0770ec10d0e03b875c865f01dc3b242f180ee447a16bc0770be90ab603b901a854b01dc43f42a180ee220a13ec0770b6d09ee03b9028800701dc001405d80ee0172134c0770e95097e21f83d882af09b40ab8c85000230cc1188c8a82af082409ec07704da095c21381cf0392055c000841d04e6189430f813d04be09a45da8be116723032134cc8b04ae01dc00084051951097e12b826d02ae000420e82730c4a187c5d6813d884e04f403b8ba7039607347fc89e3155104f603b842704be04f412287d5117a26940ee821504d209ec1a1892084f701dc5f48b39182d09a603b8c0916722f7209ec077039e072406180051552128c09e425f80ee0ed40e781c9075e0ee41d38bd9167230145da80c7190a0a74619424580ee4172119c2c91149086603b8ae683f30fec0e841d3875e0e9c5b1833a82af109421e81c9039605f42d8826d04ae109c2d683b5039e0ee431286270c3e074c5c78bb5082609140ab821903f1055e1dc83b5048a16c42d6841302ae08662e7860a82af0ee41da82450b6216b420981c9039606f410c81ff14ce286c4e68a9b02ae317a10ccc99162632d20ffc227044232120fccbbb160e2ec20f7c0771671074e01481c9039605f40e983af161d07562cf85b10ba2173422d41d383a61a0434480d083a710942cf85b10b7e1c7432c85db08b5074603b89f6838301dc55441bd98162eec1fd8ce28367073c0e68820835f0bc437141a7887e19320d0c20d0426006c125419784220abc109418f8036008c0c7419386be1ce20c5cb7f0e9105d640e886b0a2d05b62e481ee82d316e43144163843a0fe45838b8107aa151c418853f202e077c1a38acd00de119c152842d109a1fd412f415f8e1616cc1c88610828b0c2c1dd408f8f0628d401b808f079105062e184b51565047608e81230aaa067a09dc5d10b7d04d610d82a103bd049e031816c821f0a441ca40878b12021a084c5330a9a1082062c0c113d6031205ac55b1586067a046c08d08ee02d45a440fd8b8205d206fc1d1108502fe2de8423093e12842a9808789de1ad2034c4a912c900f601e88a700d101b6254860280d301a4032c23100ca01b4319803d05da2784416825714da020425481ff1eb501b617685d708a210942108505084e20b451a904d088a0f1a032c06509522a92032c03d05da013c03289e10886095c0408f5b1df63d643098f5d067209a2032c03d05da013c02681f513c220b422182570f061ea453684a301020194801800b003a01b4190825504ee3fa43ef900b1fc602fc6b88e5f0442100c0b4809700690196176803d13c2095c0408443009e01340fa8005001e019404385b9060a02fe09d850f032d021e176803d13c2095c221804f00ca184c036832104aa09dc4e78bbf08f23dba036c2ed21a6206413b87fb1fda285444e8d5510c60432032c2ed007a20b451a89e104ae01943ef900b10320c8412a8277139e35c4201806d0d460f1a032c2ed142a22746b8403d85da019401e407f83221c5a034c2ed00cb09b44f0403d85da01a401e8193000a0bb4027806500fe3bec4f082311386396402f838c80ff17f42288425000208c2032c03d009e01340328efb02c60f0c72c896d0a620ce443180bf030501960c9800500ca12a42ed894714fd01960c9800500ca0364036c06d009a07d4118813b00be1fbc6f9406d83ea)))) (q (q (ReplayFast.packedGroup 6 0x1ee0e781c9176a2e3c61f8107186e073c0e6807b003225bc097805480f730dc0178c55039e07245d08113087a031c13b8595044201ea089c3fb1599041e0178c55039e0724002810717fa01c45da80c1171e030c61a8c5b186e09dc61f843d189e25c42ca8acd0c26226c32485e700f5041e083800f1741041e1058bd3019a009c04a83b5039e0ebc1dc83a7020e044c61f85df0ba2175c61b8ae50492313c14c827f0442254a089c20b17a603341da83af07720e9c0f7835f04ae1e441288277015a10fc62785d90b9a30dc57282210b29041e1058bd3019a009c0178c55020e30fc0f7835f04ae1e441288277015a10fc627828d186e165447e8994820f082c5e980cd000a07440f7835f07e6095c3c883ed04a210f4160409f87e6074203dc515189500be017820b17a500be04f8c2f00f62ff401782c91876041c162842d0ffd041e195807118b5027e017868b076a0ebc07b855303fe06cc2828321188a30ec1718017075101ee04f807b087a017c57e81c0813f027c2548c44813f128c017868b076a072c1d781cd01f2047c00b82e280f7027c617818b00f6128c02f802f059210b40e088af084e28e414d409f831630ec03d802f020e005c0e481cb0aa614140bd8321075205b4622407b80f6017c01782c9013e044c197907f0ff9044e619805f04ae0e3204fc09f0396073400b8c3b023e028607c8050813f027c2d880950b3e116c61f81cb039a005c08f80f701f20c1c5aa838e813f01ec02f802f0592073c0e481cb039a24fc4a680171876047c07b8245185e1ffc0aa407b839607340668ba1001e027c08f80f701f230ec617807b1889027e04f81d70315027e0898c3f030e10fc62780a1005e0b2404f812b185d027e066805f18760ed45dc83a705ee30dc5d081cf039a027c122859510761ffc10a82c500b60cac1f98c5b08c60f5a089c02f020e128c0668ba1001e1a2c2d681cf0b4e073400e84bb00aa05b41f98c2f02260f220c5c02f0d160ed41d782e2830f04ac6178c3f005e041c25180cd0d160ed41d7818705c62e8401782c90b3e0ed41d389a3013e0bdc41d88b107b21a5425e86df0d0e0af40c586d6830f1a2c2d685a7097504ae0178107019a2e8400781c9039605b4622817b02fa0c8428283a91875044e417809f845630ea017c68b005e005c2d681cb0b4e073404f8120805f096c0958bd3084e08045fe868b0b5a0ed40e781cb075e169c1dc83a7039a30cc09084bb005e03e4338800f16ae2e8439c80cd0c621704572824b08fe0b0c2ad402f84b6109c0958bd30b5a169c34581cd039630cc09084bb0eb230bc214842b04022ff460c8b8b039e06fc12b8423084210f424884950ce2003c5d080cd005e06ac0c38939125e250416884e31426044a0c3c05f037e0e341688186805f033402f81cf0392073405589310f1e405c7ff81dd005e0f220c3c18700be06a40d58445068620bc80b83c903ba100411187ca82571a2c095425b84022ff460c868b02562f4c02f81c08403306434585ad039e07240e585a7039a048425d80f90ce2001400780c3174210f45c787b5187d07fe0e481cb02f506ce07d816d8a5a154a097c43d036504ae2d681cb0b4e07340908013013f12ec07c8670812f1a1436c402b8056174420b402b805604fc04b85df2136008c04f80bd0015027e09784d705ca12f4038809f02562ff46178c4500c6096a095c12f09ae0b9425e80710256305c1008c131232096a095c4d7025e0b9425e8071076a0ebc1dc83a7073e2af412d80131231027e61d8c0d073e319204bc02b0bbe008c1da81cf077207341088097184a092a04bc5df13460ed41dc8903049500ae03883b5039e07241d381cd048e016c0b682f700562eb45d08ba917362eec5d382ed043a285c4aa8097163d00ae1da83a702da091c1d783b9078a00ac61b8ae518662444122800100c600a419c8c2e8057091c0ff83b5074e0bdc0158c0f013e100c667409f876a0e9c17b81ff013e100c65a402b839e0734015409f839e0724176812b142e255404f8a82878b07fc03883b5039e0e9c0e68c0917fa0bdc60682ed005725744aa802b132105b612383c5000a09b40b643c5802e002c12380bd12090d1e0e781cd00b60ed41d783b9074e2e8461b8ae517a62ff41618221019a255a161c3b5075e0ee41d38ba108062b92123c3b5039e0ee40e68249048e0074008805480e32e3c0e781c900e200642d883b905862ed42d683b5039a2a5a181c24512210b0e03880190d0a003c0e781cd00aa1384029412f867214c40144071971e01c2095c3b5039e07241d381cd05da0bdc4c88a1712aa04ac0158a8507b62572038c58d039e07245da83b503960ebc1dc83a7078a104c0978c370926092457283fd0442255c4e682c31866206c1368bd300e229a2161c58d078a0ee41d383b5075e04bc2498ae507fa073c20981c9176a092461b822112ae16c4181867d153a0aac0e689931436313c5c580951222419417b83d707aa10642b5863f058604d41a389ce825f124c0de8413078a16340e781c9176a0ed41d3849309b60bdc09744db882616b42cf83b50392072c1d384bd09b614bc17b83b5077209240e781cb0832303c0ff881b0bca0bb41108cce8bcb31845ee806109890c0e149874704a22d542ea8302882716b42d88412878b16340e781c9176a) (q (ReplayFast.packedGroup 6 0x10462ef89a087fb0ff431a88bc80b301641fc8aac80b324a4791405380b2014c240841086bb0d7409142298b76148c114418182fa2f5c0c04419802606443d8900317ae05f21edc4bd15b20f22198c25304a20cd419883da882725b434f843d084e2c1a206c4270d3d10068328a3507e3160c1ea43ed9eaa0b3c7de408d800a02321dac5bb0a5a0ed425043dd895e04f21edc2830235045608a84a0878b2bec08f43bf8e2a047a1dcc44b08410ed62dd852d010e127a1d7c4f5023d02360c8808c875314ac24f4113884600243438b4d02250df62b48740827f16a4279813f08b506ae1be81aa829f0d6408d40e5829e1e7c07243a7866e046a1c8c683096a0f42083c47d020d039623780e4871f1a1c26a84a0871b0d4c1bf811a82f70a3412a85d908120df40bd43738cee19821a3c009000a077c1e482c911e90cf6298833917d50cb603089d4860329bc15642f78b9a17044d642e389fa11cc09e42d19ae2362c1678da8858720cc10d82271ee90b061fc8d8485573b6c2018d48853f15941ea429d89523eaa12dc4a91bbd039615580e482df15cc0b74249860e16fa0a1cfe9152a04da04bc6130ecd01262ed8143027e008c10989a100160124124890d0c0a025c08086d68493166427e80970dae197c30a423783f6002a11ac235046e046a123c3ab06260472087c56f0a3a04f2000c001021d021e00080868453000435a40bf800202fa0a2c0010289088e0008300841700042064201800214f20ffc0010a6907ee000850a83ab000419641cf80020dca0e6c0011609072e00085908393000424441bf80020e420dec0010bf9069600081a48377000434d41b380020cf20d5c001179106a600082288317000447b4187800206ea0bdc001167900ee000803a82cb00040b2415f8002434209ec0010b65046e00083be822b00042dc83f10ae6258424e86bd0a6d044e0008687084a252425084550c75041e04282b681e30f2c03dcfff05490156078829f16cd00be001883b07a500ae3448498805315943d24001805201ec09e8251000200ac1dc83a7171e046a015c02b005303dc014402b8056000601481b30392072c0be817b064200bc08381c9039600a40bd832102fa00042828114805f00042828029036600bc663812b199500ae014807b0392072c02a817d083a00ac1f9807b0392072c014817d0002157202ac029036601442c3402b805206cc0e481cb07da0fa42128009097a1414000817b064213a408340298052000c417807b00aa04f421383af074e0f1c1f9825300560cea02ac02900aa17042e790950d0e143a02ac07b084e07442d885ad082201ec21381cb039a06f40e084a30226073c0e68007001201520aac3f903a101c62e78a9e808f011c3154029800200a403d813d0b5a167c1d785b1074e055448c807106750556009815e81a303dc563407b80f61a7c0178423084201c428280010a5610f40688c131802013c60640d1805e0ed41d783b9074e055455e80d1025631a2068c3a7075e0ed41dc8abd009a00bc2d685b10056319401e8c61158e03441b0841a82db131c134415584322c9c02e40578b8e015a097c4a3038104ae26384e88227003c08f40e183462894197407b8392072c03d898500f606cc070842300021414089811501a200bc2d681cb039a13a423384bd098e128c663811f0bb62b1c28a8005121904560e581cd0006091442f87ff091a278c162411381c2108c083c02f199600044958cb10bba045c06840e181ee01ee1d383af067600a412a8277084210f4000802f039e07240e6807b18ca01746068bb5171e32a46638acd0b2a0fcc1fd821500b62eb203dc3a7075e0cec014825504ee1084000838f01c21a0c08382770b3e16c41dc83a700f6171c2df865d022a116a083c02f084210f40e781c91906017408340e1874e0ebc19d842101c2044c4ec8bf68227095413b8421087a00a40008505022627640178bd516422f32089c27700f5038601783a7075e0cec014825504ee10f400081cf0392038463e8d1100ba0cac610892b176a32fa070c3a7075e0cec2cf802904aa09dc21e8001071e16c40708c8300f63004122832f0faa1ffc83f80ad019a2e940898c61051a006c4d1845b18be177c2f44113853a00ba03dc02f019e01ea070c02f04ee10f40e781c900ba03e4070832b020f30a45da80cf1985038601781cf039224ac0708bb500f6330a070c59f0b623024146845b0046139c8108c0480f7073c0e48bb5186a12c465d402f805e31542e380e117fa044c2df8b8f187e01ec2138421087a041c0e781c9039a000c41d83d507e60fe41fd8c4b1742174c00c805b186e030410a82770b29038603d8427084200bc62a859f0b6202540708c7908b5038604a807b084e082c21080e1022700bc33f8c5481c300bc62a85c701c216fc0ea83dd0255041e000834d00f707240e5820b17a601ec0008061185e06cc0be804d188901ee03d8c4f005e31e462a407b80f62ff4083827704fe30dc128825704162f4c0f78ba109822ee2083c20b17a601ec5fe8113187e0cbc83f810717420334056843d025e00bc28a8c54825f16b42d88925083604ae1238346820f073c0e6801d020e027c02a4113876a073c1d783b9074e073421f824500060cbc3f0883b20fe0f5405683f3019a2e8402d821503f630dc11d867315c9) (ReplayFast.packedGroup 6 0x81e2e081f70b7216ec3f685c7017a37d41a58d1b07ba0fe42d68de905fa209c7f888b907aa12f421e8421084a109c21784330a0a081c23f8dee85fb0fe405e85bb148e0f246f784a3090212740078837097a371417682fc87bb16e42dd87ed0b8207dc1a58d1b079e37b21a5c5b90b761fb42e38df50a3637a420180bd06960d546f6852f097a127425084a30a96151c21e84210a4210bc1ee452f880613141da8dd700c61a346d84355804604521a5c4030b8e16e42dd87ed1bea37bc52384a910563ffc82388a3091a12f42978ded0686008c15285050b7216ec3f6842306960d543128db11be6018c3098dd715e237da297c4030735146e110851b0fc207f41768dc48a37100c05e85bb20ca28d40738a47094637bc240849d09ae37b208ac0bd02290fc61088213051208d21e7c0bd158d0e7e25e839086d3171c69442ff81f607220fbc2ff03ee023416787f9202e078412b88010ffe02f423482511c3a07241da8e291bc202c46dd82931c4a184c16b42ff83ee023416782c503ee023405e846905fd0d3e4f981f7069e37841da81af08d2382a1a7c5b9060a36ec0318389048a1f843ea808d03ee01b40d7834f003a008c69285411bfd0d3e05e81c91c5206f41a98e2485ff38741da81c91bc20cac71441f78b7616e42e087ed1be106be2e08e1c8263170470540cb8d2a0da417f81ae81570fec0e9408d811a02ac06585a706be1e441da8a030262146c505412b83f20d3c09541318bde032e05589f5076a280c05e85b2815702f42d580ab158e2602055c5ab017a167c4f285ab011a14bc417883b143e17cc1f883f3113e02ac1e7839f05da27d2055c343202e02ac395805c81570d7c3c882f10f4e08540d1805d015607dc06581310272016a2f9c5ab017a082450545ab811a169c2f78a0b06be1e442d58a030a37146c4c081f9084e108c282812b113d146e346851b011a02f401181d5030e10f413b87ef015a03344f945ab811a14bc417883b017a16ac4c08023022b1af408a45ab817a16ec1fd81f90792109c25184210b5612722f7c5a7143e02342f4c34306be405c7f685408bcf1f543f08540811b14bc417883b017a16e404689e500c6018428d89f3060a0f7c4c085e70b4d023605e83b5140627d404685b3841216ca046c52f105e20ec2dc85a7011a27cc02f851b060a26042f3c3fb0bcb0f1c59b87c2811b169c4fa83b5140614bc41780bd0fde023421383c707f6260401185b3941600f444f408d811a10822cfc6db0a3514be50f87d720b614bc505859f0a82169a2cfc59f0a3616c605e86da8a5f167c28d80bd149216b42d3852f002627ca2d6c0bd0411167e2cf89f48b4f171c2e08da48b3f167c115800313ca017c4f9817f886e05fa2cfc00300be09cc4f9407f802601fa297c00320b61f5c50f805f0a361a342a08a0a89eb16ec2dc8a0083d713d4297414f86fe053a0a1c5c70d5e18c409bc4a32079041e2e08b46818f298448e845912fe0a4c5b580a984a2041c063408d811a2b4a053c4031071028e0518143026e2dcc3d380a705e1028e051883b07b202a405281ea8147416c4b880a31fd1165675a8efd0432396a2c9c3f903a516464a48423086604f222bc4570279163622a813c8b0f0c645de45838c1e19222bdc7d7150115ae141871689a700240de4205884a08145b58044877f08843214229877e049208ac0f9022a134c2dc818b045211242aec5190279156e16784ce8aa7175c03a454f87f21d7c56f83d6899f089c0ef441981ee1062070c06301c104fe27e813e8583100c16041cb88a2072a0bdc58f02f5043e292810e892303dc24843a98b9a133a045c01301150df634483a886eb0dd41be40fd8b9a03f229ec5c3156506ae2ec81aa876b03ec1da45378a9e1aea29ac5d3187113fe00e84fe88f7131c1b841ab801210241468777041e222c0d5825485630ac45a8829888e715e42bd866088e33bc479b804f1fa50ebe27783ae886b12dc18b438b91820b343be42a9855219d20b3c47108e6057c0b3435b8a4a109218bc43508f61a042e387350d4e0c5c1ad42b9857219f21adc35b04ce046c19b871f04aa0e2c01d452f8a9a15c409e447b8b8e1cd431586810d4e11ec2f790948a1f3914732804f1c6511ee03a80570b8e1cd4315847b16861944128450b8ae61474224813c85eb10fc309856507b10bce17a82f302350efe1df849c8397176c34384d70b7e072c527850b0a321dba285c4d7089e11242ed813d05c613e41f780090855139e01081bc84eb28d4826827489c71a1c25043ab9b8e017c719417187f20e4c0b8827c874f172400a4331800209545a083a684df0eac13783308117064404543478efe405c7ff803702720d1a061c73f018513862b484db8e9a431a267c4f109e603f2260c7730b2622e221ac6810b8e10d20b3c68102cd01ae21f806a86e717341b941158b76045224ac6d90daa0e0c5ca449183222d7a244c5b90b7a1ab21b3c50506cd120605e85bb07b70fe41ed88b888ef02342104307860e002a05bc477016d11fe24e852107b90a7e1fc829e88fb34e46968d35009e34ba11bc1a5046d0d4e309827c828b0d4c0a244738ae611c409e42fd8f4e402c17e429589f20a52233c6810dea12dc4ff4463958619bc5c18b0c88571a1c24f849d0a32133c09e44298afe20fa05bc0b70cb5))) (q (ReplayFast.packedGroup 6 0x114441f8b0d09a604642eb84250842148428c842f027a0ddc1e2416388a2175c57a842508421624290815f885e04f208ac4d3022904a603d83c6822b11445868114824308842f541158bae114408a8129026225b408c8121084a14741e24131862a0de2096c4a91be904a600e81bc822b046408a812121920492090c5d708a2048208ac11908a2175c08a812195ea07242c485530975046600281bc822b11444b68123024a0ddc0e6819f1442156420f40eb88a20dcc07585c1084a108484182230d6603f2075c4510aea1092073c6ef0486037206fcef509523ba2069c4711f6503162c484f7027900ee142828f00760e3412940af80c636ca04dc11b0376006407580c4807f00fc04d85b90b761fb46f5409b807e171c7078081013600fc05780d30806089c073888101be38246e4840301ce209c43b85ed0dbe20ac8238fed0f02095c2dd85b9091600dc25e812d0db228546fc81d508a2094c3758a4f06660bca06fc82f022a008c2bd8df881a702f42dd84a30952142470440af879e347a04ec4490231026e2e0834f0103020404d81af13ba023425485c1137d026e01f85c71c1e026c040803f1c120fe43e28dc8813700fc7034081810200fc05e85bb015e026c00d81311c0e0fe41e488271fe222e425e84a10a56384406f861302f6383204dc0af007e04c47038d1f0582089c0738547104e1e0443b80350bd60e1406f809b0c6e0272057c4a301a616ec05e849d09aa12f401f81311c0e3844260842706e2184c21583b91c19020604080ae823310bc2104081807e020470340ef9682046a040c08101de079c3ec8873202e1f8451a905b043a171c1fc81df079217ac2f687530d222fbc0af4081810203be01f81308103020405740d3817a0df2057c03f1bf10206172803f043a381c04087d1104e07743b98b3702c5020643b8ff10b7616e41fc88b90bda12f41ce403f8232171c2e081f70102048470182e50b7202bc01f821304221a346df80631bca034c1448a79080608d41b440d38b8e046405785c103ee081c04081211c0603bc70c803f0d1a36fc0de85b900c637941728211042a065c2dd87ed025234a418d80d3117a095c1298af10929034e3e887d50f0221dc51a8035006e17ac2f688e701ce11bc0698847215a0622094c03f017a446a077c119007e02f400580ef001e0da2077c5c103ee0fe42dc81190b8e081c04081211c060b9401f8211042a065c2dd87ed004e0c6c12582f91ba60b945f78bf30b7616e417586d9097a24b4418877f202e21cc01a8037099e22f42f682a30716062201fc0af0b8207dc10381190102171c0908e030046006c00f818f1ba638646948dbf07f2089c0318de508020ed4375841317b629e44478e2101de38b439c85eb0bda219c23d803f0e02141c309850d09ca098c4b940af8232171c2e081f7040e02040908e0300060d0c41d877f015e008c00d8dd31c3234a445c83f9044e2332057c35f0f220d0c3bf8003105e17040fb81190102171c0908e0305ca16e405e8213042209dc10a82091a52100c47380370d1a2cdc6df80af0252374a0afc82f10760fe41ea83d70ee60f242b3845d01a614fc26e884882430bb46e940818b8207dc08c85c70242380c1038a590101048608c82070b8207dc2e380bd024238640af820906d1057e1fc868d1b7e057c715828d04aa1004190877a82bf10fc0e983fd02be018c12b86131bca2bc471641218232171c10385c103ee008c2d68d290d1a36fc09080631bca06f4715815f0c2638b434f86210679057e16b84970fae0ca2090c2070b8207dc10187d50ffe12ac45e4119840e17040fb80bd059e0bf408c8227043a04844a287f90c1212a40af852f017a0d541048d2082bf34746fd8dfd003a0452090c5c103ee081c08c821d044e085417e82cf0b7616e4172812102be182425184a906960f446fe415f85fa17040fb8207023208742dc8215044e0b940908dfb1a3a00742dd87f910aa04546fe8275115e0962090c2110822006c69041198232128c0af41198b8207dc10382fd02320b3c30d85bb017a0484242849d069602f42dd849d0806135c2d68d20824317040fb820705fa0464201812102bf17040fb820705fa04641ff82cf03be1f4c805885d10fa1f5451a83cb0d2a1a5c1a2868f0e06151439881db11a904862548e13079e348a08cc2cf0c36077c3e888770faa28d45238ac909460f741e3811902421a346db824500c60ed46ee4121894602f42dd8508823317042e382cf0c36077c3e8887707ba0b942dc85bb0fda384c208908d00460abc08c84d909a20f3c18d86d50046109c2dc824b119e161c090842303521544224815e87bb0b941a585ed0dbe12021a5c34b05da37ec26b8dfc8697373426b8dca85fb081c16785c103ee0fe417e8a470792128c1a5847f05ca0f7416780bd0b7608746fe849d097a22e44188837202e402c2ff447f859e02f42dd89450c361fec10e8ff108fe37f21a5c2070b8207dc1fc82fd0792128c52382cf017a16ec1a5861b044e146c25e849d0a5f0824691451b8aaa25121a5c2070b8207dc1fc82fd0792128c52382cf05ca0d2c1eec1df0fa23fc443b85ed0dbe0f74240c5bb0b721b6223fc49d07bb12f445c434b817a16ec2dc8215044e0844002801b003e345c69182291a2a127c0c2850501c20ed468c42fd959e) (q (ReplayFast.packedGroup 6 0x14c7a68e571bd60fe4031844503a620bc21f883d1e9e107e63c8f508837014c7a58deb0733145420d42c380a6107c72b8f4900a603ac7a78f4b03ea01341cc82c3158e35a220fc0531e9637ac7a4813108373d44222806c88230fec0fc8119966e2b32042c08502310ffe28a8ee6876f14546cf405387da014a0cbc5151a7d03d628a8e3e819f128c243819681031de41ef405381ea0edc0298081040e033c1f384131a45033e16e8e1c810303d41db8053019e27c404082dd1b9d02061e68080819f01341f386db1a3d026e1fe8e0a80a70ffc1db80f5040e01841e68151060610444f484931f9e0f9c6cd8019001e1b6c2d88a19163e033c10a827704c2026c233814700a51046181820708220f9c6c384138b6223fa208c1c11f490ffe1db80f500c2000c122830309260ffc4f485e7009a180c36d84a3062e36921ffc04d07ce1b6c6c443fd8a2a383a040c08111fd0c2e185860287cf0fec20085e6876f03d424982dd026a070412287e10ffe0edc7448fa51dc6297c2808fcd18f23f3a1dbc2dd026a25c41db8e77009e38ea1dbc06d05ba0edc027860306163bb21dbcfaf1da2162c63c8fac838314ac3448b57084a109c21e81c115aa09a209ac06100c636ea07ac3ed01e90466158825081eb04d408c892708a60edc194815102be00842d480f4857b0ca4096416988d236fa08cc135076e04640b482bd07ce01846da8dbb0af611a4301830b1b7d0f9e18182450bce34ea15ec063057a000c03685db07bb023484d416981d612140a885d1139205a423e83dd085a179a1eecdb5009e36ba0b4c48502a2018c001806d01a60f740b48d8d05da3542096c15f02590ede08c82f902690e6603183b6826b046409a83ed00ea0e64030837c873304641cc813500ea0fb41e883e687df013436d43e79c320f9c7e143ed92d610dc5868825158609cc38c81e687d714440f043d1800601b21ccc135082d0df670c84691c0d04d608c837d0b9e0f4409a839887a30fac0308e0708d2386418b846907a238621f5c1190b9e0e66001806d07310f4625b84a30b120734169439980060c0c301830b1f8504d603080631b6d046609a85db02310e1e2298021065210bc07a41bb80a22b1a04dc09b037628ea194c44f06b50ae60318224831f014415c818f1a710ae64738a351221046610381191f3505a603182628233081c09a811907da0df47098061070e3b6208cc207026a0ca42e785bd0b72108439a805702d2046415c867b0ec50df62dc8860865310dc70980610b9e3ee410e8b1f1db1073e2de852b065210944a483e5089e073a194c4cd1265081e07c81c8826b426c2e0909b040e0f441948fb9017a3e6c15e8e7f07ce384c1ef8d9109d604d403a83ec8653426c182837d1d120f9c6dc83991a72244427580bd15821f6480b801306510f9e030830287bb086c1dbc5770c850df613f806306fa0edc10187e086fb09fc0318fa5019e3b8a103c417040e0df4075830507a20af4745437d840e0f447dd82bd0cd239fa15ec0630605081e1ee8fc11f7214ac34485a5017a0af41be84ef0a46081c0af861708e50f760758fcd07a3169405e81c8879f177477b43b98c4e0f821cec5650f850e6605e8104871b053c1c5c6770c550e1627986a686f30b3c101860086ef394c1a98e4e86d30b3c1b1c2ad05ae402c3eb839884bb08ec12e43558ab61f5c16b42358aea08d21a7c245131d0d2e13d84b305490aee17682ba868b128c25483171e050bf678c8f331d4e0bf46af426b8c1e09aa199c3911e710ca620184cf044e0c6e164808e862b014478b43119c92356c1ef8ddc8617128c18b41df85ae0a9404187d710e6128c26581de85fb0b3c4a842f9809a2b1a175c017046d0aee52c8b22856b0fec1e442a381f20822147c30b050109d62e186830b7d098e2bb902e84b31bb4207860683fb28b40fe40878d0e127c04384e28487176460a42358da60c4436e4223856a02b20f3c63103ce18ba109c3ad05310846343842b0a42127a103c41f03ef112c2c641e78b822e0a0edc5cd13510736226845680e718b4314836300e506f62108423089606220d7c4f901f906a601083ea834b0074229844f083a10dc0af840b07de16f405f8499000e13ec15d419f81f2126a08ac0fb0229065e3838124831f004c80140f5818603d457483a515a104c62e889c8825b10842858422823318a432785be822b14b405f40eb8242121408a84d3023211442eb84e700161084212801d084e15342828b0d01d610bc0d2818f027a14cc57a83770262048c0b982c904a6095c3128ba309a20fa41f983e70df612a40968e6103de35ca0b1c199076504c60928131023d0486228842501d604842eb845115ea10840de801d21260fa42b8815e824311442108427037a00740ea81630bae139c58680eb085e063c0af84d107d20fcc0908ec31c72352c6e68ee3044203343c288e68243175c2288421037a0074075842f031e057c26883e907e60ddc586842702c6134c08c84e7032e048469c8d2300be0742090c4510842109c0de81d502c6134c08c85d711ce209c7f688770352067c53a8ac1116a04820d4cdfd142a0bb4704419f91ce20a43c5805f019a01e40c2811e832f366c70e8e8900be03341e38829023e1e2c0c28078831f16642b8841b07d10626290855c82bf10cc0af416382c6) (ReplayFast.packedGroup 6 0x70c77b81591e8e184c1b8846b08cd11c60e18eaf003a3af4309827d0db611be22b8d4488270dc4235841288db0074222806d06163d12233cf410a2a3d12232c2c31e7d114600e8f3e883f070c20bc4471e7d0e861d083ad053209821dfc05f077d104e75d85151d6d104672a805f1bd1101e00e891f1e7d0fae0268a0687af14d46b641278656049a1e1c3fb055309ec7f883d715be0aa2134c43f04d10efe0668a6506bd0d6e0e6835a822b10fc02f816c81df3d2479d83c307d63d340778f4b083e0fe43e28eb081df3d341df85c7182a118c08a80ef1bd50efe1df8deb07d30fa441243bf9e9a256c1da83bf12f103be1df8ef88003000407741bd82be06f21f5cf3b003a21921f4cb0d086e2b0c4b5827303cf14dc0f3418983120f962578210879310fc03181d287873d240b88f4c877f018408c4399839a057c210436587f60d921c3c27b04fa0a7c7f88a35087a2bf42a74365880209f21a8cc791b010b560b28e8d00ea3a3a112c2d508be1b0c11243478bbe0d4219ec1650375093e3f9881881db085412740c381da030a112c5c10449084e128825306fe084c1d943398b0e4222193c05f06d90c660308dc0862b112420388e2849f1f543ff81dd049e2062135c5df000a09ac0c5416581f205920e5c85305ad05962ed84d70d0e31d40e5849d0a4210841f48af502c90c26309879c85fb089c201834684d7061c21e826a85870bb404b4011802208da154c07b07910a9e5e8827c83bf089c20181de84d709dc02e418f81ee063a123c319048d098e2e9841684b3173c12c413f8b3204fa0b7c57102dd02d61b280b484bb03dc489422d83ae0072114c0f9045108962e8825c832b06540c0422184623ad20e7c0f90db5070670383df1b09069616783ea82eb28d482683cb0792122c246855f0a72137c2328174831f0ce443187b1122614a434e4153800228ec08d413b84ca046a098c43f04fe09aa090c57907ca116a00ec20707da0072053c019018d014e48d8342803b007402984931ebe056477e8def00c204c4029801d014e396c6f784931ebe056477e82c300c2249c028842707861b6c6b640a7803a014c6f784931ebe056477e806106861dfc0538d6d024204c60aa8f5482430ca427f812c80a70564103813102420254029801d02a63c842158927062a04ec7948427158e063a0a9c3e705ba35742098f28827704c4090892703760e1a098c1590242014c098852b03922d5c2128111017a3c5421e8427160e23fc78c413180a6007478b412187da0564029801d024204c41038ddf1c96017c16e89e91e52271447f41318242014c00e8ddb1e2e070402f8e468243014c00e8153024214ac34481c9084a108c05e8427026204ec2d283e5039e126425183cb034a20bc2bd82fc82433c846ef8e4b1d4a048402f82ed04c63caa0a9c053003a3c5c295842503963c52032c3c707960fcc2518502803b0fb400e40379e2a03ac78d401d82b2007401b80650d0a0d14169843d0a8e0fe40a98efe82c3131c1768563105a1eac82d9065115101960ac801d006e3be40328e9c806f056401b407d8fae24ea01bc03700fa00740b0804d0db60f9c16e8d5e82c3013436d816107ce11a40c1c5151ac500de03e801d0306036478a8f23009a15ec488806508d2087436d88910c061e0c6ad8059094a00dc18485ec830710ac78a84690a9105861f38d5880fb056400e807d1bb600f46e1407d82b201f400e816100be00f47174161860608c42498ea680fb01f40acc69f15e2189c19e407d80fa007472382dd00be3c64001806d0a2a3c72098cddd1c92017c4f483031e4a1454791407d82b204c4032807d12da14c4026816080fb38dc03e8dca82b304c400e80651c5e3a8c6e180eb00be3aa411289fd177d04c6098804d12da14c40ac8161889e0ce4431869d030505667398e0700fb017c026869f084e25b4298832f0f1605640c08185064e01f20acc57f0ed504c600e8f151bb60074723805f003a000c03683031e3a04c478c40ad80be000a00ec3ed090a0b0c05689f100a600746e28d4500c2104200ec48507de0072056c485003a0b0c02980d9005b013c759401d87da014c22e801d058625c412287e1105a158c17282e7097a00b405681591eca05561fc815501af2cdc0e940ad82b214540368f6a805b1be4016849302323972016c32f20fe25c444d8643087e09fc0e980ad08da00b415383f9045a1f943ed88db11420dd4154864a803b0fb4029845d05860e640b0805304420d0c3bf822b009e013406b800b003a119c6b583bf014e1142233c0eb1d71088672c80eb1cbd035e1a180030efe1a14233806d01ad05866f680eb1be5035e06b80eb09e9035e72c80d702c2029e11080a688cf16fc2ed83bf96aa3d621ccc2c3009a014c22e83bf0732002a22ec06100c636c21ccc053009e007412287e10d0a000c301806d09460e6200ec01d1d650efe029845d1b62018c1df445d80a6054419683bf80a609143f086850006180c03684a3001e0e661df841b07310efe18b8e61077e35ca1ccc5bf11fe176c7ab42c387da014c7a582c31bd601841cc8f4d02330fe408c815488af0fec20042c38586014c7a58f49124e10ac2138f4d009a400c0098ac71bd635a403083c288a301b40b0442b8ba20c12161c3ed0585106e036808c8587014c7a5841b0586))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc2ef8023031610f41df8469007e10e471540358046059402887ef031e061c13b85df0046062c21e83bf08d200d408b8e26806b11a4011818704ee177c0c5843d077e100c11382ff010609f416b8363094e1e0c51a87d7059a00d447388bd01aa010a17fc18704ee177c011818b087a0efc30981171c59065628f819485bf01443f7418f81d6063c02f82df04d6349a16fc2df0bbe008c309836904d6045c694418f81d6177c0c78469022e36a216fcd2b04d7118c2e383e8831f0db430985df08d2045c6d6406b830e01ac0c54053819a014a024c3471d2d00ae0c78049017a09ac73981ab009a3e6c17f85a51e2a018c2958b57084a2524213802a84d701240c7816504d60b060268e7484d7061c13b85df017a4264004818b087a1124135816505820efc026816507da3822160c04d1b0d01260c78049058207247cd42c19e9239cc0ac8f1500c604b41b08f9d0412002e6c282c1044e014c1a180cd1c0e004c17e800a825b018c1e88fa08093061c141832911de012409642d5871201b2163c02d1ea9063e0c780bd123d09ae1f48055058d063e0c7826b039205647aa802d1df509ae13581651cb605640c6c18d1c8509ae16a80230016004c2ef818b087a061c13b8159077e375c1358dc485ab008c0058ac702b235541358d44858f061c14182890652177c477811b17ea102c09642b780be27ea155c5d304e9063e0e482ab031d0ace16f8b60831f063c15980230fde0d1c15b804f02b20b1c6f242b780461fbc1a382c71ba50ace01187ef0bbe36e40c3818b02b209dc21e8ddf00ba37320c7c209031e0acc02781590ac23772159c15908d20acc3f78e371a923a8c76f806306c20d0c17e8eda856736dc6ee8e1904560c2a0c7ce7f1c263644009818f1e42018c1a189e91f7a002c1b082fd1f710aae0e482ab158e0acc56380230bbe1be40ac800b056e0d4c16a804f058e39421a9c34713d2018472542b78bbe008c0c5843d030e09dc02f826b077e27a41638d6285670acc15b82c71c7d0ade1a38e388567177c011818b087a061c13b805f05660efc1638d508567008c2ef83788067128c0928123030a04e403c83c100650aae1558209056639fc02781591c910ace02f835f0f0205644f482b3009e356c792823d06c23c8a155c2b70b7217642e98209055639fc2348e85068b1bac18b84a3096e12e4169816708ea150a155c05f1a923b6c15580cd044e014a16dc5b704790ade15b8e7f08d201d474242b780be27a403a8ede8567017c6c88fbd06c20d7c7dc878104790a7e1fc8eee85171a0c0ef421f803e3d6203dc07b11cd055e0ab88bc840b111449d41d5862e12dc25c835b073101f603e88bc8373018406bc3fb01ae07e2097c58304f504861c4836a80570484097802a809313445e282f3009106360278e3082df0084229811102de042209bca79030e0754375828911d607fc08d840b16f904662ed895f031902d617984d10dad01ae13b843d077d007e035820700d603e400f81191e863d3c05a8f011d7208c41768061043d046600f8f4f1eda01ac0e18e5f016a3c041958eb90183086405fc505010d02d619f806a803f01ac07c806b039201ac07c801e808b01c4077401f803e01ac0228ac304e620941bf80b505320eb415983b3076a19ba05ac3cd0ac1011600f806b008a02d4309801f053e184c03583cd107e14b43ac8935084e116c2bc82a509363ffc58a40b59cc637dc7a3805f023201c47b44045803e011403582090c2602d405f82a504fa0bd47ff8393097a14b43ac8137093502fe1ce8d30816b10f421f8421107e34c4213832d03f101167318df7087e01141048d74808b017c055401f803e3d4c36d8d6900770fec2008352803f01ac36d801f00760fa4022827d0c263d1c1a2882c808b0cfc1c9403b8db61a0c0258c150b8e0e4425a85190a4214b41cc85a909e6122435382db007602d412a8ac304a20ebc5b582b7000a030200fc6db003e0a2c02281b9040a13b412880bf089a2dac15b8bb4872710041fd8d1b085a35521a2cf4705da3af219fc0fb0a5a021a14fc32d06d901ae0358f4f1ec20a7c7a1803d1d710a7e0358f61053e006c75c8d710de61f247b5429f80d6070c72f8f61009a002c3798f6b00da000c02f80131be501ae035804d1e9602f42038f630c260fac20b806b009a02f42038f630c260f340e18e5b0ac20a7a035c41f00d6396c21f833f003a056479f8efd00c63ad42c983c900ba3d7c1fd827707ad0cfe7a58e5b087e3d8c309827d20ca1f0c6b6829f14e63ad400d8464853f0c9c6f7406b883e0a7c0ac806b1cae3be421f806302da3ac2035c159067e013c721834500d50cfe0ac8e3107da10fc00e832d067e426c48f83cf08da37a219fc1d300060fe420d429f883e0a7c4328e57087e00a4758429f883e0f3414f803d067e184c7318f470ac204546fb433f867e00a214fc41f0726119c7188eaf082609ec221843f04fe12f430782e5053e193475b873b0b9e04c42dd86dc877709f425485f707750cb622e832d1bad0e4e1c984678c263af21c9c27d041211ba19fc43d087e108421284270a0a0e4c1dd833e856309cc21b8ac3056229f220fc467083e00740e18f3e883f119c7b186131e96107c75a4467879a11c4263846703863cec077801d0a2a21942358f5088cf11c4263804f007a) (q (ReplayFast.packedGroup 6 0xd92096c12d02f60f3409b85611b7104de02687ef1b8200fc1b08344825b0f3408cc56102d236e205ac0b5001605ec08c84b101ae34f208cc17b071227a408c84b101ae36a449d82ab1b4504660bd84b101ae063c6ce40b5801602d406089e90de63a6a06ac5c7068903064f480031276035c69d83611a7d02d600580b502f6035408c85d3018104660bd89e9022e3f7a06ac389087e27a449d808d10761f0c21c8dac816b177405a40c1871224ec06b8da2816b27a41c4817b016a0354060410192763f3206ac5e107b9030649d80751fb102d64f483c9040e02d41b080d71aa2013c6cf40b580ea035c1fc8da480ff184c035c561154100d62b08de28067158468c402b8ac2040a005c00b0056008e00d80f72235002e00580231df600ac7a482a3058d00ae011800b00663d5419f800b004600cc7aa8e5900563d747a48efb00d6002401a8eb280d7002c0118e591df6018c0158f5d02f612c410f403586560302019c00b004600ac72c803300fe37b2019c05f000601b43798f5a8047002c01981651e960be400580331cae35a4011803500d637aa01ac16500923d2a019c0230066059416f4033867a079401580330046177c0c3818b05120bec0c382830bbe008c0c58a7903fe04fc05a40338066002c01185df02ca061c0c58277087a00d406a818d1cb503562ef8023031610f40c3827702ca01ac6f78dd70a260cac3ad8dc4806b05946b68d311aaa144c195875b1a8900ce005802b1cc637dc0358d74806314b4020400b801600d40188e73054636142b08e07008601c47ce400b806a00c47cd8645006a00c47398d8500163c5406a8e0700262b4c0c8826f08ee00cc047842704ae093413283351046046c7ce82390ba608340a2830f0921035602f804300063e7403685d3022e3e82005c035006239cc0158fa300c6048402684a9025a002c58c8438806300ac01a80311d0e0354741828d0eee095412b8321034a31e474240d58de6035474240ed8d0612d411440d5859e0352067c7d50ffe033203fc0130dd609cc412807f02c61c5a066c5d9051a1ddc0f9825480831a0c020408f84aa1ec412e85270d3901e6031832f0f76144c09080cf09d101be0be8429030100c601a856100610146146877704aa095c08040338ad60942018c06f00a200c401a80330c8a384c155845f05ca38644568257003605ec1298e1706420902019c051006200d4037803300be006c0bd82ab0c8a03b2019c05f006200d432289e905463ef2018c03100a2145401a8e1913d2018c6ee8033067e384a019c03508d23862018c031006a014428a805f13d201c47de4031806a01bc028805f0ba600c4146877704aa095c12283210faa1ffc0f4403180be174c04780cd00060d7c1a1843b0f021e24164804d0c0600cc0028031042a076410781ef04ee109c59983be8063128c02f83430f120d7c3c080cd00a600c41e08139140a01e2047c05f09623652037c0350056014470d805f13d214547e54051811e014401a806f1c2638541518d21044e100c08c8e1702f60a340d58777000a095412b8321117a229418d87d48233184c1aa803f05163862080c321034901be0478051006a01bc00d817b006a017c15180ed89623eea06ac613039501be02f806f1f72364c08089e904863f0a037c05f00de1ddc4f4825702ae36441218d9680df017c080806e811f014401a802b1f7e386c7e2804305463662028c0350056014432280d502320a343bb81ab04aa095c19088a5059203b470a8403044e22f43ea87d3011e402c002824e81db0a3412a83210eee095c45282c90356017c066820300060d7c1a187810f1203b430180050065046608084691c3200fc21c410180be12c40218fc081ab34842348d9718f2017c037c3091b29014670d8fc5009a010c1048d988087017c16d4035808600d401581651cfa008c16087ef02b636d40b28e7501d639e43098e7705f20a9416b8d35202e3ffc00188bd00de239a021c15b008600d40b280eb01aa3e9c309826b0bbe008c0c5843d030e09dc0b28e0900a2361c767805d026e3c5a028c05f019a014206ac26b05f203ac06a806b1c16383430982a7007e12a421c8e0e81ab03ac6c580d51a3d01462fd82a0808700d4015804302ca3eac01185df044a061c0c58d8f04ee10f41df8e11009301343f74043805600d41358fb11c2205947d5804d030e09dc2ef8023031610f40218ac71b1d010e02f823d019a088a01cc53d1c5900d60158035007203ac0b28e8b0092177c08b403982b6008c2ef816500723a3c309811706d23a3201cc5df0046062c2278449087a061c080827702ca01441a3819d158e06ec01c8e931c760464027813d032a393201cc6130086100c113827d038e07143c1803883772e640218d3a833b0d1c2ef81171d3503b61468409077a0b940764035806a056e112815a831f013c6a7415b8bbe008c0c5844f030e0a0c144831506de056c19c813d033a046a06ac6130107017c3ce405380be014a01ac165005606ec01a40438c26008c2ef827d05420d8c53d87c705960b3425384a50c9219343a9866c806b03ac0b28035008601ac028808304d6387a041c0230fde177c0b28e1d1c46184c1aa81171c4101ae2ef802300d5010e0b280eb0046177c6d08d9d0c26045c1b48d9e806b008c0b2818f006a01443f780eb030e) (ReplayFast.packedGroup 6 0xcc005802900fe191478b407f80c60e2403f827104a60d6449d85dd022e029411d845f0b82425431886b7084e027c30640a59f4a01b47d7407f8dd601a62ee82f300360fc2019c029003605ec0058029079a158415182090046013415b800313d224ec122801b001e0c1c21c803304c63f3a028c2a3005100ae00d817a805300ac03480510052002c55784010faa032a028c00b005601a473c80291a6a2abc02880a480d300a419f800b005601a405f800b005201fc3eb80cb8bb21bac53c8777051a0bcc12b88c30419030626381f0817f31e46c38d8d0f42351a034c02b0052002c034836500161bcc1fd80bf01823e9c7d987c91da5030621f86130a8e0a747db40bf87f6014602887c310623ffc20683c680d300a40058d8700d21c3c6a3406982b201a205ac5d9051a163c1a08255066a0122034cd8f0c26362a028c43d12d9012617986e5023500ee28a8da280571bcc0154033836209f2015c029067e00aa017c3fb107e1d6421e8427109500ae014800b00560564017869300da00cc69c803b1d1d00be69f8e8d005e0fec0268e9701b6033c128817b04aa28d412b800506420ad41e388a50946109c164812502e6108a015c00b016a0fa405f81f500561a4c02889e91076017c0248e1e80570fec1678517005612a43e48069044e20bc41584bf100221f442e80cb128902fe23480c0816b002c06683e9016a02fc716803b1c56115c06740bf80be035a05acd2900be091405f80b50f3902b6056806c819b056401440c18132348a05fc0cf1b5102d63098d2b1b5a026602f89e880fb06240434029805201f40058e47079a026402f85611bb50266014807d0016035c6ac407d80fa002c0148098814b00ec73e40999a6a0f3406b80610ac236d203fc3fb107620bc2f2407d8de6002c014807d00c6035a03ecd8d05aa361c1c4893b00d701c46c44049887e1f0a015c4a9056900a60248009001600a40158d2f00d60724729803b1c9e0a343bb825504ae0c8403e81a51c9a0aac728406b9c5e34bc00480051c961f2472880bf08ae0352015c02b00520124004800500160724035839100961a0c07682ab097a14140c28099015601fc05240ab8bb20a342c785bf028a095203fc3cd1d323a4403f8370814b0bc412287bd019e05ac1958e98813300240e483cd01320184052813e81330db4262861307f63502035c009039202ac04c89e900a20f3403540999d2e033c2168dbf0132256a055c3cd005e27a4349806105ae029630985611b8100be69f803b1d3500ae0178029025a0a343bb825504ae0c840d2802b009200a4005877704ae0a3412a8321034a002400280cf114a413416480a51a7201f428a8e88814b095c05a8d2d00fa00d607a8e3a80673a2c0288e8c805f002c014802f0c6600cc0278d2d08ae09f430980c11c8100ce1e68d390ac206e46dc402f879a00ac4f48061023100ae746804f1c7d00a60248009001600a4055802f039200ac2ec828d0b1e095419d83a3074a23ec47c8663041a092c2fc895a805700241e68d6100661a0c1558f310786010c0154033879a00d4019402f801602ac0148049014a00bc0048005017f0a3412a83210eee095c34580cf114a413416480bf1a8601f44ba8438817f095c34580b51aba01f44e28438816b131c48b848f094614140da8124805f0f347958d611d52131c017803580be00d2017c3fb03f22cdc01740a5816a0a343bb825504ae0c840d28f2d1d56358c1fd86ab09461ddc12b828d04aa0c840d28eab098e002400288a50066033c16490650f52048c1e98139014a04ca05acf2b1e6e35843e48ea8815700a4024800b0156018c1158009000a27a405f806305e21ef402580ed055614140c280e102d6226405a40bf80c60bc43de80b10ffe1f5406681c91de23f7c05f81268157002c01480ab016208ac0678515016a17c408040b592763baa055c0b10ffe1f5403189e9019a034a019c24513d2033c79b40298092002400580ab0052072401480b500be0f3409b83fb006504de31983cd080200ac13e40b5887e09a41cf8136805310fc05a815700be0f340ad843f0c660f340b1805907f60d846a189b70051058e345843f079a0f54418803305fa023421c415780be0f340ab846902b7158415b4157879a15846f240b583a602d40b683fb1a8502ae21f800900c608ac134883b097a27a40558391039212c43e18dac815708ac41d8063079210fc4f486f3015605b43e18d50828b0cec24188fb0cc504fe00483c305520fe469d413793d2074c1fd8d62816b0fec6ae40ab87f6367a024c00b016a02ac0bd80491562100406a8e4b040e0dda06ac46904fa394451980c186c20352024c17b00be01246f187ef009a2cba024c05f02f6012410384ed02060d9468c4049887e017c0bd83cd00920fec3e1854710623ffc1e384270842108c2b9845b0b4614cc2b084a304b60c5c6f240499aba012468c40ab82f6030410380ab1a5e28cc1b240ab818213b40bd80ab1ac2378c4f480431e6e0aac79840ab8182081c0bd80ab136e1e72060c17b026e0304519836c826f05ec09b80d71ac104de2588137015710fc0554137887e0f346b28d5d08d2358c0e9836100b104b671e804f1d1502d605a817b00c2018c00583cd025a081c2768dc1026e3452096c00b016a05ec0308063079a11f4096813780fe))) (q (ReplayFast.packedGroup 6 0x37e4038833f025b3dd41028f068257015c23c80431f2a0594095404380ae176c05b830508f204b45e284932136056409b8ac7027600fc2878043027104b602b85db016e0c140b28479025a11a47cc86130bb60c1423c84691cde020c701413b88d23e4209cc4691b0104b67348f8b013302646fe405780ae02dc7008f81027201c428a812c82733e3c76388a7040a3e2419f8f0e825b3e54095c4691f11015e0958493025a081c7be846900ae3e0a096c12b040e02dc0ac812d00ae04ec1fc813908d239bc1e48f10827737f41028f0a80af0c5c21a858900ae1084212852502bd015e2e3816700ae150c1338474825b3c347c3804f1d8904ae0958a53016e04b47bf80710a2a3df42348f82825b072c16482cf1f06045c33f85c702d2077c7be8d79009a1b6c09d412b82c6184c09585e100e2055c2348f8c8257184c7c9861302563e344538eca825702dc095833f040a04b20b1c16b00e214540b181ca82d705ac0b88f870e1e3b120b5c16b039609f416790651f2201f433985a30b3616a41cc8e6e82d7045c0e582c902d30e4425a86bf0911058e1678f8b0e1e3b220adcd7d1cd60fbc7c341579f3214547c9414588c206a209fc05f040504ee3ce80e99bf6017c73340b7958610dc5868a7d056203a405b413988d201347018f111f061b6c03080d71b0104de0b283ed1bfa05647858061057a10d44be41338b3a0ac2096cf130c263c3a095ce050c263802057c0af1c8a017c6ec40af80c202ba093cddd00ee392208fc3df1c6d046e63c8d9480df0644296806e823302344ad8da882270a1c1c640ed9f4e03b473c410f826a3782080c5cb05b208fc0f640ff81d61724136825104a603fc1428305022210ac29b8b7a81ff0944129837f05320abc57640a7814e270a07ec52107610336066838e81db01347fb40e18a2a38a2024c14901f2168402440db8ade01f607c807c81ab0bb40fe40cf970e19f45bb85a303260a6a066c5990ae208d2065c29f1dc101fe02f807e817f017c11840b589520fe41cd40ad809a27ba052c0610809027e03b8910811f031c4228ff6811705940b7408580d23cfa011c1d7004501a60e180048037006c0428e5b02ca396400f8c7900360fa46d880851cb603e400d80851cb6059472c8687067e01c47218e5d088a01a2042c0050036395472b803d1c6101461528fff0796109c1b384228037006c04280051e7e007400d808500a2001479f8f631eaa03ac7b08f4b0586002a042c051000a029479e8479010a00140528f4502b23bdc79d84a914ed02160288005014a3cf47a3809f01d63cec042841109623d0a042c04d158e03ac00283a100261fbc757804f1dee082c047819108ee12dc19a811f010a052c09d808a813f02940028f4700a23cf47a2804d09522b1c169844f013e04843f78ef70832107423b40a5814a01447a480ab807a3aca052c479003a0fa40558051014a03ac43283271bd502960528f5a815702ac01e8ebc8157014405580eb07d202b430980b4815b3dac0568df2816b110c13e82ed00ee3712055cf5b07d202960568dec80a3007c2ea811700360014028845100a2001405281591dee3cec0278eae814b0074028409f800a0292028c01b00a2001404f83e91e7e37bc02f8220813f0fa4002809f1e8a029620883d0813f01440b08ebb00a205842cb83d080ff09143f0807f087a0dcc5a786b304ee2ad406e407f86be19dc2ea81d307e603fc07e82770d663202028c01f079a006c0028f4b01de170433b8f5105aa3be453c8bdb0e7218a42138a3d1d61011622a86770b82037417b84fd05c6057c483859080370594242800500363cf400e8f5d067e3bec022832b00a23d6458182ed001501460b2833f1df600747ae832b0d0e121484080bd010e14142da800a808b05940028044809312bc1e2401b800a1a1c00f8ad7210217541248c7902ca0cfc1f480ef065a021c01f801b0a4206f403b85a9105a084417282948067126c20781ae8037007c56b8f41000601a2005ceb502ca3aca002c00b0046001472b801b003e0a340bd833f04aa3be41908eb104321414089401b804600147a5800b00a2006c7588d690f923d4445385151e990016005800500460144004801f0066396c0e4833f0d0e02aa019c005004638c400580a5114e3972002c00b0046007c1468033000a176412a858f067e0cec47d8c8100fd00ce04f800b0046007c2ec817b051a163c00d8255064200cc6b683fb0092165477e8505069a0e52019c01f014a145475d803300da3a7400180b50b2d029600f828d04aa05ec00d858f0bb2013c28a80a500930cd402440a59aaa1f24781409f8016008c00f817b0036029404f8d4501ae017c5a98dc4814b007c0bd801b1ada035c02f8b531bdd027e00f817b0036027c02f88a716a637c204fc003025620ec2d78d6e80ff0e8c1d288f903410126375804880d320bc41d83da8067013c16a8eba800b002c011801f0bb20f340bd8bff03560a34002858f04aa0c8419b8561000200cc12287ff10320b94123820c80a3002c011817b003d00ce0118159065900ae26381e28053043c211842508aa06fa011c051004600cc014802b05820822015c029005600cc014800b00d219147458e4b1d1e0cac309827d092e0b9422f89891d1101a601486eb11de01a2011c023005100ce02880290046) (q (ReplayFast.packedGroup 6 0x462037c95b1b35017617580c90056006c02e826b00de34ec6c48d2500be27a463c8da480df0bac064805d04d600ac075801b122201bc03fcd2100ee34da037c2eb019205a202ec2eb005603240758633003601746c284690236365a02ec2eb0192006c01586770b8219bc56b805d00ea1454037846909520b546ac817314f22f6c083873904ae18a4213815f07961bb441787e701b901be2e0807f1a51017617580c9003634d42348196807710dc0798a7c80670bac064802b01d601d40fa80331a82354c012803b1a56017c086403b89da1fbc0268da08067017417580c900ea006c16e803300763b5c7d884c7064a0a5a019c05d00ea01bc7d582eb005603f4064801b00ea0b7405180331f61028e00782eb005603f406d8049037901be17580c900360174015807505ba028c7778ee90b9a09d477a89e901f2390402f80631baa01bc75640a385d6032400d805d00ea0b7411882ed13c2095c45688ab0592028c7478e9502823a6a051c2ed00c6028c25e80bf1fa214547eb40bf867e0cca02ec2eb005603ac06480751d0e3b8402e8fbf01f23e8c118805f00c6386c0378f2680bb0bac03a802b01d63e8c01dc2eb005603ac03a803b007a3b8201dc2eb019201d400d88c505ba11a41a4402b817e032402e8069016e034401580df003600ec070810302ca034a081caa11f4e0c0c3db89e907fe3f32070c0c9003601a405f80d100ba00ac05b803b1542037c07082dd1f9a3e9c3db89e907fd038606880c90036017401582dd017e00ec06f80711dd61edc7d6403b9d16059474182dd00e23a42015c05d01a202fc064801b00d200ac05b8aa10606000c748806d0a2a3a5a015c0bf00c6034406f805d0192006c0908303005612a401d402b80c60bc4823802b05f2034e76e87b71f3d00ae242815100563bac16a851501a5037e02e80751b56037c7e4816505f23f5206fc0bf00ea01740648e9900c6034400d80df1faa030477940df80ea0b740388fda80bb01d430980e100ba3ba4064801b01a2184c05f81030572038402e806300ea037a081c05d0c26032403a8e4080bb03840688613017e032403a810300ba350417c8e8e80bb054403a827f0346017421e86410c6e10842128505036e042410c85750642298c30f8252820702fc068861300ea042c03181028217038430980bf019201a403a8e8f1d0e02dc18c80c081c3034430980c9003601d40b280e11d0e0b740388e9481c305940688613017e01d403180e10207162c1188fa281c3034406486130036059403a8ee105ba01c477740d18192006c034807502561e5a05fc0c9003601a4068812b01a2038430980c9003601d40c5810b020628cc05f8ea88217042c71e8dd100be0cfc772846906063bc428a8eea821708c401e833f1c3e017c745403b807636a2068c0e10c26362c0708613019201a473c8f1b016e383402f80d11da63e7c060833f1f4d0386034807501c21e5c03480c90256006a070c0c900d201d408580e1028e0cfc519414780be02dc19f8de681c3042c0a38075031603840c6805f01a2379a0c6c0e100ea0324085814701a228ca070c0750192042c070805f1d1e3a1c73e80c900ea231472040e180ea03240c5801b1c46386c16e8e1108d20384716418b80d202da0a3c0c900d201d46a0805f016e34aa085c10b028e01d40c5833f1d59062e03a8231067e3c7a0a3c0751dd208c47d5410b890a032400d80750216354c086c2311b1d042e0268075158e042c77082dd01bf3bbc00186030a2a037a085c0750462000c2f88fa281db32041c180e70001032608680ed12fe0a4c06440ed81da051c08680690db6073c08580231e85042e03480b7009a387c597810b165503b60a3810d012a003c0e780ec828f0434562861300d201d40a380231e8d051e309810d00ea051c36d81cf009a3eaa0a3c069016e184c03a80d9030e051c79382dd1e6a01c428a8f2f08d226ea0c3c01f1eb9051e06c8075028e018470d82dd1c5203840388e2d08d2388a0a3c07504620c0c77789e900ea0c72086c06900ea031c08681470c26363c6c180b71a56061c4db8061060627a46d385151b59061e03a8187067e36820c3c075007a354a0a3c0c700d2362c6bf81471b2a05946ce803d1a9d051e063806900ea35fc6c58147136e031c19f8d9d118a353a0a3c075018e043403480b71a4e35fc6d58d8b065601841a7830300760b4203ac07502730bac034407580ea0476175801c80eb0bac0c6820707da0564477818f003602bc011818b0baa01d40c3804d015e003c0a3811d0592000c21d8138831f05ac01183ef010906361f682eb02b2359c68e8d5700c235dc01180eb1af208144f48d7d16c636020c5c8ef06610626164834e830f25f47b940fb8b9e2562019c0fb0a5a06f41d48032830b17044ad41078716155c083418186460b34162417b80be371a0b9c4550a4e10920b7c2eb02db006c0b5c29312fe031c064c45914c20064064416985ba006a0b1c2eb1d82058c757416781d6008a0b1c16301d63b1a0b1c633004504ee7018c791c0104de37f8422804704dc0e18022826f04ac09681651ee6176c1828e65026e37e402f800308f204e60368f78826f04cc096c12b1ee202dc6fc81151aee04dc2498159025904de3cb8364822b04ac05b8df91eee04dc7b9804d0db6399408a8ebe826f) (ReplayFast.packedGroup 6 0x10e0758f9501fe010c7a240798656018c0c4807881a70b3c068c0010395033e16780328193000416b40c780c2000a062c3970682054a060c01f1e7902fe0008414816b000436840a5800204a2051c00104f5027e0578002812700041524027800209f40498e670bb6009c734815d022e001204ec00104f9024e00083651a6600040138e69009a2b1c7338e33098e024c0008e67004e39a4719847b0a2a39aa049c46b00090236000853a80e7000402382eb00360a9480b82d7088215ec01a406f8002178a036c00102e1019600080a480ab0bac00d400585d638fc0028e6f1cf6011e0008446807f0004387403380021f3a017c0010f39009e07c80711cd605947338687004300041c3400386da00060108139005e0bac0018001004e006c0638f43016e184c6f48f4700c2056477b402f8002035c17580030036036479e4021800600040eb80690042058c06b81d700d2000c00080270046031c719800d02f500860108003004600040758027018e000c0eb8069001a03a4057802f0c6600cc02f8e690f922b8c5d18e6e806700040018dfd0f9204ea010c1d700d2000c010802313d203ac63c8003008e0002010c1d700d20004001802301ae00ca001c001007e179c22b8065064200fc00085e70006086c0138021018e003402a806f01aa00ae73980771c0d0086010861300ca0c8401f80010006086c76e80d51f3d00860328321007e0004001821b045a3b8406a8fa2800700840758001007e086c11680650642000c0368e3d01aa00aa036c00300ca0c8401f800103ea03ac099821b00da035402a805f1c1901b60018479007e08b4075816500e63bc42348ed2800711e40fa80eb02660004010803f045a179c0b2821b0c260234321905b00da000c6ea406d80ca0c8401f80010bce086c06a806d007e08b47d5406d807e08b4101805f00da38b2046c03f045a37046138e8f18563a6c10184a900c205d2032c065007d01d634e8254804300fc0008027004216742298111013a2bac5b5806584aa094c13b825700c900fe175801d007e0594075886500ea184c75e803d1ec501d61758eb9007a3d8201fc2eb003a006c0008027018e00fa039cee90c263b92037ce3700be372a032cb97000101562f48000808f035c7c1403f830e184c10f403381d63dc2015ce790c2639f2001c001027e179a000c075007e00041d380b701920032000c0470066000403a80031f1a37f46bd861300223e2406480eb00d639a47be8f8700be0552001c047000201d40158d1d1b06184c6bf816b1a66017c001806d06a100ae0238001002200ac0358055002200ac03580eb008e0004064803301d2019402f815b114e0eaa032c011005601ac02380011bfe229c6e34055800601b402a893b18f23e4202ac0eb18f23e0a023c075007f01a40d6809304da17241288253036600fc0a7822f03da0b64067403f8b9209b45bc829a806700cc07e81bd007716a407c83e48067000417580d0800300fc17580c90036011c16e8001005600ec0358e7700be00340078ed101823e944ed80fd037a01242d48149095e14b401880550246126c1ae83130065011e00082eb005600ec01f80c900d6011a02dc3031f39011e07582eb00363e7404f8e7280030bac064801b0002244410e803f005603ac15d807705ba38da019c4f100b50006175802b007601ac01f80eb0192006c63c800100662e0c210861f0c2e094c4ad832100ca21743ff807708d23a22019c00105d600ac63c8075007601ac01f80c9001a00cc02384210846197c475807300de01fe0f3825280df0bac064801b011a0b3c015863304ae188c0d281e10e061c243ea8b8512f601dc072404798f203ac175801b008e094c12b862512b6019416781a503c21c0c3ea87d300ee21f455c8e8880cb3f0c7e78e9302c23bb2023c43305d6006c190824d008e02d41bd87ff00ee38ea023cc79008e4202000c2eb005631e42ea80750076032400d825504c20944190825700020e8c19d8bdb0e7201fc0fb806f029a1bc410a830d062607743ea87d3146a402c0518663016a420431486c5084e019205ac85d0119028e5ed81f70de2187c32984230dae05e4277828080ff108430f866480df01d412a826100020e8c19d8bdb05d600ac0b9825104ae2d042ea803b0192003400d844b01c607dc0a686f100b60fcc062806f0846109c312861f2102198c363831f05921bea037c32105d6006c0bc828f04660c7a000c25104ae0954190826105d600ac63c85d5007601ac07580c90036000447c88fb0afa198c343861f084606942828fc31f9e29c4776406b81ce01ac12a826101d901ae14885c1000209c40898252807f0bac064802b007631e4006803f12b603ac175801b00d60df4709406b81d6003401f895b18f201ac175801b05ba373463c800d00de11a46e9406f98f200346da8e0f1c160b5425486771bb60b4c12c817317b6112c09e406b85d6006c037803d1c0e383c05a806a80df388430e8e0880d723142638e0b064a0ff202ec0771a4500ee17580c9003600ec16e82eb005600ec2f0826b0192006c075807f122100ee175802b019201742b7834100750176037805d00d6361a037c05d05d60324015806f1a72061469d406f80de0174175802b00be348c01f895a80df017417580c9005618cc00d89e9011a01bc2e683b704ea)))) (q (q (ReplayFast.packedGroup 6 0x940268048804b002417580aa800f145403a80131f963c940038004804301d478a4019808234da006c27f087e02740648045016a02fc072906510021f1c17482e7042e1d4c12f83d501ce0fdc2b484c910d221043be88df03020dd2005c2eb0016003400d816b003d0036038801902d60034004800b019215ec025803680330024012804d004e148428c807d067e1a1c005802100e216a478c8fad1da236242c580191ced0096004800b07ce009401d80530062012c02b80d31ac5015e00483e701921f5c03280f11a51014e01d80250016012c06487d7013a00bc078800500c601dc6f2404b81463fc441f87590a5a10f421383d901be12f4251819e8077012c29685210a321a0c012800b00120b740518ff1072212d425e83d9087a108401d8053001204741cc85c701660e12029c009023a07d4109862702be171c1c2403b82d6076c01bc09d005e043c09a80771c9900961f4804b0a5a1484004811d00160e4400984bd01463fc41ec843d084210c40df81eb004a00ec1f1401580020022005c00903ea059401b80b7001600547038053009a3612029c00902ca00c4029805f00e2016a00ac1650016013400a883f0eb214b449a8427013a28d41e584a3033e15e422d803100910056005804d001205940238d4902ca00c400a400b85d605947a4800905d61214023800a802b38dc00a8ea2809300240238d48806f0cfc004816b0c66012402980d7006d01260b5800905d6006c0b28049014603247f687d70a8234dc1158d5a809303f40de816b001a0122029c1651ce5013e28a8da68033073400c80c2809b01bc0044007800e01e2010c00700410106003811e8077001c1594033800e0702018c0070db500a60038310804f001c0434025800e0eba011c0071fed007600383de8023001c09240098022002409c801d05d602140b38f7c80230bac0048139003a3dcc0428023002200940b5802707d20262012c3cd00120bac00e80850272015a011c3cd00120bac00e80850272171c5d18056803b001c09c8025004600c47838139004a008c2e3801d018e37e2012c0070392027451a802504ae00a4129868300620f841ac86b1028500960038165004a04e401980cf0592004402085c70a4200ec0de80568077001c34184ad0d5a13cc24e402585d604e400d816b0181008e012813905d600ec4ad802280770594060818501dd00a600382570052109c21780df09460842014c423084201fc1284025800e0ed42e085bb0b7204e41f48087019a146401d8399013d002609c82eb0012009401180eb1ee203cc008851500da3dd2012c029004a109c210804d12162422026c427084600942e2826d0c62242412882530cf2053c08085368053009405c8279002100960048025004605ac01380eb0006017c03a80e908d201b400885151bfd002600d816b00120302012c02302d6009c07580251e12018c017402588d2004403680250a2a3c32012c02302d6009c03684690022018c02783890876232c30182c9094600a405780250656144c02187270b0a3b12014c00702d6009c009858100f20094014814b018900960298f8d009a0094702806900f6109c03084230a5a3c4a029c05301e60042029c04d079a0094702827900a63d1a026cf8501d6008c0044025804a01347c24025804a03b46c14025800e04147c283df004e3b2c0548007079a025404080250fdd020604080db1f1a16bc26381571146217c03a83891e250206054800707be009c7cb8ecb087e1e947c6825f097a138c2968f1300c601ee01782eb1e8d01a603483c707f6360c001806100be3c4c562802680d328d404e4055800e2b1a024c00f0091014e001805f00c2009c78980a7025901367bd81651f1a0f3403a8f13009e058a00bc4530222249c2828427014a014c1f990470289002600380552006005c00380552006003c6b389270856109c03d8f40800f013407c8081000e011c0044007800e01a411b808480d301a45148023005e018c42280268103000c04780691ee60bac7a5822d133a03dc03080631c1239d40408f9b05ba022a047c99d011e01841f48e08811f0bac0178f4a80d307ec034408b8a2a3e9200ecac30cde2c3432b80b6802b08ac0644009815a0024026801501420d5a00acecf02ca3b32004c01d079a02f4003809d085a00246e380b1004e023c00a40098012001c0348201013a10b405e806d05c100560118015018100760268a3f009a0bac00e80c91002022c07c8ee881170bac05e808b003e256c75a408b865602f442e8001143203ec1ff40818116114c04040af81e60044001815903aa02ba05cc4a901bd02ce39b83b881533fc40514075832203dc05480750f6205f4212838117bd01d60548527016605dc03a40b395860974126817e815303dc3f7819100263fdc23b80bb083a02e412e80a90166430a05cc0b916d6095205dc17d01761092000c001069503ce00083ba81e3000422040518002014203dc00100f503b6000836481cf00040d340e5800204ba071c00102610386000830081bf000407840dd8002110a06bc0010fe103560008ada80a70004156404580020a82021c0010e2100467bc80431f0601b47c880451b0200447a2806b022901161f48e031ef2010c7c1806d1f220fec1758f45025a05ac013805f00a6074410a8427008a1082041c0010105) (q (ReplayFast.packedGroup 4 0xfdc0658c4909c20382002c00901d6001c00a809d0c66011c20083f707ea00140178469011a15b425184a7090e00746e7805f00e5007600480d10592037415f82e9008e08b404e8a2b01ea138403b80e100710016035800b1dc5000e0b580010006002c0b7809d0baa03ac003800500ba34e2002c009002a02741168469011a15b406880dd090e12f417282bf000a013c33f809101c1001600280771a51000e000816f013a03240b580eb000e0054200807501a6000c1158d3b0a2a0012001c18300b10006175816d02d603ac0038003000200fc71a4001805e017c0318003001203ac003800101e600fc04d80751d41000e0058e750006020c70440038016000c03180751e2d006602680ed000e0bac06c801a800f002c00380271f35001e0128007012a01d400c801d00ce0024175802100de00b47a44021809200ca00cc06705d63bec0268028800f027400482eb004a006c02680190162008400482eb00360324012804d00320274058811d08d2001a00cc019007a39ca003c00905d6006c2bd80751e2a001c7914025804a381c01280370076013404e8d85158a00aa01dc2eb1e9100de1758037018e3bea01bc04d006e02740638126806f00c40638d5a804b0094013c00b0012011c76c402580120274012803d1c6e01dc6e540258062) (ReplayFast.packedGroup 3 0x95c1f0400d801601d40cc819b07c2022409b40038002000c006800b0012011c6a5400d8016002402380550062310c71c8ee5001a001a001c003002a001c02a8009013a01dc02380171a5900560048003013a01dc023846905ba00540188034802b353428a8d508007000c00480471a2d000e001800580aa001a001c08d094612a4004804705ba03441648dcf0a7a374a000c00102de18cc0b5800301d6001400580090192011c00a8e3900ea08ac7524015800e002404e840107ea0fdc0238015045a11a4028856d01ba034425384c3090e0ba415f82c9003a0c7402288c701c2010c26d872705de314a00ec00707ea))) (q (ReplayFast.packedGroup 2 0xfc7698e351dae3b4417a809704fe039c25e82e50e76173c36e85bb01c500460058e7500ee3822002c2eb003e00146b4400380320bac001801b00620064001800b00120bac6b6803d1a89000e001800d8016024c80b8009045a01d4009800d002a0044251858901aa109c09b4015801208b416486b103c2) (q (ReplayFast.packedGroup 1 0x1c03b8d34800f002c00780070012005c6c3400f801600246c3803f1a8d00260008005001208b402a8007001e0b74011800d013a011405187c70022) (ReplayFast.packedGroup 0 0x6400180010012001404e800d1a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39842 : (runProg 6 (evenMask 217) (s39842,get4 s39842 0) p39842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h69 h74 h75 h85 h89 h101 h117 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s39842 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3561,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z967,Z5160,Z967,Z967⟩,⟨(R u34 Z1833 34),Z6110,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2672,Z6967,Z2672,Z2672⟩⟩,⟨⟨Z287,Z3767,Z287,Z287⟩,⟨(R Z1169 u21 21),Z5353,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2074 112),Z6340,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),Z7139,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z489 74),Z4249,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1425 32),Z5668,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),Z6659,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3113,Z7407,Z3113,Z3113⟩⟩,⟨⟨(R Z669 u69 69),Z4910,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1601 96),Z5869,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),Z6815,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3352,Z7601,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5217,Z999,Z999⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6158,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2777 118),Z7019,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z310,Z3828,Z310,Z310⟩,⟨(R u32 Z1212 32),Z5393,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2135 u97 97),Z6390,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2985,(R (R Z7296 u75 75) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z508 74),Z4625,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1466,Z5727,Z1466,Z1466⟩,⟨(R u101 Z2332 101),Z6722,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3155 u117 117),Z7454,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z724,Z5020,Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z5966 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2477 112),Z6868,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3399,(R Z7702 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3658,Z175,Z175⟩,⟨Z1031,Z5264,Z1031,Z1031⟩,⟨Z1997,(R Z6260 u75 75),Z1997,Z1997⟩,⟨Z2801,(R Z7067 u75 75),Z2801,Z2801⟩⟩,⟨⟨(R Z347 u69 69),Z3864,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1275 u9 9),Z5514,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2193,Z6440,Z2193,Z2193⟩,⟨(R u123 Z3034 123),(R Z7323 u75 75),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R Z588 u10 10),Z4762,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1521 32),Z5764,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),Z6747,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3234 u59 59),Z7495,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1723 34),Z6016,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6900,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3452,Z7783,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3708,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5306,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u48 Z2038 48),Z6298,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2834 u117 117),Z7092,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z375,Z3886,Z375,Z375⟩,⟨(R u74 Z1353 74),Z5583,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2248 48),Z6576,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3075 u59 59),(R Z7369 u75 75),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z634,Z4842,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5826,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),Z6789,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,Z7548,Z3319,Z3319⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5127,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1799,(R Z6058 u89 89),Z1799,Z1799⟩,⟨Z2628,Z6940,Z2628,Z2628⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5183,Z979,Z979⟩,⟨Z1852,Z6118,Z1852,Z1852⟩,⟨Z2676,(R Z6985 u89 89),Z2676,Z2676⟩⟩,⟨⟨Z293,Z3774,Z293,Z293⟩,⟨(R u85 Z1185 85),Z5360,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6357 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2936 113),Z7152,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z496 74),Z4337,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1432 32),Z5692,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2302,Z6690,Z2302,Z2302⟩,⟨Z3120,Z7414,Z3120,Z3120⟩⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨(R u96 Z1606 96),Z5879,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z6833 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3372,Z7614,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z158,Z158⟩,⟨Z1010,Z5230,Z1010,Z1010⟩,⟨(R u34 Z1937 34),Z6166,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7026,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z320,Z3832,Z320,Z320⟩,⟨(R u32 Z1219 32),Z5400,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2144 34),(R Z6406 u89 89),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2994,(R Z7303 u75 75),Z2994,Z2994⟩⟩,⟨⟨Z518,Z4685,Z518,Z518⟩,⟨Z1482,Z5736,Z1482,Z1482⟩,⟨Z2337,Z6728,Z2337,Z2337⟩,⟨Z3164,Z7468,Z3164,Z3164⟩⟩,⟨⟨Z738,Z5056,Z738,Z738⟩,⟨(R u96 Z1647 96),Z5978,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),Z6878,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,(R Z7715 u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z183,Z3675,Z183,Z183⟩,⟨Z1040,Z5269,Z1040,Z1040⟩,⟨(R u101 Z2004 101),(R Z6269 u75 75),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2810 u51 51),Z7073,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z352 u69 69),Z3870,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨(R Z2212 u59 59),(R Z6500 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 Z3041 123),(R Z7329 u75 75),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u74 Z606 74),Z4774,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),Z5770,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R Z6770 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,(R Z7513 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5072,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6020,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6921 u75 75) u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3458,Z7793,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z249,Z3724,Z249,Z249⟩,⟨(R u85 Z1126 85),Z5317,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2045 48),Z6314,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2839 u117 117),Z7100,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z380,Z4017,Z380,Z380⟩,⟨Z1371,Z5615,Z1371,Z1371⟩,⟨(R u48 Z2259 48),Z6590,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3081 123),(R Z7382 u75 75),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨(R Z641 u9 9),Z4854,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1573 32),Z5836,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R Z6795 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,Z7556,Z3324,Z3324⟩⟩,⟨⟨Z927,Z5138,Z927,Z927⟩,⟨(R Z1812 u97 97),Z6078,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2648,Z6946,Z2648,Z2648⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z5189,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1865 u98 98),Z6134,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2680,(R Z6991 u89 89),Z2680,Z2680⟩⟩,⟨⟨(R Z297 u69 69),Z3800,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1189 85),Z5368,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2110,Z6366,Z2110,Z2110⟩,⟨Z2962,Z7159,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z500 74),Z4437,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1446 96),Z5704,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,Z6706,Z2311,Z2311⟩,⟨(R Z3130 u57 57),Z7420,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4940,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1629 32),Z5943,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),Z6849,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3384,Z7620,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3642,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1018,Z5248,Z1018,Z1018⟩,⟨(R u101 Z1954 101),(R Z6236 u75 75),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7054 u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z331,Z3849,Z331,Z331⟩,⟨(R u96 Z1235 96),Z5414,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,Z6422,Z2168,Z2168⟩,⟨Z2998,(R (R Z7309 u75 75) u89 89),Z2998,Z2998⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4734,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),Z5745,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u101 Z2341 101),Z6734,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3182 u54 54),Z7475,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z742,Z5060,Z742,Z742⟩,⟨(R u96 Z1651 96),Z5994,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2485 112),Z6887,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,(R Z7722 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z187,Z3683,Z187,Z187⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5280,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z2015 101),(R Z6280 u75 75),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2820,Z7079,Z2820,Z2820⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨Z1322,Z5548,Z1322,Z1322⟩,⟨(R u123 Z2223 123),(R Z6511 u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3045 123),(R (R Z7347 u75 75) u89 89),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z618,Z4779,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5785,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R Z6776 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7519 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5091,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6037 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2604 113),(R Z6928 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,Z7822,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z261,Z3758,Z261,Z261⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5335,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u112 Z2058 112),Z6326,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2864 u54 54),Z7106,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,⟨(R Z1385 u59 59),Z5647,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2273 112),Z6630,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 Z3088 123),(R Z7392 u75 75),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z650,Z4862,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5852,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),Z6802,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,(R Z7579 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z933 u81 81),Z5144,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1817 u97 97),Z6090,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2661,Z6953,Z2661,Z2661⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5197,Z991,Z991⟩,⟨Z1869,Z6148,Z1869,Z1869⟩,⟨(R u118 Z2773 118),Z7006,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z303,Z3824,Z303,Z303⟩,⟨Z1199,Z5376,Z1199,Z1199⟩,⟨(R Z2130 u97 97),Z6378,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2973,Z7169,Z2973,Z2973⟩⟩,⟨⟨(R u74 Z504 74),Z4509,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1456 96),Z5713,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2326 101),Z6716,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3141,(R Z7438 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z714 74),Z4993,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1636 32),Z5957,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),Z6855,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3393,Z7631,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3649,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1024,Z5259,Z1024,Z1024⟩,⟨(R u118 Z1966 118),(R Z6244 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2791,(R Z7061 u75 75),Z2791,Z2791⟩⟩,⟨⟨Z343,Z3860,Z343,Z343⟩,⟨(R u96 Z1242 96),Z5467,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2181 74),Z6428,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u123 Z3030 123),(R Z7316 u75 75),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z565,Z4755,Z565,Z565⟩,⟨(R u85 Z1512 85),Z5749,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2350 48),Z6741,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3207,Z7487,Z3207,Z3207⟩⟩,⟨⟨(R Z773 u75 75),Z5064,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1655 96),Z6004,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2506 113),Z6894,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3443,Z7776,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z191,Z3701,Z191,Z191⟩,⟨Z1107,Z5298,Z1107,Z1107⟩,⟨(R u101 Z2019 101),(R Z6284 u75 75),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2830,Z7086,Z2830,Z2830⟩⟩,⟨⟨Z365,Z3879,Z365,Z365⟩,⟨Z1348,Z5563,Z1348,Z1348⟩,⟨(R u123 Z2232 123),(R Z6524 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3049 123),(R Z7363 u75 75),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨Z627,Z4803,Z627,Z627⟩,⟨(R u96 Z1549 96),Z5813,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z6782 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7535,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z5105,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6046,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z6933,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z7837,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3762,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1155,Z5339,Z1155,Z1155⟩,⟨(R u112 Z2067 112),Z6336,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2879 118),(R Z7124 u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4221,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨(R u112 Z2280 112),Z6643,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,(R Z7400 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z663,Z4902,Z663,Z663⟩,⟨(R u32 Z1581 32),Z5864,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2432 112),Z6809,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,(R Z7585 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z958 u51 51),Z5148,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 Z1821 34),Z6100,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2667,(R Z6960 u89 89),Z2667,Z2667⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3563,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z968,Z5167,Z968,Z968⟩,⟨(R u34 Z1834 34),Z6111,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2673,Z6968,Z2673,Z2673⟩⟩,⟨⟨Z288,Z3769,Z288,Z288⟩,⟨(R u85 Z1175 85),Z5355,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2076 112),Z6346,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2927 113),Z7141,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z491 74),Z4269,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1426 32),Z5669,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2292,Z6660,Z2292,Z2292⟩,⟨Z3114,Z7408,Z3114,Z3114⟩⟩,⟨⟨(R Z670 u69 69),Z4911,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1602 96),Z5870,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),Z6817,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,Z5224,Z1001,Z1001⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6159,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2778 118),Z7021,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z314,Z3829,Z314,Z314⟩,⟨(R u32 Z1215 32),Z5394,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨Z2988,(R Z7298 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z509 74),Z4633,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1473,Z5729,Z1473,Z1473⟩,⟨Z2333,Z6724,Z2333,Z2333⟩,⟨(R Z3156 u117 117),Z7455,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z735,Z5030,Z735,Z735⟩,⟨(R u96 Z1644 96),(R Z5968 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2478 112),Z6870,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3424,(R Z7704 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z176,Z3660,Z176,Z176⟩,⟨Z1035,Z5265,Z1035,Z1035⟩,⟨(R Z1999 u37 37),(R Z6265 u75 75),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2802,Z7068,Z2802,Z2802⟩⟩,⟨⟨(R Z348 u69 69),Z3866,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5516,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2200,Z6446,Z2200,Z2200⟩,⟨(R u123 Z3035 123),(R Z7325 u75 75),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z590,Z4763,Z590,Z590⟩,⟨(R u32 Z1522 32),Z5765,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),(R Z6764 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3235,Z7497,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6017,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u113 Z2550 113),(R Z6917 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,Z7784,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3710,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1122 85),Z5309,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2039 48),Z6300,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2835 u117 117),Z7094,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z377,Z3981,Z377,Z377⟩,⟨(R Z1355 u89 89),Z5586,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2249 48),Z6578,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3077 u59 59),(R Z7377 u75 75),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z638,Z4845,Z638,Z638⟩,⟨(R u96 Z1560 96),Z5827,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z6790,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,Z7551,Z3320,Z3320⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5128,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1800,Z6066,Z1800,Z1800⟩,⟨Z2645,Z6942,Z2645,Z2645⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3572,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z980,Z5184,Z980,Z980⟩,⟨Z1853,Z6120,Z1853,Z1853⟩,⟨Z2677,(R Z6986 u89 89),Z2677,Z2677⟩⟩,⟨⟨(R Z294 u69 69),Z3793,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),Z5362,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6358 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2946,Z7154,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z497 74),Z4345,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1440 96),Z5697,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,Z6691,Z2305,Z2305⟩,⟨Z3121,Z7416,Z3121,Z3121⟩⟩,⟨⟨(R Z692 u10 10),Z4927,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1607 96),(R Z5891 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R Z6835 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3375,Z7615,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z159,Z159⟩,⟨Z1014,Z5237,Z1014,Z1014⟩,⟨(R u34 Z1942 34),Z6167,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7031,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3842,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1221 32),Z5401,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),(R Z6408 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2995,(R Z7304 u75 75),Z2995,Z2995⟩⟩,⟨⟨Z519,Z4689,Z519,Z519⟩,⟨Z1485,Z5737,Z1485,Z1485⟩,⟨(R u101 Z2338 101),Z6730,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3179 u54 54),Z7470,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z739,Z5057,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5980,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),Z6880,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3430,(R Z7717 u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z184,Z3677,Z184,Z184⟩,⟨Z1041,Z5271,Z1041,Z1041⟩,⟨(R u101 Z2006 101),(R Z6270 u75 75),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2812 u51 51),Z7075,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z353,Z3872,Z353,Z353⟩,⟨Z1309,Z5537,Z1309,Z1309⟩,⟨(R Z2214 u59 59),(R Z6506 u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 Z3042 123),(R Z7331 u75 75),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u74 Z607 74),Z4775,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1532 32),Z5773,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),(R Z6772 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,(R Z7515 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5077,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6026,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2557 113),(R Z6923 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,Z7795,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z251,Z3735,Z251,Z251⟩,⟨(R u85 Z1127 85),Z5330,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2047 48),Z6316,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7101,Z2840,Z2840⟩⟩,⟨⟨Z385,Z4021,Z385,Z385⟩,⟨Z1372,Z5616,Z1372,Z1372⟩,⟨(R u48 Z2260 48),Z6592,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3082 123),(R Z7384 u75 75),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R Z643 u9 9),Z4857,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1574 32),Z5837,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z6797,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3325,Z7561,Z3325,Z3325⟩⟩,⟨⟨(R Z930 u81 81),Z5139,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1813 u97 97),Z6086,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6948 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3595,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z988 u81 81),Z5191,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1866 u98 98),Z6142,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2692 49),Z7002,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z298 u69 69),Z3820,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1190 85),Z5369,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,Z6368,Z2112,Z2112⟩,⟨Z2965,Z7160,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z501 74),Z4445,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1450 96),Z5706,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,Z6708,Z2314,Z2314⟩,⟨(R Z3131 u57 57),Z7422,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4942,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1631 32),Z5951,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2469 48),Z6850,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3385,Z7622,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3644,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1019,Z5253,Z1019,Z1019⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z6238 u75 75),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2787,(R Z7055 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z332,Z3854,Z332,Z332⟩,⟨(R u96 Z1236 96),Z5416,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2169 74),Z6424,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u123 Z3026 123),(R Z7311 u75 75),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4741,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5746,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2344,Z6735,Z2344,Z2344⟩,⟨(R Z3184 u54 54),Z7476,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z748,Z5061,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5995,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),Z6888,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3436,(R Z7727 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z188,Z3684,Z188,Z188⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5286,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z2016 101),(R Z6281 u75 75),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2821,Z7081,Z2821,Z2821⟩⟩,⟨⟨Z359,Z3876,Z359,Z359⟩,⟨(R Z1330 u10 10),Z5550,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2226,(R Z6512 u89 89),Z2226,Z2226⟩,⟨(R u123 Z3046 123),(R (R Z7349 u75 75) u89 89),(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨Z620,Z4785,Z620,Z620⟩,⟨(R u96 Z1546 96),Z5787,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R Z6778 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7521 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5097,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6038 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2605 113),(R Z6929 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,Z7827,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z262,Z3759,Z262,Z262⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5336,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u112 Z2061 112),Z6327,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,(R Z7119 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z404,Z4157,Z404,Z404⟩,⟨(R u123 Z1395 123),Z5649,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2274 112),Z6632,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3092,(R Z7394 u75 75),Z3092,Z3092⟩⟩,⟨⟨Z654,Z4866,Z654,Z654⟩,⟨(R u32 Z1578 32),Z5859,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),Z6803,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,(R Z7581 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z934 u81 81),Z5145,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z6091,Z1818,Z1818⟩,⟨Z2663,Z6955,Z2663,Z2663⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5198,Z992,Z992⟩,⟨(R Z1870 u98 98),Z6154,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u118 Z2774 118),Z7008,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z304,Z3825,Z304,Z304⟩,⟨(R u32 Z1203 32),Z5377,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2131 u97 97),Z6380,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2978,Z7171,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z505 74),Z4529,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1457 96),Z5714,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,Z6717,Z2327,Z2327⟩,⟨Z3147,(R Z7440 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z715 74),Z5001,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1638 32),Z5958,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2474 112),Z6863,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3394,(R Z7698 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z172,Z3651,Z172,Z172⟩,⟨Z1025,Z5260,Z1025,Z1025⟩,⟨(R u118 Z1970 118),(R (R Z6250 u75 75) u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2795,(R Z7062 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨(R u96 Z1244 96),Z5470,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2183 u98 98),Z6434,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u123 Z3031 123),(R Z7317 u75 75),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z573,Z4757,Z573,Z573⟩,⟨(R Z1515 u89 89),Z5751,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2351 48),Z6742,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,(R Z7490 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z774,Z5065,Z774,Z774⟩,⟨(R u96 Z1656 96),Z6006,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2508 113),Z6895,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3445,Z7778,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z192,Z3703,Z192,Z192⟩,⟨(R Z1116 u21 21),Z5303,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2028,(R Z6290 u75 75),Z2028,Z2028⟩,⟨Z2831,Z7088,Z2831,Z2831⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨(R u74 Z1349 74),Z5569,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2237 u75 75),(R Z6530 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u123 Z3050 123),(R Z7364 u75 75),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z628,Z4828,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5815,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z6784,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7536,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z905 u50 50),Z5110,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1796,Z6048,Z1796,Z1796⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6935 u89 89),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3500,Z7839,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3763,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1165,Z5345,Z1165,Z1165⟩,⟨(R u112 Z2070 112),Z6337,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2882 118),(R Z7125 u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4229,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1414 32),Z5659,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),Z6644,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3107,Z7402,Z3107,Z3107⟩⟩,⟨⟨(R Z665 u69 69),Z4903,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1582 32),Z5865,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),Z6811,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,(R Z7587 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5151,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 Z1822 34),(R Z6105 u75 75),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2669,Z6962,Z2669,Z2669⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5173,Z969,Z969⟩,⟨Z1843,Z6114,Z1843,Z1843⟩,⟨Z2674,Z6970,Z2674,Z2674⟩⟩,⟨⟨Z289,Z3771,Z289,Z289⟩,⟨(R u85 Z1177 85),Z5357,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7142,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R u74 Z492 74),Z4289,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1430 32),Z5671,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,⟨Z3115,Z7410,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4915,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5871,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2458 48),(R Z6830 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3359,Z7604,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3632,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1002,Z5225,Z1002,Z1002⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6160,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2779 118),Z7023,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨(R u32 Z1216 32),Z5395,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u34 Z2138 34),Z6398,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2989,(R Z7300 u75 75),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z510 74),Z4645,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1476,Z5733,Z1476,Z1476⟩,⟨(R u101 Z2335 101),Z6725,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3157 u117 117),Z7458,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z736,Z5053,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5970,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2479 112),Z6871,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3425,(R Z7712 u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z177,Z3672,Z177,Z177⟩,⟨Z1036,Z5266,Z1036,Z1036⟩,⟨(R Z2001 u37 37),(R Z6266 u75 75),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2803,Z7069,Z2803,Z2803⟩⟩,⟨⟨(R Z349 u69 69),Z3868,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5519,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2202,Z6448,Z2202,Z2202⟩,⟨(R u123 Z3037 123),(R Z7326 u75 75),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R Z591 u10 10),Z4768,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1523 32),Z5766,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),(R Z6765 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3236 u59 59),Z7498,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6018,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u113 Z2552 113),(R Z6918 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z7786,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3716,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u85 Z1124 85),Z5311,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2041 48),(R Z6306 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2836 u117 117),(R Z7096 u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z378,Z3985,Z378,Z378⟩,⟨Z1360,Z5597,Z1360,Z1360⟩,⟨(R u48 Z2254 48),Z6580,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,(R Z7379 u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z639 u9 9),Z4848,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5832,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z6792,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3321,Z7553,Z3321,Z3321⟩⟩,⟨⟨Z920,Z5133,Z920,Z920⟩,⟨Z1808,Z6074,Z1808,Z1808⟩,⟨Z2646,Z6943,Z2646,Z2646⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u81 81),Z5185,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1854,(R Z6126 u89 89),Z1854,Z1854⟩,⟨Z2678,(R Z6988 u89 89),Z2678,Z2678⟩⟩,⟨⟨(R Z295 u69 69),Z3794,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1187 85),Z5363,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6359 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2958,Z7155,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z498 74),Z4389,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1444 96),Z5702,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2307,Z6692,Z2307,Z2307⟩,⟨Z3125,Z7417,Z3125,Z3125⟩⟩,⟨⟨(R Z694 u10 10),Z4931,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1627 32),Z5930,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2465 48),(R Z6836 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3378,Z7617,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨Z1015,Z5242,Z1015,Z1015⟩,⟨(R (R Z1948 u37 37) u54 54),Z6168,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7035,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3847,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1229 96),Z5408,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,Z6414,Z2165,Z2165⟩,⟨Z2996,(R Z7306 u75 75),Z2996,Z2996⟩⟩,⟨⟨Z522,Z4717,Z522,Z522⟩,⟨(R Z1487 u21 21),Z5743,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u101 Z2339 101),(R Z6732 u75 75),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3180 u54 54),Z7471,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z740,Z5058,Z740,Z740⟩,⟨(R u96 Z1649 96),(R Z5986 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),Z6882,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3432,(R Z7719 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z185,Z3679,Z185,Z185⟩,⟨(R u85 Z1070 85),Z5272,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z2007 101),(R Z6272 u75 75),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2813 u51 51),Z7076,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨Z1312,Z5543,Z1312,Z1312⟩,⟨Z2217,(R Z6508 u89 89),Z2217,Z2217⟩,⟨(R u123 Z3043 123),(R (R Z7344 u75 75) u89 89),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z611,Z4776,Z611,Z611⟩,⟨(R u32 Z1533 32),Z5778,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R Z6773 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7516 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5078,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z6925 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,Z7819,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z256,Z3741,Z256,Z256⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5332,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2048 48),Z6322,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2846,Z7103,Z2846,Z2846⟩⟩,⟨⟨Z386,Z4025,Z386,Z386⟩,⟨Z1374,Z5624,Z1374,Z1374⟩,⟨(R u48 Z2261 48),Z6598,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 Z3086 123),(R Z7385 u75 75),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R Z644 u9 9),Z4858,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5847,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z6799,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,Z7563,Z3326,Z3326⟩⟩,⟨⟨(R Z931 u81 81),Z5140,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1814 u97 97),Z6088,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6950,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5192,Z989,Z989⟩,⟨(R Z1867 u98 98),Z6144,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u118 Z2771 118),Z7003,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,⟨Z1191,Z5370,Z1191,Z1191⟩,⟨Z2116,Z6374,Z2116,Z2116⟩,⟨(R (R Z2970 u50 50) u57 57),Z7162,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4477,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1451 96),Z5707,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2317 u37 37),Z6713,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3132,(R Z7435 u89 89),Z3132,Z3132⟩⟩,⟨⟨(R u74 Z704 74),Z4969,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1632 32),Z5954,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z6852,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3388,Z7627,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3645,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1021,Z5257,Z1021,Z1021⟩,⟨(R u101 Z1959 101),(R Z6240 u75 75),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2789,(R (R Z7057 u75 75) u89 89),Z2789,Z2789⟩⟩,⟨⟨Z333,Z3858,Z333,Z333⟩,⟨(R u96 Z1238 96),Z5417,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2172 74),Z6426,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u123 Z3028 123),(R Z7313 u75 75),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4745,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1506 85),Z5747,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2348,(R Z6737 u89 89),Z2348,Z2348⟩,⟨(R u118 Z3189 118),Z7478,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z749,Z5062,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5996,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2501 49),(R Z6890 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3437,(R Z7729 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z189,Z3697,Z189,Z189⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5287,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z2017 101),(R Z6282 u75 75),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2822,Z7082,Z2822,Z2822⟩⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,⟨(R Z1333 u10 10),Z5560,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u123 Z2227 123),(R Z6520 u89 89),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3047 123),(R (R Z7350 u75 75) u89 89),(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨Z621,Z4787,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5788,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),Z6779,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7532,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5100,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6042,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6931 u75 75),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3495,Z7829,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z263,Z3760,Z263,Z263⟩,⟨(R u118 Z1140 118),Z5337,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2064 112),Z6328,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2866 u54 54),(R Z7121 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z405,Z4197,Z405,Z405⟩,⟨(R u123 Z1404 123),Z5651,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2275 112),Z6638,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3094,(R Z7396 u75 75),Z3094,Z3094⟩⟩,⟨⟨Z657,Z4867,Z657,Z657⟩,⟨(R u32 Z1579 32),Z5861,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2430 112),Z6805,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,(R Z7582 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z936,Z5146,Z936,Z936⟩,⟨(R u34 Z1819 34),Z6092,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2664,Z6956,Z2664,Z2664⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨(R u101 Z1899 101),Z6156,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 Z2775 118),Z7016,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z308,Z3826,Z308,Z308⟩,⟨(R u32 Z1209 32),Z5378,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2133 u97 97),Z6386,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2979,(R Z7293 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R u74 Z506 74),Z4589,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1458 96),Z5720,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z2329 101),Z6718,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3152 u117 117),(R Z7441 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z716 74),Z5007,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1640 32),Z5959,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2475 112),Z6865,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3395,(R Z7699 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z173,Z3654,Z173,Z173⟩,⟨Z1029,Z5262,Z1029,Z1029⟩,⟨Z1977,(R (R Z6252 u75 75) u89 89),Z1977,Z1977⟩,⟨Z2796,(R Z7064 u75 75),Z2796,Z2796⟩⟩,⟨⟨Z345,Z3862,Z345,Z345⟩,⟨(R u96 Z1247 96),Z5505,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨(R u123 Z3032 123),(R Z7319 u75 75),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z586 u10 10),Z4758,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1519,Z5752,Z1519,Z1519⟩,⟨(R u48 Z2352 48),Z6744,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3225,Z7492,Z3225,Z3225⟩⟩,⟨⟨(R Z775 u75 75),Z5066,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1657 96),Z6008,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2512 113),Z6897,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3446,Z7779,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z193,Z3704,Z193,Z193⟩,⟨(R (R Z1117 u21 21) u54 54),Z5304,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u48 Z2032 48),(R Z6292 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2832,Z7089,Z2832,Z2832⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨(R u74 Z1350 74),Z5570,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2243 48),(R Z6532 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3051 123),(R Z7366 u75 75),(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨Z632,Z4839,Z632,Z632⟩,⟨(R u96 Z1557 96),Z5816,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,Z6786,Z2401,Z2401⟩,⟨Z3317,Z7538,Z3317,Z3317⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5116,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1797,Z6050,Z1797,Z1797⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6937,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3501,Z7841,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3764,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1166,Z5348,Z1166,Z1166⟩,⟨(R u112 Z2071 112),Z6338,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R Z7127 u89 89),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z486 74),Z4233,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1419 32),Z5662,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),Z6650,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z7404,Z3108,Z3108⟩⟩,⟨⟨(R Z666 u69 69),Z4904,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1599 96),Z5867,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),Z6812,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3341,Z7598,Z3341,Z3341⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5152,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1828,(R Z6106 u75 75),Z1828,Z1828⟩,⟨Z2670,Z6964,Z2670,Z2670⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z5178,Z972,Z972⟩,⟨Z1850,Z6116,Z1850,Z1850⟩,⟨Z2675,(R Z6983 u89 89),Z2675,Z2675⟩⟩,⟨⟨Z290,Z3773,Z290,Z290⟩,⟨(R u85 Z1178 85),Z5359,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2084,Z6352,Z2084,Z2084⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7144,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u74 Z495 74),Z4301,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1431 32),Z5683,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2301,Z6672,Z2301,Z2301⟩,⟨Z3119,(R Z7412 u89 89),Z3119,Z3119⟩⟩,⟨⟨Z679,Z4916,Z679,Z679⟩,⟨(R u96 Z1605 96),Z5872,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2459 48),(R Z6832 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3361,Z7612,Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1005,Z5229,Z1005,Z1005⟩,⟨Z1924,Z6165,Z1924,Z1924⟩,⟨(R u118 Z2780 118),Z7024,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z316,Z3831,Z316,Z316⟩,⟨(R u32 Z1218 32),Z5399,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2141 34),Z6400,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2993,(R Z7301 u75 75),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z511 74),Z4677,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1478,Z5735,Z1478,Z1478⟩,⟨(R u101 Z2336 101),Z6727,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3158,Z7460,Z3158,Z3158⟩⟩,⟨⟨Z737,Z5055,Z737,Z737⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),Z6873,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3427,(R Z7714 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z180,Z3674,Z180,Z180⟩,⟨Z1037,Z5267,Z1037,Z1037⟩,⟨Z2002,(R Z6268 u75 75),Z2002,Z2002⟩,⟨Z2807,(R Z7071 u89 89),Z2807,Z2807⟩⟩,⟨⟨(R Z350 u69 69),Z3869,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5520,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2204,(R Z6498 u89 89),Z2204,Z2204⟩,⟨(R u123 Z3038 123),(R Z7328 u75 75),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R u74 Z605 74),Z4773,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1530 32),Z5767,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2363 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u123 Z3248 123),Z7500,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5071,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6019,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6919 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3456,Z7791,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5312,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u48 Z2044 48),(R Z6308 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2837 u117 117),Z7098,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z379,Z3993,Z379,Z379⟩,⟨Z1362,Z5603,Z1362,Z1362⟩,⟨(R u48 Z2255 48),Z6588,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3080 123),(R Z7380 u75 75),(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R Z640 u9 9),Z4849,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1572,Z5834,Z1572,Z1572⟩,⟨(R u48 Z2406 48),Z6793,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩,⟨⟨Z922,Z5137,Z922,Z922⟩,⟨Z1809,Z6076,Z1809,Z1809⟩,⟨Z2647,Z6945,Z2647,Z2647⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3589,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z985 u81 81),Z5186,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1864,(R Z6128 u89 89),Z1864,Z1864⟩,⟨Z2679,(R Z6989 u89 89),Z2679,Z2679⟩⟩,⟨⟨(R Z296 u69 69),Z3799,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1188 85),Z5365,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6360 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z7157,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z499 74),Z4397,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1445 96),Z5703,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2308,Z6700,Z2308,Z2308⟩,⟨(R Z3128 u57 57),Z7419,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4932,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1628 32),Z5942,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R Z6838 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3382,Z7619,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨Z1017,Z5247,Z1017,Z1017⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z6234 u75 75),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7053 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3848,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1232 96),Z5413,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2166 74),Z6416,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2997,(R Z7307 u75 75),Z2997,Z2997⟩⟩,⟨⟨Z531,Z4733,Z531,Z531⟩,⟨(R Z1490 u21 21),Z5744,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2340,Z6733,Z2340,Z2340⟩,⟨Z3181,Z7473,Z3181,Z3181⟩⟩,⟨⟨Z741,Z5059,Z741,Z741⟩,⟨(R u96 Z1650 96),(R Z5988 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2484 112),(R Z6885 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,(R Z7720 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z186,Z3680,Z186,Z186⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5276,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z2014 101),(R Z6278 u75 75),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2819,Z7078,Z2819,Z2819⟩⟩,⟨⟨Z356,Z3874,Z356,Z356⟩,⟨Z1316,Z5547,Z1316,Z1316⟩,⟨(R u123 Z2218 123),(R Z6510 u89 89),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3044 123),(R (R Z7346 u75 75) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z616 u75 75),Z4778,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1534 32),Z5784,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),(R Z6775 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7518 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5083,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z6032,Z1770,Z1770⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6926 u75 75),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3488,Z7820,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z257,Z3756,Z257,Z257⟩,⟨(R u85 Z1129 85),Z5333,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2050 48),Z6324,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2847,Z7104,Z2847,Z2847⟩⟩,⟨⟨Z400,Z4037,Z400,Z400⟩,⟨Z1381,Z5633,Z1381,Z1381⟩,⟨(R u112 Z2269 112),Z6600,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 Z3087 123),(R Z7387 u75 75),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z648,Z4859,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),Z6800,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3327,Z7565,Z3327,Z3327⟩⟩,⟨⟨(R Z932 u81 81),Z5143,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1815 u97 97),Z6089,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2659,Z6952,Z2659,Z2659⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3614,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z990,Z5196,Z990,Z990⟩,⟨(R Z1868 u98 98),Z6146,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u118 Z2772 118),Z7005,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨Z1193,Z5374,Z1193,Z1193⟩,⟨Z2122,Z6376,Z2122,Z2122⟩,⟨(R (R Z2971 u50 50) u57 57),Z7167,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4481,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1452 96),Z5712,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2319 u37 37),(R Z6715 u75 75),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3138,(R Z7437 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z705,Z4992,Z705,Z705⟩,⟨(R u32 Z1633 32),Z5956,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),Z6853,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3392,Z7629,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3647,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z6242 u75 75),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2790,(R Z7059 u75 75),Z2790,Z2790⟩⟩,⟨⟨Z336,Z3859,Z336,Z336⟩,⟨(R u96 Z1241 96),Z5459,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2178 74),Z6427,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u123 Z3029 123),(R Z7314 u75 75),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4751,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5748,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2349 48),Z6739,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3202 118),Z7483,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z772 u75 75),Z5063,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1654 96),Z6002,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6892,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3439,(R Z7731 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z190,Z3699,Z190,Z190⟩,⟨Z1095,Z5293,Z1095,Z1095⟩,⟨(R u101 Z2018 101),(R Z6283 u75 75),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2823,(R Z7084 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z363,Z3878,Z363,Z363⟩,⟨(R u74 Z1347 74),Z5562,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u123 Z2229 123),(R Z6522 u89 89),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3048 123),(R (R Z7352 u75 75) u89 89),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨Z622,Z4789,Z622,Z622⟩,⟨(R u96 Z1548 96),Z5801,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),Z6780,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7533,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z5104,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6044,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z6932,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,Z7831,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z267,Z3761,Z267,Z267⟩,⟨Z1148,Z5338,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6334,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2867 118),(R Z7122 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4217,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5652,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2279 112),Z6640,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3104,Z7398,Z3104,Z3104⟩⟩,⟨⟨Z660,Z4900,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5862,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z6807 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,(R Z7584 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z941,Z5147,Z941,Z941⟩,⟨(R u34 Z1820 34),Z6098,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2666,Z6958,Z2666,Z2666⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z5211,Z997,Z997⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6157,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u118 Z2776 118),Z7018,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z309,Z3827,Z309,Z309⟩,⟨(R u32 Z1210 32),Z5381,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u97 97),Z6388,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2984,(R Z7294 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z507 74),Z4617,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1463,Z5726,Z1463,Z1463⟩,⟨(R u101 Z2330 101),(R Z6720 u89 89),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3153 u117 117),(R Z7443 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z721,Z5015,Z721,Z721⟩,⟨(R u32 Z1642 32),Z5960,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),Z6866,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3397,(R Z7701 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3656,Z174,Z174⟩,⟨Z1030,Z5263,Z1030,Z1030⟩,⟨Z1996,(R Z6258 u75 75),Z1996,Z1996⟩,⟨Z2797,(R Z7065 u75 75),Z2797,Z2797⟩⟩,⟨⟨Z346,Z3863,Z346,Z346⟩,⟨Z1255,Z5508,Z1255,Z1255⟩,⟨Z2191,Z6438,Z2191,Z2191⟩,⟨(R u123 Z3033 123),(R (R Z7321 u75 75) u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R Z587 u10 10),Z4760,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1520 32),Z5760,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),Z6745,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3226,Z7494,Z3226,Z3226⟩⟩,⟨⟨Z777,Z5067,Z777,Z777⟩,⟨(R u96 Z1658 96),Z6014,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6898,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3447,Z7781,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5305,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u48 Z2035 48),Z6294,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2833,Z7091,Z2833,Z2833⟩⟩,⟨⟨Z374,Z3885,Z374,Z374⟩,⟨(R u74 Z1352 74),Z5581,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2247 48),Z6574,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R Z7367 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z633,Z4840,Z633,Z633⟩,⟨(R u96 Z1558 96),Z5824,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z6787,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3318,Z7546,Z3318,Z3318⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5122,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1798,Z6052,Z1798,Z1798⟩,⟨(R u113 Z2617 113),Z6939,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3503,Z7850,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3765,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨Z1167,Z5350,Z1167,Z1167⟩,⟨(R u112 Z2073 112),Z6339,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7138,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u74 Z488 74),Z4245,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1420 32),Z5666,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),Z6652,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7405,Z3109,Z3109⟩⟩,⟨⟨(R Z668 u69 69),Z4909,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z5868,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z6814,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5156,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u34 Z1830 34),(R Z6108 u75 75),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,Z3560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39842 ok39842)
