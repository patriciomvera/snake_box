import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31094 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 927848737299611694) (lf 2113540) (lf 2113540)) (node (lf 3288670225) (lf 74769341120520) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 137447141638164) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 130849266565158) (lf 3375389) (lf 3375389))) (node (node (lf 43433863667727) (lf 963882481382768716) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 76970377658380) (lf 12416622745) (lf 12416622745)) (node (lf 2089167) (lf 8781541974282720559126) (lf 2089167) (lf 2089167)) (node (lf 3457357) (lf 945866977925742642) (lf 3457357) (lf 3457357))) (node (node (lf 84628054252200188107210760) (lf 7600761203478323494936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 1071934784022020110) (lf 17114325167) (lf 17114325167)) (node (lf 16846332147) (lf 1071941381092048922) (lf 16846332147) (lf 16846332147)) (node (lf 3473791) (lf 9224480033421971603530) (lf 3473791) (lf 3473791))) (node (node (lf 2751766533) (lf 8657600532) (lf 2751766533) (lf 2751766533)) (node (lf 100344827939109294114897932) (lf 1071939182068416532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 114852675792889672658419772) (lf 1071965570347876388) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963859940924637212))) (node (node (node (lf 4630814725) (lf 954870335466537012) (lf 4630814725) (lf 4630814725)) (node (lf 168229171789875) (lf 74774038757384) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401685) (lf 82466190950422) (lf 5973401685) (lf 5973401685)) (node (lf 3424553) (lf 135247849472042) (lf 3424553) (lf 3424553))) (node (node (lf 82209907356971112272592904) (lf 1080980471888609364) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665770) (lf 1098955282677530636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 958533) (lf 1125982378402873366) (lf 958533) (lf 958533)) (node (lf 3490139) (lf 1108019656671526962) (lf 3490139) (lf 3490139))) (node (node (lf 102815008792731) (lf 7896017195049270280216) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222612656) (lf 909805195020812302) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135043461982863572) (lf 1125984577426128922) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 927831143100301328)) (node (node (lf 31338833174537) (lf 134148203511841) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 115454224138260) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114816759) (lf 134148204101668) (lf 17114816759) (lf 17114816759)) (lf 900827138461597726))) (node (node (node (lf 92919001325701) (lf 927848737836482614) (lf 92919001325701) (lf 92919001325701)) (node (lf 1499191) (lf 945830694041976840) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 82470620151830) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326259) (lf 111057922768938) (lf 3326259) (lf 3326259))) (node (node (lf 46731190542357) (lf 1135026963804553306) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 5682272792713718054926) (lf 8389107765) (lf 8389107765)) (node (lf 7584194605) (lf 1098962979258662938) (lf 7584194605) (lf 7584194605)) (node (lf 3408241) (lf 1098993765584617540) (lf 3408241) (lf 3408241))) (node (node (lf 85837127663781805736280084) (lf 7379481342685233922078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179225630408775) (lf 909805195021025294) (lf 179225630408775) (lf 179225630408775)) (node (lf 1117028513516011702) (lf 135247849373732) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 878297595049787416)) (node (node (lf 59926403964941) (lf 639585916427550728) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 108856349114388) (lf 5436416017) (lf 5436416017)) (node (lf 3260675) (lf 4563812390) (lf 3260675) (lf 3260675)) (lf 819747502097350696))) (node (node (node (lf 9887652997286160605188) (lf 981886984287633466) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1515577) (lf 76970377510924) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 891795194289471510) (lf 6241869901) (lf 6241869901)) (node (lf 3162439) (lf 1126035154961088554) (lf 3162439) (lf 3162439))) (node (node (lf 1252047979033116695) (lf 5829873768000938803216) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341791) (lf 7305604285601620901902) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735727) (lf 945840589646413850) (lf 140203907735727) (lf 140203907735727)) (node (lf 3187075) (lf 9076743949046417866822) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 8043708253324154880046) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 9224317870850037137422) (lf 1663051) (lf 1663051)) (node (lf 13946306041455445753914) (lf 7248166948) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 1116982327987077144)) (node (node (lf 61026049777679) (lf 1098953083653881864) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 7248314388) (lf 46734814781461) (lf 46734814781461)) (node (lf 3457297) (lf 945864778902454310) (lf 3457297) (lf 3457297)) (lf 878301994438541356)))) (node (node (node (node (lf 1597587) (lf 963877534318641198) (lf 1597587) (lf 1597587)) (node (lf 11879702697) (lf 891787497707962376) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713690646) (lf 693636808537489430) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3408159) (lf 1099009158747635750) (lf 3408159) (lf 3408159))) (node (node (lf 113810124972175) (lf 954876381639639118) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 891789696731267084) (lf 16711622809) (lf 16711622809)) (node (lf 761889) (lf 909809595349286934) (lf 761889) (lf 761889)) (node (lf 3457359) (lf 1107996566926999602) (lf 3457359) (lf 3457359))) (node (node (lf 12349284502) (lf 9371648634557661675544) (lf 12349284502) (lf 12349284502)) (node (lf 516129) (lf 78068681326606) (lf 516129) (lf 516129)) (node (lf 16846315731) (lf 7453376403172240179226) (lf 16846315731) (lf 16846315731)) (node (lf 878285499884830736) (lf 9076870056433054236754) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 3557072901) (lf 1107967980363235350) (lf 3557072901) (lf 3557072901)) (node (lf 1679500) (lf 84665214124052) (lf 1679500) (lf 1679500)) (node (lf 139105067245757) (lf 945866977925742628) (lf 139105067245757) (lf 139105067245757)) (lf 1134996726765027356))) (node (node (node (lf 22541129293829) (lf 981891933230809140) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339638579221) (lf 1125974681820905480) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 909809593067274262) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 7248314410) (lf 3244331) (lf 3244331))) (node (node (lf 79724190736521) (lf 1135023667417153620) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610971) (lf 9076707888363561631756) (lf 138001528610971) (lf 138001528610971)) (node (lf 16712081577) (lf 9076897045045469675542) (lf 16712081577) (lf 16712081577)) (node (lf 3408225) (lf 108858899480644) (lf 3408225) (lf 3408225))) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 1107963581577904142) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023543) (lf 9076897047244492931098) (lf 2023543) (lf 2023543)) (lf 981874338628845584)) (node (node (lf 11879653513) (lf 137447141048353) (lf 11879653513) (lf 11879653513)) (node (lf 16040714439) (lf 135247849357332) (lf 16040714439) (lf 16040714439)) (node (lf 17114783983) (lf 1108016358136594468) (lf 17114783983) (lf 17114783983)) (lf 954870333990141982))) (node (node (node (lf 110512261243017) (lf 963877534855512118) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239992635415) (lf 1125974681821151240) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569931) (lf 1125982378402299926) (lf 14698569931) (lf 14698569931)) (node (lf 3391803) (lf 1126010965704917034) (lf 3391803) (lf 3391803))) (node (node (lf 46731190509573) (lf 1144046257687216240) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107381) (lf 675618012786769934) (lf 12685107381) (lf 12685107381)) (node (lf 7315497005) (lf 84666959052826) (lf 7315497005) (lf 7315497005)) (node (lf 3506545) (lf 134148204101700) (lf 3506545) (lf 3506545))) (node (node (lf 10537353356) (lf 6862999530218191224862) (lf 10537353356) (lf 10537353356)) (node (lf 963883583378350274) (lf 1107963581578117134) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 113643749955258445950812216) (lf 108856349114404) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878304192119652376)) (node (node (lf 12617908397) (lf 7305550239107557474312) (lf 12617908397) (lf 12617908397)) (node (lf 185823237144659) (lf 134148203560980) (lf 185823237144659) (lf 185823237144659)) (node (lf 3350935) (lf 7248166950) (lf 3350935) (lf 3350935)) (lf 918826693899681832))) (node (node (node (lf 95118293082253) (lf 1135009371618508858) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 693631312992616460) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 1071939182068645910) (lf 8389369941) (lf 8389369941)) (node (lf 3293511) (lf 7248314418) (lf 3293511) (lf 3293511))) (node (node (lf 118208171548823) (lf 6641539514444890226704) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 8781343811501069385742) (lf 8523341879) (lf 8523341879)) (node (lf 1144046262788374734) (lf 1125984577425588250) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3309947) (lf 1126008766681940038) (lf 3309947) (lf 3309947))) (node (node (lf 10671546511) (lf 8855355991966666555450) (lf 10671546511) (lf 10671546511)) (node (lf 181425459019851) (lf 9076870019049658892302) (lf 181425459019851) (lf 181425459019851)) (node (lf 140204713140443) (lf 137447141163044) (lf 140204713140443) (lf 140204713140443)) (lf 734173611149213724)) (node (node (lf 104465417232526) (lf 675614713715015688) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135043605) (lf 137447141310484) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326229) (lf 1107994367903711270) (lf 3326229) (lf 3326229)) (lf 927836092177694764)))) (node (node (node (node (lf 1409359877) (lf 1135002774548742190) (lf 1409359877) (lf 1409359877)) (node (lf 11879686289) (lf 1098953083654012936) (lf 11879686289) (lf 11879686289)) (node (lf 135804116164807) (lf 7305604289999667413014) (lf 135804116164807) (lf 135804116164807)) (node (lf 3522847) (lf 1126034055449444390) (lf 3522847) (lf 3522847))) (node (node (lf 113260302041231) (lf 1080977171206242382) (lf 113260302041231) (lf 113260302041231)) (node (lf 33539064487963) (lf 76973062111244) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925315) (lf 9224281846451064619030) (lf 1925315) (lf 1925315)) (node (lf 3293523) (lf 1108000964973576242) (lf 3293523) (lf 3293523))) (node (node (lf 32437673631771) (lf 6641539518842936737816) (lf 32437673631771) (lf 32437673631771)) (node (lf 401441) (lf 945833992576614414) (lf 401441) (lf 401441)) (node (lf 66528305913909) (lf 909811794372542490) (lf 66528305913909) (lf 66528305913909)) (node (lf 756694357259911184) (lf 1126034055449444460) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 161631296618535) (lf 4563697697) (lf 161631296618535) (lf 161631296618535)) (node (lf 61028197556295) (lf 1071941381091704852) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980541628) (lf 1107996566926999588) (lf 16980541628) (lf 16980541628)) (lf 878296495940796446))) (node (node (node (lf 40133852274697) (lf 1135006073083625524) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140480991253) (lf 1098953083654062088) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1098960780235407382) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 137447141310506) (lf 3391789) (lf 3391789))) (node (node (lf 96766755192972) (lf 981902379597906006) (lf 96766755192972) (lf 96766755192972)) (node (lf 137451705688218) (lf 1125976880844734476) (lf 137451705688218) (lf 137451705688218)) (node (lf 16644964520) (lf 84665214205978) (lf 16644964520) (lf 16644964520)) (node (lf 3539297) (lf 945866977925742660) (lf 3539297) (lf 3539297))) (node (node (lf 981871590655615122) (lf 9298113862040845713436) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734143692805) (lf 909805195020877838) (lf 46734143692805) (lf 46734143692805)) (node (lf 69826975031351) (lf 3355754532) (lf 69826975031351) (lf 69826975031351)) (lf 878287699444989976)) (node (node (lf 163830319906859) (lf 7248101409) (lf 163830319906859) (lf 163830319906859)) (node (lf 1071970524325265550) (lf 111055640772628) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1056895) (lf 1126035154961088548) (lf 1056895) (lf 1056895)) (lf 981891931754414110))) (node (node (node (lf 900812294652502148) (lf 1116992774085738550) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93696104730989123407855638) (lf 639588115316588556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698504347) (lf 909809593067323414) (lf 14698504347) (lf 14698504347)) (node (lf 3408193) (lf 1108000964973576234) (lf 3408193) (lf 3408193))) (node (node (lf 10182981059645553156100) (lf 5756068777307456864272) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685058221) (lf 8781325797102559870990) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574767) (lf 1071941381091803162) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277175) (lf 1108016358136594500) (lf 3277175) (lf 3277175))) (node (node (lf 1302559) (lf 8043591150937750011934) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 9076689875064563744782) (lf 1646665) (lf 1646665)) (node (lf 16712130745) (lf 130849266024484) (lf 16712130745) (lf 16712130745)) (lf 927831143637172248)) (node (node (lf 1433647) (lf 9002650693891923230728) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 108856349179924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3178761) (lf 137447141163046) (lf 3178761) (lf 3178761)) (lf 981877088682983464))) (node (node (node (lf 774704907479523460) (lf 927851485340483656) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825541145) (lf 76970377641996) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 909809593067536406) (lf 8389369885) (lf 8389369885)) (node (lf 3457353) (lf 137447141310514) (lf 3457353) (lf 3457353))) (node (node (lf 118209782210711) (lf 8043492064049366286352) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325111) (lf 78067876003854) (lf 12819325111) (lf 12819325111)) (node (lf 1144045712696787118) (lf 945840589646479386) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3416479) (lf 9224480031222948347974) (lf 3416479) (lf 3416479))) (node (node (lf 270365) (lf 76968230133772) (lf 270365) (lf 270365)) (node (lf 1053962173263995074) (lf 82465788182548) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9372081034555501134042) (lf 7248314404) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 783715955829489692)) (node (node (lf 1450033) (lf 7453160220494521352200) (lf 1450033) (lf 1450033)) (node (lf 1745106) (lf 1098987168514752532) (lf 1745106) (lf 1745106)) (node (lf 3326231) (lf 1098989367538040870) (lf 3326231) (lf 3326231)) (lf 1116987276527599660)))) (node (node (node (node (lf 2483134469) (lf 900818892459933748) (lf 2483134469) (lf 2483134469)) (node (lf 16174686353) (lf 74770146443272) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 8781343815899115896854) (lf 14430036119) (lf 14430036119)) (node (lf 3260711) (lf 111055640870954) (lf 3260711) (lf 3260711))) (node (node (lf 9346855575561) (lf 963886879429279828) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 909804095509397516) (lf 32439015923739) (lf 32439015923739)) (node (lf 133056612024482) (lf 9076743922658138800150) (lf 133056612024482) (lf 133056612024482)) (node (lf 3424599) (lf 135247849947186) (lf 3424599) (lf 3424599))) (node (node (lf 1270064574955225115) (lf 7895918115857467949080) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564849) (lf 1107963581577871374) (lf 1564849) (lf 1564849)) (node (lf 139104933028053) (lf 9076743924857162055706) (lf 139104933028053) (lf 139104933028053)) (node (lf 819744752043212816) (lf 9224480056511715786868) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 26940786663461) (lf 111059332055076) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920481182758551566) (lf 3355738132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 14093889002893577470014) (lf 1098993765584617508) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 819744752982736926))) (node (node (node (lf 9740205143287027277828) (lf 837769597188259894) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12617973941) (lf 1107960283043086344) (lf 12617973941) (lf 12617973941)) (node (lf 51133398212635) (lf 82467935797270) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195187) (lf 1098987168514752554) (lf 3195187) (lf 3195187))) (node (node (lf 14161207443) (lf 1117010368419266646) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 78069889138702) (lf 4094124061) (lf 4094124061)) (node (lf 16040943819) (lf 909811792090529818) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 1107996566926999620) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 7600815249972386922526) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704818693) (lf 1098956382189010958) (lf 5704818693) (lf 5704818693)) (node (lf 140204444672183) (lf 115454224154660) (lf 140204444672183) (lf 140204444672183)) (lf 878294296514854936)) (node (node (lf 26941055131685) (lf 111057922768929) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465169) (lf 134148203528212) (lf 5436465169) (lf 5436465169)) (node (lf 3162371) (lf 7248101414) (lf 3162371) (lf 3162371)) (lf 1144003926154002462))) (node (node (node (lf 42333143965709) (lf 927843788759089210) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465954168982) (lf 639588120148426764) (lf 104465954168982) (lf 104465954168982)) (node (lf 138003407855771) (lf 1098960780235456534) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522881) (lf 135247849947178) (lf 3522881) (lf 3522881))) (node (node (lf 47832447000599) (lf 6420151563962208682000) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 693632410490978318) (lf 16980091053) (lf 16980091053)) (node (lf 1648379043718479918) (lf 84665751126042) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3449251) (lf 1126035154961088580) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850933027127318) (lf 6862999537914772619308) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12101460473106039095304) (lf 9076707889463073259534) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69827377979483) (lf 4563812388) (lf 69827377979483) (lf 69827377979483)) (lf 963877532842246168)) (node (node (lf 25841409253391) (lf 74770146295816) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 135247849472020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3244303) (lf 130849266237478) (lf 3244303) (lf 3244303)) (lf 783720904101576748))) (node (node (node (lf 1171471) (lf 1135017068199903304) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 76973061996556) (lf 12416639145) (lf 12416639145)) (node (lf 1794207) (lf 1098960780235669526) (lf 1794207) (lf 1794207)) (node (lf 3260747) (lf 1071965570347876402) (lf 3260747) (lf 3260747))) (node (node (lf 963870386419851410) (lf 6420169582758764707864) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 891790796242845710) (lf 12819292335) (lf 12819292335)) (node (lf 13577380161132188794928) (lf 891797393312874522) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3359103) (lf 1126010965705195594) (lf 3359103) (lf 3359103))) (node (node (lf 24741763391493) (lf 1071933684510367756) (lf 24741763391493) (lf 24741763391493)) (node (lf 59928551710789) (lf 82467935666196) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298289549712696230074) (lf 137447141310500) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 900809546141335580)) (node (node (lf 7583703087) (lf 9224047651573859532808) (lf 7583703087) (lf 7583703087)) (node (lf 1999061) (lf 1071972167417741332) (lf 1999061) (lf 1999061)) (node (lf 3522841) (lf 1071972167417741350) (lf 3522841) (lf 3522841)) (lf 819750800632234030))))) (node (node (node (node (node (lf 1204357) (lf 954858789453594670) (lf 1204357) (lf 1204357)) (node (lf 7583703081) (lf 74769609555976) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 1099009158747635732) (lf 65426781003799) (lf 65426781003799)) (node (lf 3391773) (lf 134148204101670) (lf 3391773) (lf 3391773))) (node (node (lf 1216014783430656015) (lf 1080976071694614604) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622837) (lf 1071933684510408716) (lf 16711622837) (lf 16711622837)) (node (lf 1695903) (lf 9002902903167637831702) (lf 1695903) (lf 1695903)) (node (lf 3490125) (lf 111057922768946) (lf 3490125) (lf 3490125))) (node (node (lf 84628054252200188107194376) (lf 7895909108658213191704) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325151) (lf 1098956382188896270) (lf 17114325151) (lf 17114325151)) (node (lf 16443662547) (lf 1098962979258925082) (lf 16443662547) (lf 16443662547)) (node (lf 3506559) (lf 1071972167417954386) (lf 3506559) (lf 3506559))) (node (node (lf 29140078338053) (lf 82465788272662) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679562) (lf 1098960780235292692) (lf 1679562) (lf 1679562)) (node (lf 114852675792889672658288700) (lf 1098987168514752548) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981874339434151964))) (node (node (node (lf 9463472261) (lf 963869287243235380) (lf 9463472261) (lf 9463472261)) (node (lf 168229171806259) (lf 1071931485487153160) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401673) (lf 82466727821334) (lf 5973401673) (lf 5973401673)) (node (lf 3506473) (lf 108856349327402) (lf 3506473) (lf 3506473))) (node (node (lf 82209907429036952849072140) (lf 1117009266760155220) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665754) (lf 1107962482066489356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 958501) (lf 9003083047152732979222) (lf 958501) (lf 958501)) (node (lf 3539291) (lf 1126035154961088562) (lf 3539291) (lf 3539291))) (node (node (lf 120407194837147) (lf 7896026202248525037592) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630403) (lf 945833992576647182) (lf 1630403) (lf 1630403)) (node (lf 1135043461982863540) (lf 9003083049351756234778) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 954852740864573456)) (node (node (lf 10920724719606218145828) (lf 134149076582436) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714443) (lf 7248052244) (lf 16040714443) (lf 16040714443)) (node (lf 140204578889919) (lf 135247849947172) (lf 140204578889919) (lf 140204578889919)) (lf 918823944785068062))) (node (node (node (lf 92919001391241) (lf 954863187500105782) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339772796967) (lf 74774039003144) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388745191374922) (lf 1071939182068547606) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3359031) (lf 1071967769371164714) (lf 3359031) (lf 3359031))) (node (node (lf 29138736029701) (lf 1144034163059310682) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094009373) (lf 675618011847245838) (lf 4094009373) (lf 4094009373)) (node (lf 68727060930637) (lf 1125984577425539098) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441009) (lf 1108000964973576260) (lf 3441009) (lf 3441009))) (node (node (lf 85837127663781805736280076) (lf 7527055295275178770462) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167279687) (lf 78072573886478) (lf 179226167279687) (lf 179226167279687)) (node (lf 1144050661371592886) (lf 137447141064740) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 810737553325326360)) (node (node (lf 59926403915789) (lf 639585916695986184) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 115454224187412) (lf 7583965201) (lf 7583965201)) (node (lf 3293443) (lf 108856349179942) (lf 3293443) (lf 3293443)) (lf 878301994170105896))) (node (node (node (lf 9887797121270329483268) (lf 981891933633462330) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655861) (lf 1125976880844013580) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 909809593067388950) (lf 8389369947) (lf 8389369947)) (node (lf 3211591) (lf 108856349327410) (lf 3211591) (lf 3211591))) (node (node (lf 87421443301523) (lf 6198817656675055681552) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341883) (lf 7453178238191565750286) (lf 8523341883) (lf 8523341883)) (node (lf 132507191861423) (lf 84669643440154) (lf 132507191861423) (lf 132507191861423)) (node (lf 3219847) (lf 9224317901636362715206) (lf 3219847) (lf 3219847))) (node (node (lf 105014032031887) (lf 7896026217641687826484) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081294923) (lf 1071934784022609934) (lf 50033081294923) (lf 50033081294923)) (node (lf 1702428837122097210) (lf 130849266090020) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1134996726496591896)) (node (node (lf 91277957943850287122137102) (lf 5682272789415183171592) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 130849266237460) (lf 64327135158293) (lf 64327135158293)) (node (lf 3490065) (lf 108858899480614) (lf 3490065) (lf 3490065)) (lf 837764099630121004)))) (node (node (node (node (lf 106663500726404) (lf 981880387217866798) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702673) (lf 909801896485879816) (lf 11879702673) (lf 11879702673)) (node (lf 14430134471) (lf 693636808805924886) (lf 14430134471) (lf 14430134471)) (node (lf 3440927) (lf 1108016358136594470) (lf 3440927) (lf 3440927))) (node (node (lf 113811198713999) (lf 963883580894396494) (lf 113811198713999) (lf 113811198713999)) (node (lf 9150418326558640242840) (lf 76973062045708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 663585) (lf 8781559988681230073878) (lf 663585) (lf 663585)) (node (lf 3195219) (lf 1126010965704917042) (lf 3195219) (lf 3195219))) (node (node (lf 101165338640520) (lf 6198817661073102192664) (lf 101165338640520) (lf 101165338640520)) (node (lf 1056831) (lf 78069889286158) (lf 1056831) (lf 1056831)) (node (lf 2007157) (lf 7748524308352129875994) (lf 2007157) (lf 2007157)) (node (lf 734172510832263184) (lf 9224480037820018114642) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 10773132750418941878276) (lf 84671052677146) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1695823) (lf 84666958954516) (lf 1695823) (lf 1695823)) (node (lf 139105000128700) (lf 111057922768932) (lf 139105000128700) (lf 139105000128700)) (lf 1144003926019784732))) (node (node (node (lf 40133315338245) (lf 1080962877555081268) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538661834789) (lf 74771354435592) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901717) (lf 945838390623109142) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 130849266237482) (lf 3260715) (lf 3260715))) (node (node (lf 97316511015053) (lf 1144030864524427348) (lf 97316511015053) (lf 97316511015053)) (node (lf 104466222637210) (lf 8781596011980690964492) (lf 104466222637210) (lf 104466222637210)) (node (lf 16174882985) (lf 9224470997635414523926) (lf 16174882985) (lf 16174882985)) (node (lf 3440993) (lf 1071965570347876420) (lf 3440993) (lf 3440993))) (node (node (lf 102815008776339) (lf 7896026204447548293148) (lf 102815008776339) (lf 102815008776339)) (node (lf 5167980613) (lf 1125977980355821582) (lf 5167980613) (lf 5167980613)) (node (lf 69827109511255) (lf 9224470999834437779482) (lf 69827109511255) (lf 69827109511255)) (lf 1080953530431176720)) (node (node (lf 12416524425) (lf 130849265991713) (lf 12416524425) (lf 12416524425)) (node (lf 13893165199) (lf 137447141048340) (lf 13893165199) (lf 13893165199)) (node (lf 140204310388927) (lf 1126030756914511908) (lf 140204310388927) (lf 140204310388927)) (lf 963859941058854942))) (node (node (node (lf 756688309946753156) (lf 981884785264377910) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 65424633258023) (lf 9224263824355973709832) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119123) (lf 82466727870486) (lf 16846119123) (lf 16846119123)) (node (lf 3506491) (lf 115455969345578) (lf 3506491) (lf 3506491))) (node (node (lf 46732801187861) (lf 1135043456478969976) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 675618013994729486) (lf 12685107373) (lf 12685107373)) (node (lf 68726792233005) (lf 909811792090546202) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539313) (lf 135247849947204) (lf 3539313) (lf 3539313))) (node (node (lf 12617752730) (lf 7379508364282998194206) (lf 12617752730) (lf 12617752730)) (node (lf 113263121064130) (lf 1125977980356034574) (lf 113263121064130) (lf 113263121064130)) (node (lf 13872528070710259286072) (lf 111055640805412) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 900809545872900120)) (node (node (lf 11812577420) (lf 7453124191697502322696) (lf 11812577420) (lf 11812577420)) (node (lf 185823505580115) (lf 135247849406484) (lf 185823505580115) (lf 185823505580115)) (node (lf 3449251) (lf 130849266090022) (lf 3449251) (lf 3449251)) (lf 927833893154439208))) (node (node (node (lf 112710479126669) (lf 1144016570873266234) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639465) (lf 76968364376076) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 1098960780235522070) (lf 6241820701) (lf 6241820701)) (node (lf 3342663) (lf 130849266237490) (lf 3342663) (lf 3342663))) (node (node (lf 118209782161559) (lf 6862900443329807499280) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 9002704740385986658318) (lf 4228243487) (lf 4228243487)) (node (lf 1144046262788374702) (lf 84666959151130) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342715) (lf 9076870049835984470086) (lf 3342715) (lf 3342715))) (node (node (lf 12819095703) (lf 9298077849736501100602) (lf 12819095703) (lf 12819095703)) (node (lf 129207314800843) (lf 9224443971639603740686) (lf 129207314800843) (lf 129207314800843)) (node (lf 140204713140411) (lf 108856349327396) (lf 140204713140411) (lf 140204713140411)) (lf 878288799225069596)) (node (node (lf 130854635831471) (lf 675614714251886600) (lf 130854635831471) (lf 130854635831471)) (node (lf 102762974726248130400632852) (lf 909835981346619412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211543) (lf 945866977925742630) (lf 3211543) (lf 3211543)) (lf 963864889196724268)))) (node (node (node (node (lf 2483101701) (lf 1144009973803499566) (lf 2483101701) (lf 2483101701)) (node (lf 16174686381) (lf 1107960283042971656) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 7453178242589612261398) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309861) (lf 1126035154961088550) (lf 3309861) (lf 3309861))) (node (node (lf 113261375783055) (lf 1117005968225271886) (lf 113261375783055) (lf 113261375783055)) (node (lf 33539064422427) (lf 1107962482066341900) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 945838392368316438) (lf 1925283) (lf 1925283)) (node (lf 3342675) (lf 1126015363751493682) (lf 3342675) (lf 3342675))) (node (node (lf 50029859676187) (lf 6862900447727854010392) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 78072573640718) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389566517) (lf 9076707896060143026202) (lf 8389566517) (lf 8389566517)) (node (lf 774708755769425936) (lf 1126035154961088620) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 161631833489447) (lf 8657600548) (lf 161631833489447) (lf 161631833489447)) (node (lf 43435743043599) (lf 1125984577425457172) (lf 43435743043599) (lf 43435743043599)) (node (lf 2089087) (lf 1126010965704917028) (lf 2089087) (lf 2089087)) (lf 783715955963707422))) (node (node (node (lf 40134926016521) (lf 1135014320561684532) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 74771354501128) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 1107967979624366102) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457325) (lf 945864778902454314) (lf 3457325) (lf 3457325))) (node (node (lf 96766755192968) (lf 1080981569252753494) (lf 96766755192968) (lf 96766755192968)) (node (lf 1548349) (lf 78067741655054) (lf 1548349) (lf 1548349)) (node (lf 16107765928) (lf 84665751076890) (lf 16107765928) (lf 16107765928)) (node (lf 3211631) (lf 111057922768964) (lf 3211631) (lf 3211631))) (node (node (lf 981886983818403986) (lf 6420223629252828135454) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4899512325) (lf 945833992576712718) (lf 4899512325) (lf 4899512325)) (node (lf 1684412239320891446) (lf 4563714084) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734173610880778264)) (node (node (lf 163831125213227) (lf 135247849472033) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436465229) (lf 115454224154644) (lf 5436465229) (lf 5436465229)) (node (lf 1056893) (lf 4563746854) (lf 1056893) (lf 1056893)) (lf 1080953531370700830))) (node (node (node (lf 1155085) (lf 1135007172595253302) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 639588115719241740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119067) (lf 945838390623158294) (lf 16846119067) (lf 16846119067)) (node (lf 3440961) (lf 1126015363751493674) (lf 3440961) (lf 3440961))) (node (node (lf 1237015) (lf 5829855753602429288464) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 9076473702282449567758) (lf 12685058205) (lf 12685058205)) (node (lf 62129856700463) (lf 1098962979258679322) (lf 62129856700463) (lf 62129856700463)) (node (lf 3309943) (lf 1126030756914511940) (lf 3309943) (lf 3309943))) (node (node (lf 17044242358287) (lf 7379535385880762466334) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964805) (lf 7748542316153569624078) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712114361) (lf 134148203560996) (lf 16712114361) (lf 16712114361)) (lf 927848735823216664)) (node (node (lf 26941189349415) (lf 9224011622776840503304) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 7248166932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 111055641018406) (lf 3211529) (lf 3211529)) (lf 1080956280485314600))) (node (node (node (lf 918820095555379332) (lf 954873083104755784) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639529) (lf 891789696731217932) (lf 8120639529) (lf 8120639529)) (node (lf 1794263) (lf 945838390623371286) (lf 1794263) (lf 1794263)) (node (lf 3490121) (lf 909835981346619442) (lf 3490121) (lf 3490121))) (node (node (lf 819742003801809042) (lf 9297870661063897497616) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325103) (lf 78068144439310) (lf 12819325103) (lf 12819325103)) (node (lf 1974385) (lf 84669643505690) (lf 1974385) (lf 1974385)) (node (lf 3473789) (lf 8781596046065551425610) (lf 3473789) (lf 3473789))) (node (node (lf 270361) (lf 76970377617420) (lf 270361) (lf 270361)) (node (lf 1053962173398212802) (lf 82465922400276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9372081034555501134010) (lf 130849266237476) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 810737553593761820)) (node (node (lf 3288719405) (lf 8781325793804024987656) (lf 3288719405) (lf 3288719405)) (node (lf 16376307922) (lf 111057922768916) (lf 16376307922) (lf 16376307922)) (node (lf 3375385) (lf 1107996566926999590) (lf 3375385) (lf 3375385)) (lf 1135001675037114412)))) (node (node (node (node (lf 4630618117) (lf 918833290969448500) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 74771354402824) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650839) (lf 9076491721079005593622) (lf 16577650839) (lf 16577650839)) (node (lf 3309863) (lf 115454224252970) (lf 3309863) (lf 3309863))) (node (node (lf 26939175854089) (lf 963886881576763476) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949035) (lf 945832893065232396) (lf 67623924949035) (lf 67623924949035)) (node (lf 958573) (lf 9224317875248083648534) (lf 958573) (lf 958573)) (node (lf 3473751) (lf 137447141638194) (lf 3473751) (lf 3473751))) (node (node (lf 1270064576834273307) (lf 7600842268271616311320) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548473) (lf 1125977980355788814) (lf 1548473) (lf 1548473)) (node (lf 139104933028021) (lf 9224317877447106904090) (lf 139104933028021) (lf 139104933028021)) (lf 837759150552727568)) (node (node (lf 31338833174565) (lf 115454224138273) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920481182758518798) (lf 4563697684) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 14093889002893577404478) (lf 1108000964973576228) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 837759151492251678))) (node (node (node (lf 84122371432581) (lf 900819991971561526) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036562613) (lf 1125974681821003784) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626072694859) (lf 891795194289373206) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227955) (lf 1107994367903711274) (lf 3227955) (lf 3227955))) (node (node (lf 14161240211) (lf 1135024764781297750) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 78072573493262) (lf 8389107771) (lf 8389107771)) (node (lf 16846250187) (lf 945840589646364698) (lf 16846250187) (lf 16846250187)) (node (lf 3309935) (lf 1126010965704917060) (lf 3309935) (lf 3309935))) (node (node (lf 33537051025429) (lf 7895963155152276619294) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953868503918762827780) (lf 1107963581577969678) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 136905775308983) (lf 7248068644) (lf 136905775308983) (lf 136905775308983)) (lf 774708756306296856)) (node (node (lf 33538124898341) (lf 5534662808028219293704) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448841) (lf 135247849373716) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 134148203560998) (lf 3195139) (lf 3195139)) (lf 783718705078321192))) (node (node (node (lf 42334217707533) (lf 954865386523361338) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682408119) (lf 8781289767206029213708) (lf 135252682408119) (lf 135252682408119)) (node (lf 138003407790235) (lf 1107967979624415254) (lf 138003407790235) (lf 138003407790235)) (node (lf 3547567) (lf 137447141638186) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 6641512492847125954576) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 693632410759413774) (lf 16980091037) (lf 16980091037)) (node (lf 1648386740299874350) (lf 84666959085594) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473785) (lf 7748542346939895201862) (lf 3473785) (lf 3473785))) (node (node (lf 10551816850933027127310) (lf 7527109346167288709164) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12101460473106039078920) (lf 9224281842053018107918) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69827377979451) (lf 108856349179940) (lf 69827377979451) (lf 69827377979451)) (lf 981874339165716504)) (node (node (lf 61026049810471) (lf 74771354255368) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 108856349327380) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 134148203773990) (lf 3293455) (lf 3293455)) (lf 878297596391964716))) (node (node (node (lf 25840603766799) (lf 1144024267454660680) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 1071933684510392332) (lf 12416639129) (lf 12416639129)) (node (lf 1761487) (lf 1107967979624628246) (lf 1761487) (lf 1761487)) (node (lf 3293515) (lf 1098987168514752562) (lf 3293515) (lf 3293515))) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 909805195020763150) (lf 12819292319) (lf 12819292319)) (node (lf 16175194289) (lf 909811792090791962) (lf 16175194289) (lf 16175194289)) (node (lf 3383707) (lf 9003083075740035301450) (lf 3383707) (lf 3383707))) (node (node (lf 3020234789) (lf 78073982910478) (lf 3020234789) (lf 3020234789)) (node (lf 42336231399437) (lf 891795194289242132) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372076526007534436538) (lf 909835981346619428) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 918823944650850332)) (node (node (lf 3288703017) (lf 693629111821877256) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 130849266565140) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 1098993765584617510) (lf 3244315) (lf 3244315)) (lf 837765199141748782))))) (node (node (node (node (node (lf 1335429) (lf 954870335063883822) (lf 1335429) (lf 1335429)) (node (lf 7583703057) (lf 74770146426888) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 1108019656671526932) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490077) (lf 135247849947174) (lf 3490077) (lf 3490077))) (node (node (lf 1216014783430770703) (lf 1135019267223158860) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 1107962482066243596) (lf 12416524441) (lf 12416524441)) (node (lf 2089119) (lf 9076689879462610255894) (lf 2089119) (lf 2089119)) (node (lf 3359055) (lf 1071967769371164722) (lf 3359055) (lf 3359055))) (node (node (lf 101715094462601) (lf 8043483061248158040088) (lf 101715094462601) (lf 101715094462601)) (node (lf 9371806279240076607646) (lf 1107963581577854990) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846348531) (lf 1107970178647883802) (lf 16846348531) (lf 16846348531)) (node (lf 3539327) (lf 1098993765584830546) (lf 3539327) (lf 3539327))) (node (node (lf 3557138469) (lf 909809593067249686) (lf 3557138469) (lf 3557138469)) (node (lf 13758972044) (lf 1107967979624251412) (lf 13758972044) (lf 13758972044)) (node (lf 114852675792889672121417788) (lf 1107994367903711268) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981891931620196380))) (node (node (node (lf 9396355205) (lf 963877534721294388) (lf 9396355205) (lf 9396355205)) (node (lf 1482805) (lf 1098953083654029320) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 82467935780886) (lf 8120901719) (lf 8120901719)) (node (lf 3522857) (lf 111055641018410) (lf 3522857) (lf 3522857))) (node (node (lf 82209907429036952849072136) (lf 1117009268907638868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 1125976880844406796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 565285) (lf 9076870023447705403414) (lf 565285) (lf 565285)) (node (lf 3318163) (lf 909835981346619460) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 6641539521041959993372) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663171) (lf 78072573673486) (lf 1663171) (lf 1663171)) (node (lf 1117027414004367540) (lf 9076870025646728658970) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 963859940119330832)) (node (node (lf 10920724719606218145800) (lf 135247849357345) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893197967) (lf 130849265975316) (lf 13893197967) (lf 13893197967)) (node (lf 17114816751) (lf 137447141638180) (lf 17114816751) (lf 17114816751)) (lf 927831144039825438))) (node (node (node (lf 110511187435657) (lf 954870335600754742) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424767508519) (lf 1071931485487398920) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696388745191374874) (lf 1098960780235423766) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3424567) (lf 1098989367538040874) (lf 3424567) (lf 3424567))) (node (node (lf 46730922074117) (lf 1144034165206794330) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107757) (lf 675618011981463566) (lf 8389107757) (lf 8389107757)) (node (lf 68727060930605) (lf 84665214222362) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457393) (lf 1126015363751493700) (lf 3457393) (lf 3457393))) (node (node (lf 85837127663781805736230924) (lf 9297942726354516951070) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167328839) (lf 1071934784022282254) (lf 179226167328839) (lf 179226167328839)) (node (lf 1144050111280234678) (lf 3355787300) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 819744752580083736)) (node (node (lf 90673421238059478307602444) (lf 639585917232857096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 7248101396) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 111055640870950) (lf 3318163) (lf 3318163)) (lf 837761900606865448))) (node (node (node (lf 86321394720901) (lf 1080966176089964602) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655849) (lf 675616914483101708) (lf 3825655849) (lf 3825655849)) (node (lf 6241869853) (lf 945838390623223830) (lf 6241869853) (lf 6241869853)) (node (lf 3227975) (lf 111055641018418) (lf 3227975) (lf 3227975))) (node (node (lf 100615582834835) (lf 6346391609265000529936) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 7748326143371455447054) (lf 4228309039) (lf 4228309039)) (node (lf 140203773485263) (lf 1071941381091835930) (lf 140203773485263) (lf 140203773485263)) (node (lf 3244411) (lf 1071965570348187718) (lf 3244411) (lf 3244411))) (node (node (lf 10671579279) (lf 8043618184630142189620) (lf 10671579279) (lf 10671579279)) (node (lf 181424653697099) (lf 1107963581578444814) (lf 181424653697099) (lf 181424653697099)) (node (lf 1702429936633724986) (lf 134148203626532) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1135014318682636312)) (node (node (lf 131403519221903) (lf 675614713312362504) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610133) (lf 134148203773972) (lf 64327403610133) (lf 64327403610133)) (node (lf 3178773) (lf 1071965570347876390) (lf 3178773) (lf 3178773)) (lf 900814494413422636)))) (node (node (node (node (lf 1089541) (lf 1080959579020197934) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 945830694041714696) (lf 16174686383) (lf 16174686383)) (node (lf 16577650899) (lf 693636809342795798) (lf 16577650899) (lf 16577650899)) (node (lf 3473695) (lf 1126030756914511910) (lf 3473695) (lf 3473695))) (node (node (lf 113811198828687) (lf 963883583041880142) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 1071933684510441484) (lf 1531963) (lf 1531963)) (node (lf 12987084339227268874272) (lf 9002920917566147346454) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3227987) (lf 115455969345586) (lf 3227987) (lf 3227987))) (node (node (lf 12349284488) (lf 6346391613663047041048) (lf 12349284488) (lf 12349284488)) (node (lf 499769) (lf 891790796242862094) (lf 499769) (lf 499769)) (node (lf 68727597867093) (lf 9076689881661633511450) (lf 68727597867093) (lf 68727597867093)) (node (lf 734173610343907344) (lf 1099009158747635820) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 30239724216359) (lf 3355738145) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 891797393312530452) (lf 44535523139655) (lf 44535523139655)) (node (lf 139105000128700) (lf 1071967769371164708) (lf 139105000128700) (lf 139105000128700)) (lf 756694358199435294))) (node (node (node (lf 40134925950981) (lf 1116991674574110772) (lf 40134925950981) (lf 40134925950981)) (node (lf 33538661834773) (lf 74774038790152) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973286937) (lf 82470620135446) (lf 5973286937) (lf 5973286937)) (node (lf 3309867) (lf 134148203773994) (lf 3309867) (lf 3309867))) (node (node (lf 97316511015049) (lf 1144030866671910996) (lf 97316511015049) (lf 97316511015049)) (node (lf 137451705696443) (lf 1071933684510982156) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711753897) (lf 9224480004834669281302) (lf 16711753897) (lf 16711753897)) (node (lf 3473761) (lf 1107994367903711300) (lf 3473761) (lf 3473761))) (node (node (lf 120409073901723) (lf 7822338307344378200092) (lf 120409073901723) (lf 120409073901723)) (node (lf 42336097181701) (lf 78069889384462) (lf 42336097181701) (lf 42336097181701)) (node (lf 69827109511223) (lf 9224480007033692536858) (lf 69827109511223) (lf 69827109511223)) (lf 1144003925214478352)) (node (node (lf 101166882300040) (lf 4563746849) (lf 101166882300040) (lf 101166882300040)) (node (lf 131405532684431) (lf 3355754516) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114783935) (lf 1108019656671526948) (lf 17114783935) (lf 17114783935)) (lf 963877533244899358))) (node (node (node (lf 900803498022609028) (lf 981891933365026870) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 65424633258007) (lf 9076743914961557405704) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569883) (lf 82467935830038) (lf 14698569883) (lf 14698569883)) (node (lf 3350935) (lf 1071972167417741354) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122309) (lf 1144050655733727352) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107357) (lf 7305586271203111387150) (lf 12685107357) (lf 12685107357)) (node (lf 1957999) (lf 945840589646381082) (lf 1957999) (lf 1957999)) (node (lf 3211639) (lf 137447141638212) (lf 3211639) (lf 3211639))) (node (node (lf 103364630364300) (lf 7600869293167915466782) (lf 103364630364300) (lf 103364630364300)) (node (lf 117661167575234) (lf 7748524301755060109326) (lf 117661167575234) (lf 117661167575234)) (node (lf 13872528070710125068344) (lf 115454224187428) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 918823944382414872)) (node (node (lf 103365905588364) (lf 7748272096877392019464) (lf 103365905588364) (lf 103365905588364)) (node (lf 185823505596499) (lf 137447141097492) (lf 185823505596499) (lf 185823505596499)) (node (lf 3482023) (lf 134148203626534) (lf 3482023) (lf 3482023)) (lf 954870334661230632))) (node (node (node (lf 112711552868493) (lf 918844286085726280) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 76968632811532) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 1107967979624480790) (lf 8389369933) (lf 8389369933)) (node (lf 3375433) (lf 134148203774002) (lf 3375433) (lf 3375433))) (node (node (lf 100615985488019) (lf 7822131135164449013776) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 9076491716680959082510) (lf 8523341871) (lf 8523341871)) (node (lf 1080995317913600174) (lf 891797393312727066) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3375485) (lf 9224444002425929318470) (lf 3375485) (lf 3375485))) (node (node (lf 855771350710796430) (lf 8043735281518988918842) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 981897982156300482) (lf 9076897040647423164430) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139105067032763) (lf 111055641018404) (lf 139105067032763) (lf 139105067032763)) (lf 756694358065217564)) (node (node (lf 130853696299150) (lf 675614715459846152) (lf 130853696299150) (lf 130853696299150)) (node (lf 102762974726248130400518164) (lf 945864778902454292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3277079) (lf 111057922768934) (lf 3277079) (lf 3277079)) (lf 981879287706239020)))) (node (node (node (node (lf 4630585349) (lf 819754099167117364) (lf 4630585349) (lf 4630585349)) (node (lf 11879653521) (lf 1125974681820889096) (lf 11879653521) (lf 11879653521)) (node (lf 135804116164759) (lf 7748326147769501958166) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211559) (lf 4563812394) (lf 3211559) (lf 3211559))) (node (node (lf 113261375897743) (lf 1135020366734786638) (lf 113261375897743) (lf 113261375897743)) (node (lf 34638576115755) (lf 1125976880844259340) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990851) (lf 8781596017478249103382) (lf 1990851) (lf 1990851)) (node (lf 3375445) (lf 130849266565170) (lf 3375445) (lf 3375445))) (node (node (lf 50031738724379) (lf 7379409281792660979736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 1071934784022036494) (lf 1564861) (lf 1564861)) (node (lf 68727329169461) (lf 9224281848650087874586) (lf 68727329169461) (lf 68727329169461)) (node (lf 783715955024183312) (lf 9224471046013926146158) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 161631833538599) (lf 108856349065249) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197556239) (lf 2550431764) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827243729007) (lf 115455969345572) (lf 69827243729007) (lf 69827243729007)) (lf 878297595452440606))) (node (node (node (lf 40134926082057) (lf 1144013272338382900) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412501) (lf 74774038855688) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978131) (lf 1125982378402283542) (lf 67626206978131) (lf 67626206978131)) (node (lf 3506477) (lf 108858899480618) (lf 3506477) (lf 3506477))) (node (node (lf 96766755176584) (lf 1080981571400237142) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094124085) (lf 78068144308238) (lf 4094124085) (lf 4094124085)) (node (lf 16644636840) (lf 84666959036442) (lf 16644636840) (lf 16644636840)) (node (lf 3244399) (lf 1071967769371164740) (lf 3244399) (lf 3244399))) (node (node (lf 981886983952621714) (lf 6862945487022662680606) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5704884293) (lf 78072573739022) (lf 5704884293) (lf 5704884293)) (node (lf 1684415537855774774) (lf 108856349081636) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 878288798956634136)) (node (node (lf 163831125229611) (lf 909835981346619425) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465225) (lf 7248068628) (lf 5436465225) (lf 5436465225)) (node (lf 1056889) (lf 111055640805414) (lf 1056889) (lf 1056889)) (lf 1116982328389730334))) (node (node (node (lf 24740152582149) (lf 1144014371850010678) (lf 24740152582149) (lf 24740152582149)) (node (lf 135802102669463) (lf 639588116256112652) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 82470620184598) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473729) (lf 130849266565162) (lf 3473729) (lf 3473729))) (node (node (lf 30238650343447) (lf 6198790635077291409424) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 9224047654872394416142) (lf 16980091061) (lf 16980091061)) (node (lf 69826438094895) (lf 1107970178647638042) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408249) (lf 1108019656671526980) (lf 3408249) (lf 3408249))) (node (node (lf 86440483642843358226989070) (lf 7527109338470707314718) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 40136939708425) (lf 909805197302775822) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905708437688) (lf 135247849406500) (lf 136905708437688) (lf 136905708437688)) (lf 954852741401444376)) (node (node (lf 26941189349391) (lf 74769206771720) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929188018558074372242) (lf 130849266090004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3244301) (lf 115454224400422) (lf 3244301) (lf 3244301)) (lf 1116999921246863400))) (node (node (node (lf 918828891648401540) (lf 963880282359513160) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639513) (lf 909804095509135372) (lf 8120639513) (lf 8120639513)) (node (lf 1794255) (lf 82470620397590) (lf 1794255) (lf 1794255)) (node (lf 3195211) (lf 945864778902454322) (lf 3195211) (lf 3195211))) (node (node (lf 963857191877664914) (lf 5829873772398985314328) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325087) (lf 78068681310222) (lf 12819325087) (lf 12819325087)) (node (lf 111225898279995991998988336) (lf 1071941381091901466) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3506557) (lf 9076743951245441122378) (lf 3506557) (lf 3506557))) (node (node (lf 270353) (lf 891789696731193356) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 82466190835732) (lf 1679437) (lf 1679437)) (node (lf 9372081034555501002938) (lf 134148203773988) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 819744752848519196)) (node (node (lf 3288719401) (lf 9002686722688942260232) (lf 3288719401) (lf 3288719401)) (node (lf 16376307922) (lf 1107996566926999572) (lf 16376307922) (lf 16376307922)) (node (lf 3424537) (lf 1126010965704917030) (lf 3424537) (lf 3424537)) (lf 1144008874291871788)))) (node (node (node (node (lf 2483200005) (lf 927840490224205876) (lf 2483200005) (lf 2483200005)) (node (lf 1378133375436881971) (lf 909801896485896200) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135804116066455) (lf 9224065673668950442006) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326247) (lf 7248166954) (lf 3326247) (lf 3326247))) (node (node (lf 44531361898505) (lf 981901277938794580) (lf 44531361898505) (lf 44531361898505)) (node (lf 67623924949019) (lf 76973062258700) (lf 67623924949019) (lf 67623924949019)) (node (lf 892997) (lf 1071939182069121046) (lf 892997) (lf 892997)) (node (lf 3359067) (lf 1099009158747635762) (lf 3359067) (lf 3359067))) (node (node (lf 1270064576834289691) (lf 6715425574329711493144) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548465) (lf 78068681359374) (lf 1548465) (lf 1548465)) (node (lf 136905641074869) (lf 1071941381092376602) (lf 136905641074869) (lf 136905641074869)) (lf 900809545336029200)) (node (node (lf 22542605918217) (lf 7248052257) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 108856349065236) (lf 13893198023) (lf 13893198023)) (node (lf 14093889002893308969022) (lf 1126015363751493668) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 878304192522305566))) (node (node (node (lf 92918464454789) (lf 918834390481076278) (lf 92918464454789) (lf 92918464454789)) (node (lf 16376070325) (lf 891787497708224520) (lf 16376070325) (lf 16376070325)) (node (lf 50033349713947) (lf 909809593067290646) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277107) (lf 1126008766681628714) (lf 3277107) (lf 3277107))) (node (node (lf 115459056910483) (lf 1144031964036055126) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094074925) (lf 1071934784021889038) (lf 4094074925) (lf 4094074925)) (node (lf 137454927306954) (lf 84669643391002) (lf 137454927306954) (lf 137454927306954)) (node (lf 3342703) (lf 115455969345604) (lf 3342703) (lf 3342703))) (node (node (lf 51129237069845) (lf 6420241643651337650206) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1125977980355887118) (lf 1630279) (lf 1630279)) (node (lf 1144050661371822294) (lf 130849265991716) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 878296495538143256)) (node (node (lf 24741897609229) (lf 5682236760618164142088) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 137447141064724) (lf 7583965261) (lf 7583965261)) (node (lf 3219847) (lf 135247849406502) (lf 3219847) (lf 3219847)) (lf 878297596123529256))) (node (node (node (lf 42333143932933) (lf 963872585778118714) (lf 42333143932933) (lf 42333143932933)) (node (lf 135252279746710) (lf 9076437672385918910476) (lf 135252279746710) (lf 135252279746710)) (node (lf 1126020317460381850) (lf 1125982378402332694) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293509) (lf 1126030756914511914) (lf 3293509) (lf 3293509))) (node (node (lf 1252030385236410391) (lf 6862873421732043227152) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564735) (lf 693632411296284686) (lf 1564735) (lf 1564735)) (node (lf 140203907735787) (lf 891797393312661530) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506553) (lf 9076707920249398837318) (lf 3506553) (lf 3506553))) (node (node (lf 10551816850933027094542) (lf 7600878309163263246382) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 13490512009) (lf 8781596013080202592270) (lf 13490512009) (lf 13490512009)) (node (lf 68727731871803) (lf 111055640870948) (lf 68727731871803) (lf 68727731871803)) (lf 981891931351760920)) (node (node (lf 61026049810447) (lf 891787497707831304) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995624981) (lf 111055641018388) (lf 51132995624981) (lf 51132995624981)) (node (lf 3375377) (lf 135247849619494) (lf 3375377) (lf 3375377)) (lf 810742501865848876))) (node (node (node (lf 43432789811215) (lf 954875282128011340) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 1107962482066227212) (lf 16711622839) (lf 16711622839)) (node (lf 2089175) (lf 1125982378402545686) (lf 2089175) (lf 2089175)) (node (lf 3342667) (lf 1107994367903711282) (lf 3342667) (lf 3342667))) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 945833992576598030) (lf 17114325175) (lf 17114325175)) (node (lf 16175186096) (lf 945840589646626842) (lf 16175186096) (lf 16175186096)) (node (lf 3408255) (lf 9076870052035007725642) (lf 3408255) (lf 3408255))) (node (node (lf 29139809902597) (lf 1071934784021995534) (lf 29139809902597) (lf 29139809902597)) (node (lf 59928551710733) (lf 945838390622994452) (lf 59928551710733) (lf 59928551710733)) (node (lf 2072701) (lf 945864778902454308) (lf 2072701) (lf 2072701)) (lf 927831143905607708)) (node (node (lf 3288702993) (lf 693629111956094984) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 134148204101652) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 1108000964973576230) (lf 3277083) (lf 3277083)) (lf 900815593925050414))))) (node (node (node (node (node (lf 1335443) (lf 963865988708352046) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 74771354386440) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788950) (lf 693636808403271702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3359007) (lf 137447141638182) (lf 3359007) (lf 3359007))) (node (node (lf 96217938927759) (lf 1144026466477916236) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 76970377691148) (lf 16711622825) (lf 16711622825)) (node (lf 1144034166482518174) (lf 7748542320551616135190) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3408207) (lf 1098989367538040882) (lf 3408207) (lf 3408207))) (node (node (lf 10268885128) (lf 8855139800492854706200) (lf 10268885128) (lf 10268885128)) (node (lf 516145) (lf 1125977980355772430) (lf 516145) (lf 516145)) (node (lf 16577880275) (lf 1125984577425801242) (lf 16577880275) (lf 16577880275)) (node (lf 734170311808974864) (lf 1126015363751706706) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 3020201989) (lf 1107967979624341526) (lf 3020201989) (lf 3020201989)) (node (lf 13758972044) (lf 84664811470868) (lf 13758972044) (lf 13758972044)) (node (lf 114852675792886373586534460) (lf 1126008766681628708) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1116982328255512604))) (node (node (node (lf 1122313) (lf 981883685752750132) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 1107960283042988040) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401625) (lf 891795194289356822) (lf 5973401625) (lf 5973401625)) (node (lf 3195179) (lf 115454224400426) (lf 3195179) (lf 3195179))) (node (node (lf 82209907429036952849055752) (lf 1135023665269669972) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 891789699281633292) (lf 138001394393243) (lf 138001394393243)) (node (lf 16712081609) (lf 9224443976037650251798) (lf 16712081609) (lf 16712081609)) (node (lf 3375457) (lf 945864778902454340) (lf 3375457) (lf 3375457))) (node (node (lf 120407060603027) (lf 6862999529118679597084) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 1071934784022069262) (lf 1728707) (lf 1728707)) (node (lf 1135041812513849524) (lf 9224443978236673507354) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 963877532305375248)) (node (node (lf 10920724719606218129416) (lf 135248588226596) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 131405532717199) (lf 134148203511828) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114816703) (lf 1099009158747635748) (lf 17114816703) (lf 17114816703)) (lf 954852741804097566))) (node (node (node (lf 110512261177481) (lf 963870386754863158) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638307680295) (lf 1107960283043233800) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696388745191309338) (lf 1107967979624382486) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3359035) (lf 1107996566926999594) (lf 3359035) (lf 3359035))) (node (node (lf 46732801155093) (lf 1135039058432458864) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 675618012249899022) (lf 8389107741) (lf 8389107741)) (node (lf 62129722466349) (lf 84665751093274) (lf 62129722466349) (lf 62129722466349)) (node (lf 3482023) (lf 130849266565188) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 6715425577628246376478) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 1098956382189158414) (lf 118211393167559) (lf 118211393167559)) (node (lf 2039929) (lf 4563746852) (lf 2039929) (lf 2039929)) (lf 837759151089598488)) (node (node (lf 103365905588364) (lf 639585918440816648) (lf 103365905588364) (lf 103365905588364)) (node (lf 50033618231379) (lf 130849266024468) (lf 50033618231379) (lf 50033618231379)) (node (lf 3326211) (lf 115454224252966) (lf 3326211) (lf 3326211)) (lf 900812295390167080))) (node (node (node (lf 112709673787525) (lf 1116994973108994106) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825655833) (lf 9076473701182937939980) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 82470620250134) (lf 6241820749) (lf 6241820749)) (node (lf 3260743) (lf 115454224400434) (lf 3260743) (lf 3260743))) (node (node (lf 100615985504407) (lf 6420178585559972954128) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 693632415188598798) (lf 4228309023) (lf 4228309023)) (node (lf 140203773255855) (lf 1098962979258712090) (lf 140203773255855) (lf 140203773255855)) (node (lf 3277179) (lf 1107994367904022598) (lf 3277179) (lf 3277179))) (node (node (lf 12819095707) (lf 9371783759039157452854) (lf 12819095707) (lf 12819095707)) (node (lf 181425459003467) (lf 9003083042754686468110) (lf 181425459003467) (lf 181425459003467)) (node (lf 140204713140459) (lf 135247849472036) (lf 140204713140459) (lf 140204713140459)) (lf 1144003925751349272)) (node (node (lf 131404458745999) (lf 675614713446580232) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045589) (lf 135247849619476) (lf 64327672045589) (lf 64327672045589)) (node (lf 3277077) (lf 1098987168514752550) (lf 3277077) (lf 3277077)) (lf 918828892922937388)))) (node (node (node (node (lf 872488965) (lf 1116988376039227438) (lf 872488965) (lf 872488965)) (node (lf 11879686313) (lf 74774038741000) (lf 11879686313) (lf 11879686313)) (node (lf 14430134423) (lf 693636810550755350) (lf 14430134423) (lf 14430134423)) (node (lf 3490079) (lf 1108019656671526950) (lf 3490079) (lf 3490079))) (node (node (lf 95668115996815) (lf 981897979403911246) (lf 95668115996815) (lf 95668115996815)) (node (lf 33539064487979) (lf 76970377756684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 9076707893861119770646) (lf 1990891) (lf 1990891)) (node (lf 3277139) (lf 1071972167417741362) (lf 3277139) (lf 3277139))) (node (node (lf 1269787) (lf 6420178589958019465240) (lf 1269787) (lf 1269787)) (node (lf 499745) (lf 909805195020779534) (lf 499745) (lf 499745)) (node (lf 68727597867061) (lf 9224263834251578359834) (lf 68727597867061) (lf 68727597867061)) (node (lf 878288798419763216) (lf 1108016358136594540) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1324087980348211239) (lf 8657453092) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028331806795) (lf 84669643309076) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980590780) (lf 1098989367538040868) (lf 16980590780) (lf 16980590780)) (lf 774708756708950046))) (node (node (node (lf 22541666230281) (lf 1116999922052169780) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325524299827) (lf 1071931485487185928) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901657) (lf 1071939182068531222) (lf 8120901657) (lf 8120901657)) (node (lf 3326251) (lf 135247849619498) (lf 3326251) (lf 3326251))) (node (node (lf 97316510998665) (lf 981902377450422358) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451571470490) (lf 1107962482066817036) (lf 137451571470490) (lf 137451571470490)) (node (lf 16644964552) (lf 84664945770522) (lf 16644964552) (lf 16644964552)) (node (lf 3514795) (lf 1126008766681628740) (lf 3514795) (lf 3514795))) (node (node (lf 837756402579759250) (lf 9298077833243826683932) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5704851525) (lf 891790796242960398) (lf 5704851525) (lf 5704851525)) (node (lf 66528440148023) (lf 2818883620) (lf 66528440148023) (lf 66528440148023)) (lf 734172511369134104)) (node (node (lf 32438747504683) (lf 8657600554) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 4563714068) (lf 16040714383) (lf 16040714383)) (node (lf 1148555360443678910) (lf 1126034055449444388) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 981874339568369694))) (node (node (node (lf 900812294115631236) (lf 1080963977066709046) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 65424633159703) (lf 1125974681821478920) (lf 65424633159703) (lf 65424633159703)) (node (lf 16846119115) (lf 891795194289405974) (lf 16846119115) (lf 16846119115)) (node (lf 3375425) (lf 1098993765584617514) (lf 3375425) (lf 3375425))) (node (node (lf 10182981059645284720644) (lf 1144052854756982908) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980091067) (lf 7453160223793056235534) (lf 16980091067) (lf 16980091067)) (node (lf 69826572574799) (lf 84669643407386) (lf 69826572574799) (lf 69826572574799)) (node (lf 3252619) (lf 1099009158747635780) (lf 3252619) (lf 3252619))) (node (node (lf 12617752716) (lf 7896017198347805163550) (lf 12617752716) (lf 12617752716)) (node (lf 117661570228418) (lf 8781541969884674048014) (lf 117661570228418) (lf 117661570228418)) (node (lf 16712130805) (lf 7248101412) (lf 16712130805) (lf 16712130805)) (lf 918841536568459288)) (node (node (lf 12617883788) (lf 8781289765007005958152) (lf 12617883788) (lf 12617883788)) (node (lf 120410953392339) (lf 4563812372) (lf 120410953392339) (lf 120410953392339)) (node (lf 3547567) (lf 135247849472038) (lf 3547567) (lf 3547567)) (lf 963862690173468712))) (node (node (node (lf 112710479093893) (lf 918844288233209928) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 76969169682444) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 891795194289618966) (lf 6241755165) (lf 6241755165)) (node (lf 3424585) (lf 135247849619506) (lf 3424585) (lf 3424585))) (node (node (lf 118208171532435) (lf 7895918111459421437968) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 9224065669270903930894) (lf 8523341855) (lf 8523341855)) (node (lf 1144046262788145326) (lf 909811792090644506) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391869) (lf 9224471024023693590598) (lf 3391869) (lf 3391869))) (node (node (lf 270367) (lf 9298113888429124780108) (lf 270367) (lf 270367)) (node (lf 1053955576194228418) (lf 9224480000436622770190) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140204578660539) (lf 115454224400420) (lf 140204578660539) (lf 140204578660539)) (lf 774708756574732316)) (node (node (lf 130854635823246) (lf 7305586267904576503816) (lf 130854635823246) (lf 130854635823246)) (node (lf 16376307922) (lf 108858899480596) (lf 16376307922) (lf 16376307922)) (node (lf 3293463) (lf 1071967769371164710) (lf 3293463) (lf 3293463)) (lf 1080958479508570156)))) (node (node (node (node (lf 1409392645) (lf 837768497676632116) (lf 1409392645) (lf 1409392645)) (node (lf 16174686377) (lf 74769609572360) (lf 16174686377) (lf 16174686377)) (node (lf 16577650887) (lf 693636813235109910) (lf 16577650887) (lf 16577650887)) (node (lf 3227943) (lf 108856349179946) (lf 3227943) (lf 3227943))) (node (node (lf 1187857) (lf 1144027565989544014) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 891789696731480076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1990819) (lf 9002956946363166375958) (lf 1990819) (lf 1990819)) (node (lf 3391829) (lf 134148204101682) (lf 3391829) (lf 3391829))) (node (node (lf 50031738740763) (lf 7600770210677578252312) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 1098956382188912654) (lf 1564857) (lf 1564857)) (node (lf 7852433461) (lf 8781596019677272358938) (lf 7852433461) (lf 7852433461)) (node (lf 810737552788455440) (lf 9224480053213180903534) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 1384489) (lf 111055640756257) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 2818867220) (lf 61028197523471) (lf 61028197523471)) (node (lf 115457138711704186634747966) (lf 1071972167417741348) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 810737553727979550))) (node (node (node (lf 9740061028098951421956) (lf 1144021519816441908) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 64324987297813) (lf 1098953083654127624) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978123) (lf 82466727837718) (lf 67626206978123) (lf 67626206978123)) (node (lf 3359023) (lf 1071965570347876394) (lf 3359023) (lf 3359023))) (node (node (lf 10403111059) (lf 1117010366271782998) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 78068681179150) (lf 4094124077) (lf 4094124077)) (node (lf 16846282987) (lf 891797393312612378) (lf 16846282987) (lf 16846282987)) (node (lf 3260783) (lf 1098989367538040900) (lf 3260783) (lf 3260783))) (node (node (lf 1286173) (lf 7379454321087469649950) (lf 1286173) (lf 1286173)) (node (lf 5167947781) (lf 1071934784022134798) (lf 5167947781) (lf 5167947781)) (node (lf 140204444672215) (lf 111055640772644) (lf 140204444672215) (lf 140204444672215)) (lf 756694357796782104)) (node (node (lf 1417261) (lf 945866977925742625) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 130849265991700) (lf 7583965263) (lf 7583965263)) (node (lf 1056881) (lf 115454224187430) (lf 1056881) (lf 1056881)) (lf 1134996726899245086))) (node (node (node (lf 24740957921293) (lf 900822190994817082) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322647) (lf 639588117464072204) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 1071939182068580374) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506497) (lf 134148204101674) (lf 3506497) (lf 3506497))) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 693632410356760590) (lf 12684992669) (lf 12684992669)) (node (lf 1648386740367253550) (lf 1125984577425555482) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3424633) (lf 1126034055449444420) (lf 3424633) (lf 3424633))) (node (node (lf 10551681742394114621454) (lf 9297996769550045495326) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 44535120453641) (lf 8781559984283183562766) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056315) (lf 137447141097508) (lf 2056315) (lf 2056315)) (lf 963859940656201752)) (node (node (lf 34637770743847) (lf 74769609424904) (lf 34637770743847) (lf 34637770743847)) (node (lf 8929206032956583854226) (lf 134148203626516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3211535) (lf 7248314406) (lf 3211535) (lf 3211535)) (lf 1144006675268616232))) (node (node (node (lf 918828892453707908) (lf 1080973872671359048) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639157) (lf 945832893064970252) (lf 12416639157) (lf 12416639157)) (node (lf 2089179) (lf 1071939182068793366) (lf 2089179) (lf 2089179)) (node (lf 3244363) (lf 108858899480626) (lf 3244363) (lf 3244363))) (node (node (lf 963870386017198226) (lf 6346382606463792283672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325179) (lf 78069889269774) (lf 17114325179) (lf 17114325179)) (node (lf 13577380161132323012656) (lf 1107970178647736346) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539325) (lf 1071967769371443274) (lf 3539325) (lf 3539325))) (node (node (lf 29140078370853) (lf 76973061971980) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688581) (lf 82466727706644) (lf 51132458688581) (lf 51132458688581)) (node (lf 9372081034554964132026) (lf 135247849619492) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 837759151358033948)) (node (node (lf 3288719377) (lf 9076473698983914684424) (lf 3288719377) (lf 3288719377)) (node (lf 16376307922) (lf 115455969345556) (lf 16376307922) (lf 16376307922)) (node (lf 3490073) (lf 115455969345574) (lf 3490073) (lf 3490073)) (lf 810743601377476654)))) (node (node (node (node (lf 4630683653) (lf 954862087988478004) (lf 4630683653) (lf 4630683653)) (node (lf 168228903354419) (lf 945830694041731080) (lf 168228903354419) (lf 168228903354419)) (node (lf 1108003719927611542) (lf 82465922514966) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375401) (lf 130849266090026) (lf 3375401) (lf 3375401))) (node (node (lf 82208726765350394861289480) (lf 1080980469741125716) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67623924883483) (lf 1071933684510654476) (lf 67623924883483) (lf 67623924883483)) (node (lf 892965) (lf 1107967979624955926) (lf 892965) (lf 892965)) (node (lf 3391835) (lf 1108016358136594482) (lf 3391835) (lf 3391835))) (node (node (lf 87421711769747) (lf 7822230218754297856024) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 78069889318926) (lf 1515697) (lf 1515697)) (node (lf 139104664330421) (lf 1098962979259252762) (lf 139104664330421) (lf 139104664330421)) (lf 918823943845543952)) (node (node (lf 26940786663433) (lf 130849265975329) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717255) (lf 111055640756244) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204578889967) (lf 130849266565156) (lf 140204578889967) (lf 140204578889967)) (lf 900809546275553310))) (node (node (node (lf 110510650499205) (lf 927841589735833654) (lf 110510650499205) (lf 110510650499205)) (node (lf 16376103093) (lf 909801896486141960) (lf 16376103093) (lf 16376103093)) (node (lf 67626072694811) (lf 945838390623125526) (lf 67626072694811) (lf 67626072694811)) (node (lf 3309875) (lf 945866977925742634) (lf 3309875) (lf 3309875))) (node (node (lf 29139004497941) (lf 1144031966183538774) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 1098956382188765198) (lf 4094074909) (lf 4094074909)) (node (lf 7584194637) (lf 1071941381091786778) (lf 7584194637) (lf 7584194637)) (node (lf 3375473) (lf 1071972167417741380) (lf 3375473) (lf 3375473))) (node (node (lf 85835946946058649289785356) (lf 6641611579735509680158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 891790796243107854) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144050661371822262) (lf 134148203528228) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 783715955561054232)) (node (node (lf 59926403964965) (lf 639585916293333000) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965257) (lf 4563746836) (lf 7583965257) (lf 7583965257)) (node (lf 3227907) (lf 137447141097510) (lf 3227907) (lf 3227907)) (lf 810740302842593320))) (node (node (node (lf 42334217805837) (lf 963877535123947578) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682399894) (lf 76968230027276) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869909) (lf 82467935895574) (lf 6241869909) (lf 6241869909)) (node (lf 3342661) (lf 1108019656671526954) (lf 3342661) (lf 3342661))) (node (node (lf 1252047979033067543) (lf 7600743184681767469072) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341815) (lf 693632412504244238) (lf 4228341815) (lf 4228341815)) (node (lf 140203907735759) (lf 909811792090578970) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539321) (lf 9224281872839343685702) (lf 3539321) (lf 3539321))) (node (node (lf 87421577519247) (lf 8043618181331607306286) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490503816) (lf 9076743918260092289038) (lf 13490503816) (lf 13490503816)) (node (lf 69827243499579) (lf 115454224252964) (lf 69827243499579) (lf 69827243499579)) (lf 1080953530968047640)) (node (node (lf 61027123585063) (lf 74774038609928) (lf 61027123585063) (lf 61027123585063)) (node (lf 64327135158341) (lf 115454224400404) (lf 64327135158341) (lf 64327135158341)) (node (lf 3440913) (lf 137447141310502) (lf 3440913) (lf 3440913)) (lf 819749701120606252))) (node (node (node (lf 43433863553039) (lf 954875284275494988) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 1125976880844144652) (lf 12416622761) (lf 12416622761)) (node (lf 1761439) (lf 7453376400973216923670) (lf 1761439) (lf 1761439)) (node (lf 3391821) (lf 1126008766681628722) (lf 3391821) (lf 3391821))) (node (node (lf 84628054252200188107210772) (lf 7526974227183351070744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226783) (lf 78072573624334) (lf 12819226783) (lf 12819226783)) (node (lf 16577896691) (lf 84669643653146) (lf 16577896691) (lf 16577896691)) (node (lf 3441023) (lf 9076897073632771997770) (lf 3441023) (lf 3441023))) (node (node (lf 3557105701) (lf 2416189460) (lf 3557105701) (lf 3557105701)) (node (lf 59929625468997) (lf 82470620020756) (lf 59929625468997) (lf 59929625468997)) (node (lf 114852675792889672658419804) (lf 108858899480612) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 954852741669879836)) (node (node (lf 7583703085) (lf 693629113969360904) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 135247849947156) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293467) (lf 1126015363751493670) (lf 3293467) (lf 3293467)) (lf 927837191689322542))))))
set_option maxRecDepth 524288 in
private def p31094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0234cc6d90d3119be36c866e8c8b1b64322469f8de21a7a33fc6f10cfd192637886488d3b1bec34e45fd8d7217f22f3c6b90bcd175636785d48ba71b8c2e9448d8d5a123232bc6ab091916e6353848c8627195c18940018b7200022e3c5c7000116ee2dd800082af05bc0ab415982de05620adc16f02b505560b78154814b05d4052415d82de05727f6c1751fd93f5e2db8fd686df0c941b743d5864e0f521e9c32707a50f4619383d0869b0c8c1a6434b86460d2a1ebc32707ad0f6619383d886e70c941b9436d864a0db21b8c32506e1414e0d286538626194c310c6d90c411ac6111863d03651966189848d0d621962327c3130546191c32746cd8c9e0c4a348c3cd0d161a4437186a50d9a18fc29a8533043e166c1378fb28cb70c4c32d86589f3b088c0da863d9f3a18f2828c15f0121413e1d6834ea09b02a403a501b816e406a825c0a9011d41261b490479f320f320f7c3ff08763da20f6c1ed063207ba822c503093118de37d86368dd3142424c467b8aca1ba433d45c18b82000204cc0990105410e0118fe0a08310fc1e5503f84820fec80845db8d4a176a81ec405068940ee21f83cc8b7f16fc000469b8d121b1c34d503988ae0dca368c6b90da11b9e35c86e6a06f0d1481acf2b0c4d40ce35086af0e053dc67b88194a05340a41a25027a04e199235ac6cf0d6940c621d902f9e860da2816c44106d140ae14e8fd2a05319942ca90278d9e1ad426d502587164062811c1952043170c30d501f800206d431485bea03b02dc0af80f8a037057c09a5019868a198e00086630dc616ea7dec6e31f79405e2ca84daa02b057c04a46b38dc61aca809c38b06d140467ba8194a01f0fec1a2500d86fa07047c2500b848206527c2cf8503653d060a985d9810a00047a085d8a0130844058500789b20d9479e86baa00b086405950038046052227bc5b709ed163628f858c839b08440e65001858e16127ffc48901ae3fc40ac8ffd8c0e17ca7fdc6070dd93fe60758ff784f604227fac4a70952013a7f9c32907760e022f0c48d0bc20572351c159088a184635186109fe3109c06b80fe9fdf08cc11b8bd08bc71b2435785e29fdb08141e180a29fbf11c47ef85871fd71bd4302c6af0c093fa627f84989fcf0c8c24c4f29864602e42818f288b9f173c30846558caa13e27f2c29f03653f8e1378171085e02fc07f4fe1816e002a2fac6d90be93f2e32983128dbb3f2c189410382e6040c05385df8bea1b642ef46438df6190a301c1710226180c0a145f78dba1abc2fb4fdf858e05122f0c6070d4d17362e685e08d47173c35146bf8d7e181e37d86069fbb14d431c8fdb8dc61b327ecc3c91eaa087a360c6191e8e087a318c6c10c611b162e686c48ce31b1c33846258b9e18927ebc205078613e2377c6f10ddd1976352865c8bf3173c2fc4fd5855a04d27b9c3cd0d1f000434786b90b811b860af81308ba31b842e8461d8c3a3dcc1a14fd3849216f27e8c413069d3f3e05d800a9f9b10ec1e54fcb8b96194a092c12500151a5e169814a87db123434b83ec9f8f12347e385989f9312342ce8fc78df21a9a354c3130d52194a7e2c2cd1f870bc41904fc180fe01f44874fbf8a0212627dec6630685246e48b807b1235194632883128c5f18bc7b983409f7708240f44fb39f660c4a7dcc31f1f6f0c5c0f44f5184922eea379c5050a791b5e14d82228d63173c35845eb9ea217aa354c54b0b97172c36b4603891a180c37886a88d2f1aa437886968d0736142008d9a8c6b0b1423684cb038a0e0431a86af0d0518ce31986c70de53ed61318531062616747d9c64f0df31bec37c4fb18dc617aa7d7cd9d087a364a7d6c11d1f571a342fdc6cf0bf53ea614e8e149f4f141424c4fa5862a0c640e44fa3802200545d74fa185e20aaa7b2cf650bd53e7e2fe8f9d8d7218aa79fc3651e7e06ca7cdc3671f3319dc34646e98d4a1ba27c6c2c71f193e5e04286171f2b1b3c2ec46478df6191a7c9c4b709313e462a785409f1f167c2a2434f86460d3a1a4c323069116762d8859c9f1b16cc2388313028a19447c5c6f10c053e262db84f70cab0c4c36286c70ca91b0637886c09f0f1a34372c6cf0dc91a1635f86fb0d093e1679f83669e5f076479781b09f0718642f6c6b90bd93dc67b883408cd31a943344f8183b206d27bfc017027200047a085fa9efb19ac0da85c98b9218ba2e2c62d0b8700042e285c29ef70da47bccf3f03693dde2e4861c9eeb18741a28f738b9219aa2ebc6e30bad16f62de81949e9b092c7a68f629ee319a4352861a9edf19d41b44f6d9ece0d127b5c3ff1ed30d141e68f678cc63d96371868a8cef1b3c33b4f638496088a2f2c6e10bc904e609c811a9ec3092c1ff8f569ebf08847aa83ca9ebb1a943484f5b8d721a3a7acc1db03613d5e1e682231eab1a44352863e9ea707840ca4f518dc618e230ac1930b7b18542de863904453d3e10e8f4d832a3c8431c4f4b843e18e42de861503253d2611982209e8f1ae431e4f4586ce3d0e00086771e831b3c2df4f3f8c5a3cf6352867a9e770de41b34f3987223cde1b48f35868a3cac33a4f338532088a798c0a901253cbe31385bd0c2a0642796c62d03693cae37186628c531b3c3144f2988260f62793c1db1e3a3c960ca8f238c4e3c8637186149e3f0e441a24f1d83b606d278dc1db0329) (ReplayFast.packedGroup 6 0x1b14380511f841a13f288ec049050a043288dc50908b202ec1eb46638cc60d0288cc3510965445e17c911584f6096a889c0950122082c05a51118a8e14ca887c39106c944360ed9108a2170e4425f51098532424a883c39503ba12fa328c6ef0ca144160d78220a1b31ad433b8629072a077486c81b0a20717140d951018baa16fa87fc1d90b7943f617a82aaa1f70fec87cc459017642ca87bc24d044543d61278ac89f9f0c9c7e750f38496087a878c5c5036143be1be8379151d43b611a9068a1d70f7c5dc50e985020422873c6d10c31439627d84b0a1c7054407050e187fe0d0a86fc49d1bb143767d9859aa1b7093c837505b89da086404940638382018a014c49f20b600a424e8d6b072212fc0ed8d32a1af3d0c33190d68aef15dc33e50d986ca131c26c50a987f641ba014c029093e416c24e8d3303b612fc1c58fd106960d3c612835d07f6093c8548a0689930a647ce44c1802a280225fc4c1097e132426c81b10b921af286bc3911e3e42ec1b450d58826433a869c0230161434600a85bea19f112c85950cd9e8e1702865d0cb002a00445cd50cb940e007c4ea50c98af615c41678590a183008c028509b84fa1552840c1b30c7b18f4110505b893e4304840849d005235cc24e84b71ad61424193849921363564125905b086211641b38cb509923ef282dcd590496001c25b90b307f6416c31c8f63218e0a3465a847f0269426e2848327096e126433a86791e8e43241fd909b20b5432600390b308b235648638cb48053127424f802884bf211c12ec25f062e0972863c2991ec5431600f8b988cb310e432c505b9e42416c0ca50c385ae072282dc1d120b5430624e849f005235cc2848323096e126400390bf8896102c8594029805235ba85ec24b13d542ee21883fb216542e61ad8671091942de0038498a16b00745d750b38a120f62858c0fd0b76174c01c50af80221702856c39106ca19d4855cf2b1e3d42961b490a19f320f2a581c49b1605421e85083649f373e641b445db8bb618b2792c68f079100a60149081093e429c0ed9087214a1274260838b072a2bdc84d83911ad60d2c1ae8a071e4a06d41468f9b184a093c854d06f173542960ed83fb07fe12746b5834f07161302843d0810052127c85381db214a132425f81b10c4e18b43598f5d210e1362852c1db099212fc0d890a50c4d429e24e8d72a00f082c0f544c186ca401c33e84c10aef17240d845758aee123c2ba50a59e421acc0ca853109ad42868508678a14707740d850a19eb60f22848c0130b851b3e127819480534204014849f096e1b3c24e849b1aea1404848509384963e727cdcf9b196a406c2189047a08e0d9a848cd590496424a367c49f07f60ffc24e8d6b0bd70ea41a740298052127c25b81d103b206bc367849d15ee17ac6b590911ab142663078312a12f12746ac46cf83b20fec1ff9097213100a624f8029049e42241278403096e07440ec849d09362bdc6ba85010bd635ac82d86270d1606cc14686cf0da619a42f7903d01c2427e1c5909d82a202522f5c4b7075a16942784029893e00a42f581b10c4e3c840ca849d2137092c6ac45eb87fe13342ab81d903ae074c24e8c2515ee17ac6ac469188620da22f5c9911326092c358828f051a0a643488cb50862406a014c49f096e00a484d81b10c4e18b47ed8f5d093a126c6ba85011ab2092c2f586b0a13742640ec81d1093a309457b83ad202a32d46ac824b1f7900a61fd9099069a0d3c84b835d0716076424e81b1140e189c31685d71e42020c0c880290b85426624e8d6aa12f0d3c1d69095893a2bda849c1951f3a186c30c828d1eba1b4436750918496088c31c905b9e563f6c82d8344a11f172c37f508d8c1e192a845c1d90329422679281b0a10f0d8c1e650858d121232841c49f1a69420624f907f893a34ca83ec0210026286a83dc1c90fe941e612d827b01e941de0ec81b0a0eb02a40274f3587263cd41b25073868641c67b383c8a0df03f4008906d81be41ae2f685c0a0d3170c31f821ea0cf171c33e8364a0c700442e342a7854e418a832c21f018e0f22831c2a906411b5636a86ef0b05418600885c2a0bf0f6c1128524a0bb279400a8c24a0b70e2c29a859309e141661b4905787f641561c5834ea00310f41a5834d07160fec1b48f990df53e6e21e8f9b0df53fce16c85909fe30f8c11a8fd89fbf07440d84fbd85321ac22f5c28d0d9d03367de85ba818b0334062821f0bd6037a7e0c3231fc13ed61be83649f1b10f414c83690446190433e491b89e210c480946fb887a0f32378c39306891b8e27a86c509191b6602280b28d9f14d41e68593086215ea363c2e91f691a8e0b786a28d7305c47ef460388ca180a357cfc112351ab60b88f8c8d5705cc7f846a788ce3fca352c5b320011a8613c82588a9b16d42a6454b8b6a152a0a1c171028505060b88140827f05c409f414582e205122ccc5b10b31166e2d8859a8b2f16c42cb409f82ea027a050c175014115262da85488b0316cc2c040a782ea029a051c175014513e62db84f881ff05cc07f410182e604022c1c5b30b05161e2d985868aff16cc2bf45858b66161227ac5b709e919ce35786a08c9b1abc339460f8d5e183a2e3c64d0b8d190632686408be319342f845e98c9a17a22ffc6a50bfd17be35285ee8d131b1c34446818d8e)) (q (ReplayFast.packedGroup 6 0x2ec5d04e4b9c9602ec67152659b2a02e461652639b2a02ec65e52618b964722896c3df2259497e33e910ea4bb008400d8a74a4b7495453852518036494292cc1c10365403e1c5900ea4af167c2bd52558032005c5cd5253846e3a5a918d2310a89494600f8a5e9ecf485c7b38e72a473170c14c9238a49f0854058524d8162012a5e4c3e117911bd61f083df17f919ce33986f48bf317e437b4bc987be2f22925ccb5003a2e2a924c11d0bfe18fa910d22106e5491e6ac801d179d49165f2801d1ae9431601090c4a487008400f8b94a483008400f8ba6a47f116c1b9523d84ee08e291dc231178948e631681b2a46f18b483b52359f2a0212919ce311a0e0a647384f559eaa0f32918c59309b548be0548070a45b0a640d9514fa032453c7b951fd8cd61a4c8fe4b8f971e02dc5bf522b9e564382914c35506813f761268fdc8dd7190437551a78b8e469c34983caa44f10040664f0587d23c128f0c43d23c148960e49212809f193402752238212012a910c0a908f2024290fc20b06414876009801d13b5486e2008344a433076c8784f6d88023db4739521788020d0a90ac3ff0689484e0a58070a4230fec8fc520f8426086403a520d85a207224b2c2c9047525467aa83c892530e0c03b492786aa0d0a492c9271252249408a89509253045c4944927924e25940898948a4170b340a5496388f60dca4a3c2fd09e124764b1894701ae2472570cae315d20e445704921a416253c06a892095932b2456382991581482e06d80d9122148261fc83d4923f041c48f4b39966e08cc5b34abf841602ca55bcab7157e08c459c52078b2614fa55bc233046e2ada902c43d06cd3d967b280dea4070e7c8bdd17b06e5480614f8f1c9647076c5915135846644d28ffc47709d147f61a2914f079947ee1c581cea34711548d18372a3f30d741a651f7887a3d128fac41d069947ce14c90cd1e9147c61208544a3df088c2b282410b2615128f6c29d087e3d5a8f5c29d087e3d7a8f4c47306e5479e10681e8a3cb0e7c0e751e388023c928f0c68f079546be0b991ae8d8f16c4363465582ea1952371c1750dc51aa60b986a89f8f05bc7e3425384ca094a8e3c175238d1ae616386b8a39f07e48e751df896e3e9a7f5c26d1fd516161628584a27f008c89f51c9885e472227ac3c309e9463e238918ea33312dc8cc5183885e460a898c0b922613e3e2828f8ea2c314148b05039864e40e2352c4710d491a8617c86a0a3bb0a2408451db88620fec1ec464d850a0422311c4a30942069c1ad864d0c4547661cb81e12021475e18c831f04b147562028342a3a7081c0f451d183f213da8e7c4d309ed473610491cb85f207a2321c31f063a08e2129c2ed084e0364298818d0202094c32185f2a39309d42a551c7856e07f432d51c588e2161a32ac205078619528e1c43d1ee524a60888928a383092c41c51bf8a0e10441ec51bd874e467a27ac20509e91b8e10283c30dc546ee2ca8534895f153c25751b98a9e12c2838d071068946de1ff9060a36b074404746a984ea10bc35446d5a296166a2a6c6d50a99146e28d8590a367142c2a651b18cae1a6420351af81aa099c84c815ca35b0a74220902d0b2a19ea8d5d1ab174e0f846ba51ab87be0f8c5cd406182e205d403051a983ba13621c0c01900420e024d2c9b304662692860c0b1218202ca2edc5db03693eb681d843f1f59469e2e085e71e8e034408a8220a34b072c3f346e180061b82864c4bb2191468e23d90b2a3430f841e5519f89720dca8cec02300153e1e1e58f870ac5466e23a8370a333167c2745197880209247f85195880209247ab519386a2065c25a46018a9e148a0a0c14102b2181c300519185de056a8c7c2c70b0546362a784b4839f0d741a541cb83960c740e7518b872640628c4c209041a12c28c3c205078613da3e1c27704fe1f0a2efc275085e04042ef80a4a30b01ec175815ca30709d42a4458d85aa16328c0c4b9074e0dba739c40107912cc65989181072a0e5c73951819d0a0e4c73c517f8a1e31aa598cb37165e0e44598517d8416022c058517b88e60d3a852c43b214945e6021810ca2ef10ec824517588ea11ec1ec517388aa42ca8b8c21909f945be1ca8368a2db0f845cc516b859a04a40a551698906121427851678716025c0495165841e0b2c19045e98bd21a4a8b1c4011ed117c607083450be219aa8b0c59f0a79457e1bc8364a2bb0924891515b85ae052a84dc4e9011613aa29dc53b2135456625b8fbea2af02e420a850707a93fae05f842701fd1616238805f0996050c7f58584a2ab0b642c75153851204328a8c023029d0ac620e834e855f0c04274423f855e0c54158423d847e0c6c11e514f88620e2c1b9514da19a088a8a5d12109ed4526191800aa28f07040d84fc785de3f1a8a2c2ef0b35450e85785ed01b9450637c859a92d702ec22c813092d325ac4b4513f8152013289ec1d11f3944ee13a842f0a961b6e27b86c50db544e637286290366132c2b15137853e06d289ac249043d44ce14d8f9ca263104c1ec512f88820a7c7bd504d80464132896c43d0795176e2ed808492d7131c262896aa0c3092c8084f799ef20d92796d0611e5944ae3208f488aef15dc1b2512983c20642893c813099e20327ebcfd70bc63fb2892c12f00ca023a823c43b208d448e8108192a243) (ReplayFast.packedGroup 6 0x3c9219dc4a5264e4c6424e933d067618fc8638d4e8677127419d8d8aa67b0f8400f91e0a67709e412d5339853a4a7299bc29925394cd62508d3ea667127457f5331880609342e08f730bda3d1c070811721ed4c4e1f0931320814cbe24e8da4a65b129424e84a11b414cae004800722b14ca62529327893a368a992c4a11b594c8e0ee91368cbb13cc26c433b87c2007c24e865d1eba468482083c908620fec1a6835106760dd41b884bb1b494c8624e8d3aa633127498c531f8d26468298ec49d2637129498ccc2d016e32f27a9d0211ea53eae7d58138a62f11fc1ce834ea62b092c7a953138d26007c2e353119a4202dc650465f8d26197c8d083c908620fec1b8834d06ea0d4419d530f893a3812369c43b23761b4c1e6530781fa037a97bc49d19113d5e24e8dec9c9710f414c8f8d20ae3d5a2f4c49d17690d1e1a38e4b093a480c2f484a50942283c97b8da0a5e336946008d9e9e0f13fc9784d95893a3652725d307068f12741a38bfb003e034c05e810f261e3c1c6fb8e4b05364a72987c009000e477c7818e4b260a37da983d307094a247e24e8d8a8bd32fec1f08347093a03f42f483f7047a247c11882351b414c1e983930f17f5247e069802701fa247a987c01f093a129477c8da48bd32fec1f0801f09fe153c97892c5044a0fec06785e907914c1e5fd83470012001c8ef801f093a4c1c9859305261b12946a7530b893a4c262528d3aa60f12742528d9ea60b09240ed9022a5ff00542e152d982a60472902c4a51b1136562528d94a14310f48509204a53b09248a65295853a396a868d0d10b823dcc2fd8f47252949a6142810a9e2307740da4ef98876347e2e38f730cfa41625fdc4a517f530061248aba97f712745d14bf3853645325bfc4d50ac92aee14d9286868f12741a3801f157649a2573c49d18012aee1a3801f15762b9c00f80210036127419c84a117560a7421f90411f0e1a342d986b90bf6046a573c347003e2aec24e8009000e4b748ef92d915ce0ac45e2838b05322fea573c49d16fd2aee24e8b8e92db10ec14d8f7a868f12941a344e584620f848f5439f83b644ba1a3c34706d712746ca43479f3212740048007068e126428284ff073e1bd41b583f58d1e41021cfc0b7093a347a1b5c4a11e210d1e7cc82b1016e0e7c24e8009000e4bfc27284b907420dac11f8ae715760f846d2829d087e25b41a383f4957730045e292b315752b9e6908ce325662b9a272c39f1f324bfc158841d016e13949824b55887a40ba272c49d091e0e2c25e84e5075a15141208bf3253a3be472092b316a92fce5f98f8d17894c1624e8d21171e344421d93038d1e468297fc2b10716002400392dd23be4c0c97f4d1f8942347a981c49d2606390494e8bc4a607127414c8bfb253a362a5fdcbf317f610f4980c1db1ef54bfe05b92fd893a32f2959c29b256532ae2508caaa577076c8d3c29b203d3e6624e8c2c999f0f8421d83cb20c61a4a4afc5c9253d0e7e24e92d91882333c6fb82b1016e127400480071f320e7c24c84ff12be0f848d391eb046a380a8d3ce11046a469a4afc4a117710e7e1cf83a106d636e47038e01162608fc0f6829903ba10fc4af4f998716002400392bb093213fc7cc52bb8716123c7cc8bb507c24a746fa829d087e47ac2a78f87044a4aea620c49d18814bee21e8df49f333e641f0929d1bea37c4896c23523d53e665de8bb1177210fc1b48f9922594b6624e8009000e4b746678df71bda2ed462092d92539333e24e8c41016e333a97cc0a913ed4bde0048007068e073a97ac29f1f0143ce32090f2a583093496052f3849209346fe52f187e24b6a1a3c3471fd14bbe0a992e9a5d217027dec1bf1f794a4e0a992930b810d1e24784af0a9e0d1c976c4810a7912be2a784af096a4bae10b84fca5d317b407052e783ba407a95ac41d25694b96201895121ed4b8e27f92daa5c3167496fc15d0b9f173c38252dd89763e9a96dc54f0a494b661c582b0a5af153c29e52d583b244ca969c44106cd4b4612591baa59f0fc429252cd875a073a965c29b19ad4b261d081cea58f093c0c952c58a7a4b0e240834ea53312ec94c52038972480a960cc1b0492335295ec57d25794afe14c829d1aad1ba625d86e8a57b08942934f278532092479352bb8afa148a78ec249204517162e28f1ca57308d46c152b7883a413a95ac4850a894ace2e28f80a563092483452af83c2021253bc01b14ed4ab611a821ea38f09948e352ab82a60a642ed52a9837e06c2953c3e917854a960ee8f40a5470c6c08452a188220d3a924d24904453f7e0db8fdea53f10f4349867d20b21bea94ec43d06d23e648d0529b88b60dc291bc5c3246d4a5e0df9296a533113c946529783ba43c2829c26b20a54a5608e80db04454a4e2fe811ca5230d7480046d39eba1b4a947c2991e394a361ce8372a51709247a95289853a38f2943c1db0b794a160df922ca50709348dd517b874245ea79dc43d1e754a061c9902ea4ff006493ec01d14c13cde1c98f36a4f749ec05d80b9180d49ee65d80b7185549e66b780b9184949de1ba904ca4eb309405b8cb4a4e702ec05b8c72a4e32de405c8bdea4df313405c8e26a4db33f405c8c0ea13f074484f46378b2215ca0f1c63703c5472614d81b48bef47242fb8100a4d72dc405c8ba0a4d32fdc05c8b7ea4cf))) (q (q (ReplayFast.packedGroup 6 0x197c006917b0ac2008400a8333093a432c0f6832500163b9c6cf81db06ba1ff232fc587094a197c25d84b923ca1274978465f894a197c5da917b240647aa32fc4a50cbe480c5da465f894a2ed45cb83e122f61bac32f4ffd9ffa056a375cf770dd546be17391ae8dc716dc37146558b6e19527e3c5b11f8d449600191248dd30c94374522ba4824912903d27324d9468e25d91a28d7316cc35c51ed803649528e7c3b7239d41d60119074a3d74c1478e81d91601479624e8d4e89af16dc2d884d6a0bf078478e4fd3810a10c479dc28d02a204d2773c2491962280c57991f924060fec3758d510c3607847ae85bd079a0a3423f843102693b960ec8f1c9c9711441b94de78152413c1d6847f012136f624e8a0e99070c9496e4beb83b23f4a518c2cb05551bae579928b1aa115862c384a5093a320c2b0801506720cdc850801f17d634dc8f58e408ac31bac2b08dbc866b478419a91f68ac31bac641849d0ac237b499b8e408ac3158406992068ac315842528d43266e355a375cc83094212943758a311b1d1bae25086ea9aa70fec8f64c838b0e320c24e84a51c96379c2508dbd1aa5379e641849d094a379c725c015141d379e24e84a51bcd158621f85609bcf379c725849322f64c5c772933715e2480c0a981ed1dce34f2725c32525ba4afc94e8d3a9bcf352499b8d349aa74cc49154c839906034c12e813b094a354c00683390666379c1ae8e4b049a20ec8a44de79e7636126a9c4a50942009c6a98c831b7b379c9988dbc9bcf4cc48f24c83894a12742508c830672379c82f83c89bcf1a4c3208de69e670a647c04de79a76353c1248f329aa7034c6a98de69907320c82fc3fb23f235fa641c027190613fc2a78d3b2562417c7924c8381a6354c64151ed887e3dca79dd2e505323522725c01f177600841248f3b1c95434621e8f009e77008491f4dbd81a6097479d8dbd053247b46f9843d21a24a4451351ed853247b4218843f1c2612ec8bd837324062c641c592a51c1547b694990d116324b245134f3ba66e47b472385c70cfa3cec72c51eda66e092419191ed1cc212ec7df917b262e2ca40a98798a3db4cdc124843f053a47b494983fb0cba2ca2725cd911c96355291fcd551e4e480c6d451e59bd24cdc71d4d53942247946a9522b9c1e4cdc72f52078a9e14148e191e107f60f6c379854125b6168c13b8258946310f48e185c707f619f48fc8f3b1462434414c8e569463289499b8a308dd7034c64145618ac20f6c14e86eaa3d70a6412482230c7e3d741e483fb23f2282a8f1c35d095d453e2a791609dcb480c0f68d511a5e3b945794d539aa634fc7938da69dcf07743c94ee582a607843c94de79b060084641457d88f615122b0c54f09fe0a7421f904123d61a3434982250dca190430082230afa0904903856097f7054c3d846eb89fe4b6c6f382250afa0884375856292a30c94005465d87420d3a09ec65d068d04ee09d813d263904ee24e813a86630ce4199907282770cc409d8bd3003e0f849a9413b86622f4c9a08e77003e04ec25d8009000e453c1ff8fa71d310cc65fd83e1094a0cc424e801f23c2362a198c4a5093a34ec773849d1dca04ec25d84a50012001c19889509dcf12749864ee5894a4d0469a84a52682352409d84bb0012001c2508d8322b23e9c6c0910d1b0925467d38da286630ffc4a890c7229e0cc49158638868f3cac7908341068e06425c7c3ff229d04f69a2813c95cf12ec94d45e9897648fa09ec5872682489c24e8ae7027a0f849a085e895cf04ec9a08009000e477c24e8e351dca4c146f145e9a6323b9a2c3cee90802161c792428b83560a2a09dc13b171e17a424e93108c8f191c15245e98bd22b9c00f83e123c52b9e5c78ae6978b14cc1a88547096917a62f48b8f978a007c5c75345803e4d0424e833906663d9c5f74bc5978a04ec98e4bc5971e0f848f184a526822ed624e8d7e81bb05bc0b980dc971f04ec24e8b8f093a2f4c09e93450c7e12745e2829b044609245da53458cd23d7490b832f1ce504f69a0813c827704ec252932e92a30ffc4a890c69dd30ce41998f668c67127470345e9a6821274774413b8bd218cc24e8bd30942127425283e102754c4e25c8fe88c674d142f4c633262617a2319c63326c610fc2529361087e0a747b0850b1752127427f935f07960f6c19c8f879f0e1702300c4ff0c012f1624e8bc4a6bf0a7434686930bf61b949af85630b661ae408d53658c0e05729b1c4a1087e12945d39361803e4c0a9afc01b0b8d4d76250849d1cad36ee2508dbaa57b12747014e3982d202426f3c4ff0a9e1482641ce3919064cdc6f35227893a39da7c3cf470dce3e1c1104633a68218cc09e4f87a57a158a319c3e12682129424e84a1027638d22c3c32f244d04f624e8bee827710fc820829f0d1a3e1c2fd86290272046c89b81b3027a04ec0f985870c6607129adc43d1c913b7e21f8edea6830f149a053598c3644a2369c4030da54d5e1f091e0a6ab12946ae5353a3c23a0a9a8c4a1094a35929a7c43d06d14d362e28d36a697171c94f5349842a02ca9a3c4ff0a9e4b12369c24f0da54d1624e8e1ca68710ec8d053418676129499fc49d1ac14cf63758564a0ab415480b433b894a0cea994d0cd218d0cee19d836a868f065c88c433b97f60f8400f930b068e0cec99493198806) (ReplayFast.packedGroup 6 0xc3c02082fb135a05cc39e832122a2049a3a0c17302ea19cc46b4127824a049c105820900951cd6384830f008200f44d68241063e0c6c13c873522a2493239ac14d0e7a057c39a473d8242053239ac735010e05cc8a88489824a049e093848900151cd60b9817511b6235446b804b02ee00344d889828e1f236446b81af11b91c2602081ca8d430c7c0e3430f861e00f2339c8e7133a06f44bb4041807a0bec020827b0c6b039c12c430f81ce3fda020c023007a05cc0ba804101521c240258707001603b424186a11e610106011803d05f626b40b9804100d202bc035935f0c6a0c840a382db02da03b423c8483024a0db433990d30e76472c187467382e61d3c3ae873d0eca1d4c2658363137118d64d6803d008202bc9af806900460bec0b98635023e0494339800b03d2049a339cfb9091118d6057802305f626b40b9816d01da472c092812721a6122639d830f835e1cfa093c73d035e1d02092c7470e92002a020c023007a0bec4d6817302ea41ac02588d7239a23640d7935f11b900f60b9804102de05d4469803d00d2243405780a90c6a008c39a8733135a049448981af2396243a01ec16f02e6010439a87330c6a26b41878489121a239c01e8127059a0b4c4898911035e243c9b68fe10d41049e4d68635008205bc0b9830f0912243401e87350e6604944d68635008205bc0b9830f0912243401e817511a61cd43998913035e243c072827704f224444858177024e3f3c09a899b027624f2244c2d7038d00f60b7817302ea234c01e890b007e24540019151059a0b4c4898135122206bc0bb890f22fa245c239891906920cfc4ca430f82ea05bc0b9804111a626b418e82110416243448781af1226454431a816f02e6010439a87330249039617c921e8083010401d8791061e09ec0b78109029e039416b8940861f09ec9b18041008a010c3c88ff9135a05bc33982cd0912252c4a78949035e24fc8be894d06920c3a339c791029d122616688e702de12249b589348913239c0d7936b02de24dc499893b22fa0d2449c830f867e25d40de899480831e447fc827b0c6a26b40ba816f11de053c16b82cd05b60b4c47288eb11d20c3c084848900820fc447190f902ee26a414d898c891305bc0ba870f0e1a3f82187c16f02ea23a4479870f0e1a043c244830f11da14543ce812711e215743ca86730b05049e093800a8f3b05bc0ba88e911e623b428a8041127a238c0bb897f13420f844cd85030a4d1e56244855d078e11123c8c63504f6008c0ba816f0f221c343878fe102111e4631a827b12a61e440a389ad02de02bc7e2832105f2250c3ce81af0f29250e0b789ad004609ec08480e520861e6c0d787928f2305bc3c787911285254e31a827b02ea05bc034870d0e1e250e82181088c6b18d40b9817502de052401180a911a6250c13d894581ca04224a1c17502de1c34387800a8f531ea43d3800a8f431e7c3d0800a927b25cc0de899091cf06fc0e089708c6b4d4c4738045008600ec8ad89ad0292014c057806b127a18d418a814a92831e3c3c8800a8f371e6c3ce800a8c6b09ec7e2848b062205bc120832105b60b4c4a081af0f361e744aa8953126a255c31a8948928309ec0b7878f0f22002c0728258927b239c0a480af22b605bc0a5831505a625040f4893c9283052c9a988e7008600ec0a4806b015e014c022848b062205bc120831505b607a43ca8943128224cc3c9893f128a18d600581770c6a03944c1832d1361239e0a4817502de008c8ad88e5135a484c9058315063a23ac0d781e911cd4dc616682aaa6a705cc0ba816f11a64d4c16b806902994d4e0ba816f02e6234c4d6890d26a6244c0d79371121d4dde10581e8a6eb01a4804537380d605329b8c20b2395434e05480af21a54dbe011803f007a4c64259506b809609e483550d385f605b407690d300154db6485936b82ee26729b4c06b070d046621e8118a6cf05dc6fd536385a608e29b0c0ed001541ae16b8321041e41aa9afc12126a70b347d0506b8422012a4d8d06b01b926b64d8849d135923860b9817102ea05bc47a803b11c14d16175815aa5f7005c2dd4fc384ee3f0a31ec2990c7a48b2896c1db032143ae14c862d0c7e48b47d7c185044124861f1912c8acb405c2ca8564923b248448e4dff95ca2d4c2208b6099fb33f4683cd07087a10fc75d4d079d8a11047584cfd9a0e33f421d8cfa9bf733346618cbb087632e2666cfaf088210fc6c44ccb9c1a33442208dee8d6f1adc6ff8ccd088237aa35bc6b7087e10ec66546b7a5f6335a2b2c5650dce1ada6eac6b3202d2ece5d98dd51bb60f8c5d74bb39bf643ac5d94dfb87d20f846fd5341811e120c0495331856a4c7613586cca6330864058531785f2083419040cf81fa0044067530da61a1482988c885234a1314441530d85aa08e2978c2fb04b54b962408372a5bb148c2a0923d85a648f296dc27704fa148a6dccdb9093e34ba964c23f055a0bd409852a7859208e294dc4a51b6549b623e857aa4ab0a746df524588ee0f62920c819103a0cfc411523f825e11e409951eb9c5607846d94ee983b207746fc4811901a1f6426288109dcf0f7c95346eb83b2078470f40999f2a026232fc13b0cbe1bac249800d12a1293e24e8a4e93bf12744ef46eb8cbe3ba432f801f00421bac9018b9c8dd7197c0108bb50276)) (q (ReplayFast.packedGroup 6 0x125c0038493069e2d440ec816b0ffe0e5477584f10b4a11dc77883d9101610ec770416b9f96251c1a78b5103b239f40f68fb902d609746428249108e3fdc23c879901ae04243a24ff79cfa3f2c24b800709260f644258ee108763e74778828d0b4a15ea4a3c497000e251c0e881ed099a41ac0b590770726416444583d91fee10047a2507796762c145698b4900423c72835c1ed092e001c24983fb08e611fc23e84e9041a07a4179857b026a2dbc1c98f370f4a225c42c855f022e34b25b7cfcb16de267c576416b83da124c7fc848502d641968f384e89fef3f2c7488ff71ff205440b085db053234627fbce9104ba3fdc64c5059872607447e5843108ee11e47bd8369112e3d9c3d282e10cea19f42d8859d04ba175c79085c90e0a20fc0418191238e41da4a3cfcb092e001c249905903b2076c59d8b6909e245a42d2847d08ee251c5b783d915a60a6c5af843b2329416624b800709261ffc1c9839116d213c42d2847d08ee2dbc1ec880b08762d7a7c2cf851aa940262e7859ca0070a7431a4f4b84623d2a321c643061207aa5e5c23117953fe6003849301ea3d9c07c84f104f60bf412d4ff7849220fa7e5cd55094a38ba7cbc847067e20ea7c2c01d1795251e003849301ea03e47b3827b012a096c4a38b689ecf001c07a911701f1299e6238c5b1866025404881d11a12342c97c8a669e8b346c6194f3f894632a2782c497000e0f5423983d69dcf125c0038edf88163b6e480834e9a37129463d4d0b833a004c3a04d09837a00648784bfd82a2316c6368c33092e001c23c816507b2306c64c843d053204742ff90ea97ef00c40178819095a1efa5ebc0cb018e1cba5e4c8cb114e14444184bb9892e08f4140930c961b001c002886102261e6a51bc20f0359278643584d50ff526e600389b893b312846ac49b99bf625d409949b5861e26d24dbd1ab1ade36641f48ba0936b35a495f8cc29363070c1be91a4933f110414f8860933b129470a499ba47638724cacee71c4e0f8c5df4985979238b24bfc62d0bfe046a37ac98512fe1bd478249859d7a3b241f18be093070b6410981c892ff2f8437a8bf692f325e4118925292f32f4c1198bfc92ef001416581cb00e608440e44975800e4b224b9c3b306c60e624b8c20703d525a61ae91f492b70b2c0994957a396202a4aac4a5175d00de0ce8013006d254e4a18d4e929f41fc69d494da6b6394a4a5ccdf087633824a4c00705924b224a2ce6906f63a0a4a1c49d1a8d23de47b8ce0928301240d6405980ae01643f3493f894a341a49ec2ad024924ee2528eb2927312745384937953a129453c493597062ee41248bd684e709cc2a54933840a029248cc47d09e1245e23a834e922b1b3c489c1531f2d236e07a88db01f124460af80f4921f04c416682ac921b3f4423a9130921706547c180e0921318e43459064920f0b6c0a54905920a2814508823513a924164828a37046e2762482c23304622782481c505096e495a480c47507b123fe252849f19fd23f624f8cb491f723c465848f9894a389a47bcd1b053633c247ac1d90bb523ce4b4895a91e3129466d4841907e210400548ef897645ea476c3551ecd23ae1c9917691d33dd40c8486f90da21bc24c48e78b620ba47e548e582ca444a471c3930cc523861ff8f3491bb057c80e80f511b709ec08648d78c8247f246ac41121f11dae2e3867d0ed60da2468c43b1ee50f4628483d08f3b0e4481647958e32063438a479188824a4a3b5c081203d1d961aa8662813302642df475d803a41a23a9c37b1e891d3e0ec87d88e930f84792461d8c3a06523a0d02103211cf600c81bd22051cd60de8f3e891312247c0473185324532387c23120d11c260ec91088d43004c8664673833a064231ad0cd044113be1ca81dd202d122e1ba8f8489133c8c84543599eba3cf482c83cc8693085405a4311961e2c541c88b0c861f0a7c14d8cb286130c5c0a4c315047104ae0958d091dbe3b6a095c12b1dc61104685412b887a10ec687403f8d3e111a01ec03f04f600f417d8634824f0cfc1ac40f1867e0e6a01ec16f02e200f401f88e10ed21dac13d89450015018624583110612133c36a4041a242166a01fc03d135a05cc0b8817502de23d446882fb007e11fc481804100c212140b684790906241448080f1024e23dc03688ff06da0d8c4c2812b069e26d2095c17302e21cbc2008fcf136d049e0b9803d02e205bc47a803f05f601840b689ad090a120c078817511a202bc09381e911f1049e020817302e21cbc0b788f50e6206bc47d812b001503c60b88173120224240ba88d1263202c48048907041623dc26784ef12f206f44cf4061807a00fc0b8817302de23d4020872f0e624d82020c17102e605d49b788d0807f05c40b9803d0e5e05d4468816f11ea1cc44d680a90112240402080ed01e2002c481800d007e23f41a4833f12ea26540de910100c101060b88173007a05d446889ad008223dc0548672808305c40b98175007a2344054804106361a82020c17102e600f40b788f505f6096201ec03d0082049c08f8148824f48f4020803d05f61cd4093830f029a057c12c430f824e1cd4384830f008200f417d89ad059a09640af87410e120c3c01e89ad02e6021c8018488824f1c241878041135a05cc0ba8127063a0b348e580b10e1d049e01e87350e12) (q (ReplayFast.packedGroup 6 0xc7c18b84f304060edc3df80f71046036435f87f709da06342698c428d7f01e40f58087099a1e5c27b82e70d7e05723dfc493063e0c5c23e847f09d207ac04a46578e2e20743fb8093031a01fc4e045f393b235922bec73f005e1c5221cca19144a08cc5004399850e15f43e585510aa60e64144873702e60a0c3df827d0f82001c249826122fa129c3e985b7076e469407b87cf1dd6109c89881010a6217cc2fa87d70c0e195c23b848506e61f443c68c8d08720b9c0ac51a58fa61f2c39b87c1000e124c23e847f0fae13a4079878d099e03546348c43049644c28bec00500a224122bec283050e1efc2a9827d051215f2646cc8d185208cc631515b93ca27ac11989f496731f4c38887cb09261f5c27484cf03d61eec049807f16722c021ccc283050e1efc144873704fa1f042a98497000e15f42a88399069e03dc3e78eeb226214c43eb847707b22ff48a8c24b229b31841ff8c648733154c2a88287051209f414187bf0afa1f2c39b87c1000e124c18f831708fe11f423980f30f1a1f5c3e880d505ce0e643e384a70fa613a42678ca518d210de1258c42873316c43c687cb004e05cc1a8842d00620ed42598711200a01e404a815d03d61834303860f099a1a242dc8703228a10dc1cc457d892e12042be87370f82001c240848308f61f5c0798ee10f9e44f6298913198da30cc1198ca8a24300c43e34a27849a0924513511780661d2a880c375000a06dc0bb805b099601d453c50f19096209c10d886093e300bc01a871c93c727e44f889e9133e278a869c47d0ae1422e6dc829b145141fe0888c0ca0ef1eec0bb87d8a0d70cfc095500b8492092c5c24f7d8f8200d441d4eeb8f8203643e74ee19dc2211c06a87aa9dc3035c06c87988eff1de43c0833f0ef91d3606380bf0efd1cbe00380050e8a1d0c3a687550eae1ccc092872f08ce2f5c17380db057204440a0446590a620c43b188c10f6e21a43c4846505ce035415c8111017e050268cc08b1f7134363e0895926ce212a5fecc3b188e0ffc61f49b98e6e063439f49598fbe01a43ba476d8ede1dcc3b6878302ee26e2161c2b905860afc4ac4b6f88fe03cc20f4b51852a0a6414d85cf82b2173c2cc49478b6e080c36645d38a2209bc2a440379f96001c01b838b090611ec2e98b6f075e251c07c8ca503b612fc64f4947806e2dbc1d784750902120c23d85d3128e125c00383d907163f2c120825d16a203d40ed827b1e12096c7c682f1026a34925b7c03708ea1204241847b0ba6251c7e58497000e124c5fe80f901ea2d4413d81d904b60bc409a857b16dd2ff62e98f4496a3125c003849304ba03d47b3827b04b60bc43fd81350af60a6414d8d2c928f001c4a38c6d152703e4533c0f50bb70bc488a45d3806e11ec241848108ea0e2c7e580d304ba299c5498b510ba62cec73e894707520a340f685db100e036c3fc4b5183b2076c5a883a916d12a4e53380d304ba125c003803708f611d41ec848309023f2c54982490ba6211c0ec840116bd2a4e5338497000e00dc23d847507b2120c240838b1f962cec4a38e9103b20a347be921a94cf125c003803708f611d41ec848309020e2c7e583af14ce2a4c4a38e911d3e0a3490d81db1ef92a4e5338037075e034c12e8497000e11ec23a83d9090612047e582490ba6211c0ed84011e11299e01b83af0756120c24084751f9639f477581db0ba500de24b800702d600dc1a78a9314ce11e4242816902ca0f6412e8bfd0492211c41f884b1a32343421e8ee09a3309247e5849308020e4468c8f09053244f42784bfd82d6299c0b4803717f9299e01b816b012a3d9c533803702d602547b3825d03a202441058a9300f23f2c00382490f323e74170828d05320a6c0ad860f0e06166442a8477060204d40f585a51a592a4e0b58fcb1ace41ac805828d20ee02446848d0b152602a451c5077892e124c23c848502ca15ec83b506b892607440ed809522d23a7a805c037069e39f46b3816b1f96001c0da86271e4206440ca8197033a090451c900b18da05a407c500b9f9606d43138f2b1ace125c003800520163a441ec844d089611e411f885d01b61e6a805d2171a120d4483a8a92806f05ac239847f08fa02540e880370ba63a666b38a4d893e3a624a3c497000e124c2bd813520ed174e069825d1f96125c00384930492212c3cc88551f3a0a342af81170af604d4696403782d611fc04a81d10122082c23e84731f96125c24989470af615c414682f3059e06d419086270c5a18ac2e98f211eba3d1c533900b012e11fc1fd8007081e03cc08280fb05020a2452680371ace19cc51c4a4d9b3619cc5264037892e0f2411083db0a4a46ac01b8904928f11fc2398fcb000e416409a894720ee32b4696840f05323c2c21e8860a0b3001c11f82f3121d251e23f84731f96001c09a899f20ee306c14d840f10c210ec68c416b9f96125c0038493128e05ac239847f08fa41640e881ed09d208348e581e905e615ec09a906b20fe267c6868419183541fe7788419195941ae24b84930af6001c09a906b20ef3f2c751899f19ed41ae24b84930af63f2c124884b10aa20e4264855f1a5941660b5847d128e3f2c24984f120d62d4459d8b690832076c82c506b892605ac23e84f1128e3f2c0ec87ff072a3bac74f841920b33d1412e8ff784921fe20b5c9471f96) (ReplayFast.packedGroup 6 0x14ac2cc47078a3215522e9c42b0ba51b86144810a8d971b847f046c98046413416b80728d870a242aa46bf8a62166229bc5370aa916de2db82e3099e156c86e43c3878624ca356c6bf0d5a38d40e18a888d7f35fc53981c11a911ab60df81bd154d1a3606b81008caf141c20683d88c432c447748db68c0b07840ed8b2a8bd70b2417983208873102c2f5439987224c02141cfdd21ed094e21d829b214a0f2c34686290dca2dfc0da41a3850e0a0c13e8289000e125c2a98399034611d4241848108f61b1c1ec82530c0a1d147be84a70871181624b85450c0a3b8439980db0ead18163028621005e1d0c3b3913d0ead18863968725227a1c5a302c027063e346405983ab0c0a06740c68c33102614c4403460597fa307c61b8c450c0708cc4114439804e125c2a28493063e1d1442a8847109e3b8401787191a3202cc84d87f9075613445fe819d185d094e2a9827d0346120424b847b0a8a001c23a83d905121b1c2418399000a124c14382830872012c0288d19094e0fbc27582530e8a212c42a88470ff2213c4218ee109a20f1c64a4253892e1514129818d0afa1fdc40988071dc244f221cc60309ee10e448e89e68c071d1440a8ee122b511964f891170e0d0b0e1268f50834b38241198dca8347068c2a98005050e0a0c13e82890aa21b1c0d282c3094e014427b890510290b0e0d2828904fa1b1c32b855103460e642a9828705060b0c23284f78e5642f44fb4465863e195c144827d05060a1c2a983990346069416180b3016a098418d8745102a20fc42784f7010e180a161c6c7092e001c249826106360c7c18b8605099a13b42748fb908fa11dc24285a500f202a41ec83730b160ab40e383ef070a04d40a5876d0e5e11941618ee10b6618943108815109620f46468363107d189610181fb0fdd188647391af0f6518160f5857d0d5a13dc0c6880d04060edc30281a70c421b0c27c859103922042302c18d0fee072483b44f7902a213c3fc8203239e1b2436586050c4a069c0bb87df038e01b40298959107a0afc05f846f028906960d183990aa60014143828304fa0a24130831f062e1afc40a883f08720144253884f04060edc0d286210d8613dc8e784cd03d61fe235fc6570aa2068c1cc8553000e0014143827d05120c6c18f83170d7e01441ae84a70f2a2dbc1fc8f048f7f1ffc44884d1112d1e563ca8497000e124c3df81eb09d211dc2d2837307b20ab41f781350d6e2ecc44e47bf8f2a125c003849309da1efc23b920904a51efe04a8497000e0014249837307b20fbc5d9888910061ea404083108f2b125c003849308fe121423c84e907b207ac129c3ef17661d54455880304a62262363c00701e611fc07b46bf800e02cc50c8a2713ce05a407946578aa2068c1cc8553000a0a1c141827d0512012c35f8a190872205432b8a271f7238e44f346bf85120014143804b0aa2068c24b8007092609f418d83170d8e024435f847f090a05a40b28479094e0d3c155837307b215ec4f1872b107e20ec423906b10951cae513824f14711b1e1cc827d1f721e5413e83991f721ab41448287000a012c0d1855305061b1c40a87f900fe27444df823313891b1e48286568d5b20fc0c687fe8afb26e43a241a387320a1c13e828903461ab43a287510e0e00cc3a584a70ebe1afc7dc89b90af91afe249831f062e024c04881eb090a13a22bec4931f7213b42be84d300fe2c52356c1a30d7e0e642a98007092609f4144802f13e21c643908551094e1cac356847d08fe1efc274872d01e61c347dc84cf01aa15f40c68c428d5b00bc38c8497000e0d3c07b872501b244c4298872d08ee12141ec809117fa3ee40c6857c89e7105c1a741a3863e009c05986bf0732001c0028493050e09f4144826106360c5c0d184f30d5a1d143a883b70d8e025439981eb02de133427487d10b4a24f23e8c20305be0ad47c446c7890a1f42356c31f004e02cc0d184f30f7e0e6410180b50d7e154c24b800709260a1c13e826106360c5c0b98603090a059423c808705560dcc1ec857b0b1620ac35689d9111e22bc40588c309a61b1a4ecc6b7033a37ea356c05310aa1fe44298d0d05da02fc356460389e61efc1cc82030b6e01e40298553092e001c249828704fa098418d831f062e02540f584cd09d2169423b858b055a0dcc1ec81351056239c41f88470f32212c68683b7084e180a473c1730b6e001c00291af0f4a1e6c1db82df1f1120ae15a82c110d11e86381860f2321068e18f8027016601e435f83990aa60a1c13e828904c20c6c18b87a10e8a1d7c41587670b620ba43e880950e6607ac0b784cd0b2207243b1873b058205dc0fd88e70d9a188437c860703461674127815c8fa3125c003849308fe059423c808705560dcc1ec875b137215ec35b47a18aa20c7c01380b30d7e0e642a9828704fa0a240b980350fa2129c7be87a101b2035443a847f0f3d1e86415887b05d216c41a58497000e1e8404a87fd08fe05a423c818d10ea0f645fe47a180f2001c002826106360c7c04387a10b2207240ae88790fca181c16081fb0d9920ae18f8317090a02543e9c4e103d51f4624b8007109e1efc1a780f7116603648988531119211dc1ec8bfd033a092c61146bf804e0e64141827d05120c7c3a18bf7006a1c5c40c80b30d7e129c41546bf903a1d0c40a80070926))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc443846f076605040a185b900ba1c3c4c5413f892e04fc96b8590827f15b443582b90b120b547e1883500a6178c09f435386a622f43dc886b112e21ec1708111067e108c0ac84090d32182a1a9c47106a6215c236879e88e31eac42e846d822211aa1a9c007000a108c1a9879b0f4a0b8c19f896f0b310d4e211846b1fba044437f88590d320cfc20443298926125c2b88329089e0e0a194c4970a8a1bcc0d184930ae60bc412c80d30ae214a42ab87c906520c74155810f025211b41a9846b0fea1e2c2c288ce88db1e8c443846b85de173a194c329099a124c24b85730ae2151417881eb09fa11d41bf4453898e132c463437f8f7e449c26a84d311910ca624986f30346125c2b9854505e20964194915710360fe2194c5570de6124c24b85730a8a0bc40d1825901a615c43e4832906fe11ac96b81a30926125c2b985710f920fcc4b2845310ee129c43987e510f2206423a82cd0ef2032c02f84cb0a2a1a02235c49725ae155c3798493092e15cc2a282f10346096406985710f920ca41bf800701ea14a41f7846d08a60c7415982c9059a07ac8a9846b0966011423a8471217a1e3c3db878d22021c32235c1a3095a45e4235447182de454c1f785290aae12cc444804505de11d485e8b3904d61894353437f8346125c249886f0f461f9c44282c50f12142c25689650e450ca624b92d706510d4e3c787b70b0a1da2194c3f90de6001c24b85450346124c2b982f104b203d41a983510ae214a42ab846d09662e0c2468fc5035a11c4021837f0652220c1df86e286ff35cc2518ece86530ca41bf88ab05da200a246c1a922a511b627e831d08a7114c1554353800a0d4424986f30346125c2b985710a8a0bc43e485290aae12342a7886d06423f1451c8877056601dc25483530e46112c1dd832908da0fbc3d38fc7115512361a886f30346124c24b85730ae2151417887c9000e096407a8557103621b41908a39056621dc254872308960fbc43e8fc507de0eec2369153004e00f41ad8671111216c424648898fae22ac3fa906b106921f62148423113121de23a919890db13ec25982091111206e24b92d68f9328c409489768f13221c44282ef228a1bf438186ef0c1e463c0ac877b021e4dc21a9c351069a0d4c21186ad0fd511b6236846f0f111c8e3d188870f92206c3f3816f05de09ac0fd86a68dc721f43d191c5110d0456586811502221eba1bfc3bb0652226439187a7113e22ac21181751fba3f24380837f0d8a13d2235c86d0fca21cc38e877910ea21dc2358421098e1b8a35cc49323360ec2340c1710d72229c43c8895110a1a04467439b867e0e6a8ecc2f104b52b365648acca38f02040ae51c588523f1a46fc15107f63b8406d874491b31e2c3b888110ef9165e96f859691a7100c12788468d5f1abc46f88d301022362566cacf15a22b145668399158d46be2528c6ea35730ac2528c72a34b477423c80f8a30f3214647839315a52476298891d126145f60ff83bf09f1456e60e859f183145060119148a27b078448a5117a67a43da86eca5103822bfa6eacf1103ba375431350b58a0e0f627d5c43f1f5641027f2cfe5053e25fa620c3550722198a61ccc411871423e92190b51a65325e05493409707082417c81ea8427084c8dc4b7d8496064a5bdc405049e4762497cd99046a357a1f4cb7b125e2e121efc3df170631e41f08c9687bf0f7c5be83e918e525be37f869908110f7e1f183df16f124c6298908e925f0ffc5be492d872625b2238c93108e211a4235892e88e324c4496847112dd24c6233846d08de24c27e4c5b11f91146e16a851aa17b20d440e8797214320443fb500ba0ee05dc3c787f50fd220461758810818302fc060881e9c9f402c5bb483b84ba21ec439881910761d2c43a80c701b214c45c24681876a16c434046a78b624372340c4670852123434086a6932b076c0f08ac6930b26544c28e4ea11f0ba42ce491d923a101a835c177136d40f62d882e322824cc27fdc5b10a623f227eec2ef0b313f0e22783869f6f11d423c80949f5b150423e853e9f27000c4944f8989fe153c20d85409ea30d74515493d8d9624f480d4eeb81763b762268656823305c40b781189c7f08cc8344db7833a3d2a508c4b7233213c410691ca939b0cdc19c90a0938b128450849bd939a26ec4e285611379359614d908093bf005400f89de9a33093c4854d0da02a403c80e4c8d8a120c9c7c94c7f887e110471f4bf7893a305a5bfc20703912dce0a883fb01f12dbe0018b1188223b6a189c1fb057a0c4a55fc26701b203fa553c2f322c92a260228abe94730b247e1472d9ff61cb2512c029148527c618a831d03d1278e48186b693b3054c2008fac937304d4098893d859a053a317c3970c5d24ce1048fb70359247634c86fe920b43ec6c948e791ce323c2098edc91cf104420a8c7e914b0584098489da07a101433386d12505085e10b8279064122262cf84b709d520be022810a81e30ed40784811810213549704685850a06b21cdc3b709a6473c342839a8a970ba42968599211e152a3e8c2e702b90b0e80582c316e5178e1188235198109b60ce824b1e95040e125906880630f04216803104da02fc08143c3a30e178c1e1479580121db6241847b01e91cbe39788210a1e2292397c5150a1a20ba396c2c723891cae170815a8e2f) (ReplayFast.packedGroup 6 0x311c62d846b02ba043c03c81d902861fe207fc0a502de0174003824105ce03e417688bd01b6311c12182170252043c1cd87f506a644c407f883486a7316c61981bf037226242ab850b06a6233c16286510b010e6e62d8c47059628c418b831905e6071c409818d03b21f5c569904b03590d4e6198c5b059e0aac64f8319037e41ea094c8bd18360564304860b0dde172c1a9850b025214641cd88cc8253125c24985570ae2233c094918f0f150d4e79f8c32842f125c249857310d6086c10b883485db125c24985571fba1bfc2e58353188e316c61982ed04862d442b9885d094632a428c8867073710942a4435381aa036c12487571a8243a415c8822865312946ee42ed9fba1c0c30782e7188e316c619846b02ba043c03c81d901fe050c15c87f682870bcc4f882aa81ff0b2415583170471029602e85570f561ee407f825d0f320ba429886bf0dfe17d4052814305da1ccc770842704ce2afc0808c4718660674118878d0f2e09fc95342ed80ba1ee407f80a502861eac2ab825d0f320ba435f87050a6216c4874879705da09743cc8263130e311c619822b0cb6316c0e981b903321e4c3c7878d050a2a9a176c7ab04ba1e6429882491a820ae611882c282871eac12e87990a62001c63682051cfa10048678142840b373c1a78037073a3a22052c7ab0aae1ee402e80ff04ba1e6417486bf0e0a14c405287a70b62125c0038005092615cc3cd82b91dc21ccc8748797056a098c10d89b31b9e38846b3865b03e206e40cc878f0f1a260c34280430f66081438642b9800e00143cd825d0f3231b410d8797042f147c11e40ff814a1e9c3dc85b10f56017424b8007000a124c2ab80d31ece03e407a8793048209ec17691d90ae615ec3cd870708621ed429584250e2e1bfc38285cb0d32101c07f8dcf1c42076c0d78e9f0f1e05d64c184ea81ff0f2c3498641043e09bc15a8549134a08cc32d8d4103a63552052c7b90f56017424b800709260f6c1ea80ff014a15ec3d783c70286299c12e41438f56001c07c87990a623a4409fcdfd0492326207fc7b90f56017424b8007092615cc3db80ff0346476407c87990a6204fc285851512ca1e5a09fc3db092e04fc953852681ff1edc1ed87ab092e001c29087b50a1a14ac07f813f0bb603e209fcea11c1e097465482490f3103fe00380f50e6609747708ca8814b001c24b83db07aa1eac21087b900ba00142ab856d0f360b8c05287b50a561c5c37f85cb0bea174c3cb813f01ea1ccc12e8ee1230609d464c83e301fd04fe1ed8bb8814b1ee400380050ada1e6c24b83db07aa1eac02e81a30a361e5c05285310f32097412d8f6701ea0c5418c879303921e3c0d79153027e386c6a68231178504fe1ff91f91c460f845e040a58a361e5c00380050ada1e6c24b83db07aa1eac02e80a501f21e6410d8c6d1d223b8420087331cfa049e8fc86e0814b155c3dc8007000a15b43cd82e30b321c04362851b0f2e068c02e825d04b6034c7b3831506321e4c23a81c91ff21e943c780a509aa06bc3c6900b1aa1017602e8329092e124c09382cf08ea15ea093c6f3027e0ca202ec05d090d01860ce8b1480bb1bcc194851b092e15142948007000a124c2ab856d00ba0b7418c82f909e20254030879b0f721e943cb87930b32135438086c5014a1e340fa903d135a25f40ec89aa814b12a48e787b280c3124c27881a300c206b401384ad09520dfc0a18fdd0dfe1c04381866f0d8a183c05287ff10e222441df91d0814b029440387fd08460ed409340a5814a473c4324143917a225c409887b119202041cd406182de124c278851b00c221ac44b88350fae204c0fa808102864cc4303872b021e04440b8c9070f15050e0bf897a80c305bc2d88fdd0e061be430780610282020426a80a516022c5459b88170f8a08ac0cc82270d9905063fb87bb0286080c0fd880d13061f62052c08109aa1cac5938299166d018642c881d0f961ffc0fa933080bb0ca42b686f30a36068c24b85450a52155c12c80d300ba01840b780a5028216c41778fdd0e061be4307815d00f228440f688d9217a0b6c19081f10286204442c93310f95050e3fd93310f750506294886b112e20d43c587d705c20ad416d826b0282260c98b87f5102602548058081035e2bca0a0c89702de466446489470c0e057403c808103da204a052c06106521bcc0d184970a8a155c0a0886b112e1e2c16d8321042e083c104919906fe1fd44098095010202920a0c4970a8a068c12c80d30a520bbc7ee87030c1e057403c91cd11b20b6c09fc54f0b21018637983290a36068c24b85450a52001c00285570f361ee43b487a50f2e0b8c16d859906421be4030878d042e083c104821523321e3c04a837f0f261c3403f80a5835e2c9a030c1f10b620b8c998817500c21c3410c87b280bb001c24b85450de6068c12c80f501a60ca42b68529000a155c1a9805d027e0294294855705de3f74088870310b2183c408815d0ff601e450881ec827f155c29480d306a6001c07a86f3092e1514002846b014b1e6c17185990e0217343d29153223a009c022878d0e1a02441dc8201142207b4052807f0f250176194856d0de6001c09b812f117a1ee444b805d084222ac28c83f880bb15b4435811105c2155c15c84970a8a1bcc0d1825901a60564304864905463e2c30381710482)) (q (ReplayFast.packedGroup 6 0xe042258e8c870306fc2258d5e865b1fd429587f08587124c24b857307fe001c38383d505433a3424f8d5e82eb1014094414380aa03fc052805d02ea09740a1834f04be0844093839d11be319c63180291895097e295852f10a90846466853110a1050e12e8c610286237c42a852b23ba21420bac05d092e001c2498f6701f203d413d91d904b615ec18a8319122e385c6ad81751cee07240df87d882eb370c70b849303b6076473c82c3165d015607f80a500ba125c003849300aa08447b380f901ea201c13d91d90ae615ec42e89171c2e370c0d781db0fd605d473c4211917a125c249825d108e14b40a188b7069a0d3c48b81a3094e15c438383ab116647e41d4851b113207b40858823100e1d5c26880d5018e2e020a1cc61049e370a02ac0a5117a0bbc07f805d092e001c249855700aa45cc0a180d31ece03e407a880704f6476412d857b10ba0c5418c8431042207243f54211856e06bc1508e1b0c963dac30791c6828722f412e88470a5a22dc0d18143027d081624f8c6682870354094cc5f094a308a02ac0ff00ba01540948f6704ba211c0a18171a1ea2c220a1c557014a22f402a812903da13348a287030c1e01747b382ef092e124c0b88c6302b23cdc0878431028615ea0b8c05d02523d9c12e884700aa3ee405280d5027f04243ab412980aa22f407f80a500ba155c403812905de2c7458481db228a1c0c307815d01a6093c12f412980ba029407f8055100e0cf424b8007092602044459019076211d42bd83d91526124c27588bd04ba211c29688b7094e04a202ac05501fe017409f8171204a02520b8c0ff00ba07447b3825d108e05c46e48db9005237120b8c24f0b7e312c6338629255104fe69885bb20323c841c5809503a23d9c3678c2280ab03fc45e80a500ba125c0038493027e222c1a283af08ea19942b8857b07b222bc33b82cf00aa023c4038171040a13f445942058aae13446b18e1f1d0a3a3c8a28365005210cc37e83bd0cfe0e020b8c31f0422086410a91d90fd622cc3e7884709a205e40c68d3c80ab01e404582f30e4a0aac4b881eb021e1fac106919100aa22cc30685cd1fd904fe02e80ff117a0294249838b012a02442438f6708960974423852d116e068c094882f094e1d5c84d88b301aa133c6344129870621d4440832d18be37044698e6681ff029402e800701fe373c09480f918da04fc06d82051cfa05c401b8e8882e3124c0b89019071606c6227837282e3359c00e8bd8828b3ee4084413f81fe0174003812901f231b4423813f19ee43e47488401040a39f209fc05d014a03fc094800701f231b409f8847021e482c3ba81131096245c73e840108963a4209fc847092e124c2b9857b1072245c73e84011d2243e467b8111120e1dd2094c05d01fe38846e780a5092e001c249855704ba034c7b380f504f6476412d857305ba04a4087839b02223d9c0698e211b9e05c47ee87030c1e05740ec89070ee104a6003825d01ea09ec12d831505ba4764069846b02b221ac30482390c9220d415a82a281ff029402e800701fe06c409f8a93051a001c24b83d50aae097409488551086211c7ee87030c1e05148c8846908020f1c42589171c7643fc6f444699ca243fc6fe41458aae097442a8fdd0dfa3e2c37788470252210c1468007092e0f542498fcb02a605146fe8b5f1e4e3e7478482c783a20b0e1d784f0828b0a342ab83c70446212c31f863b0ada17fc2e1862910a6046c23482c70d4a032492c8144827f001c24b80ff07aa017412080f9027e3d1412482c30ac23772161c0a50aae01740d8828d000e090407c8f4501b622f47ee87030c1e09246a08db905ce05bc8c8846f003a0b0a237c5c1203e3d1c0ee81d5057e0882236c5c321d508a601b8c8e842f036c124885d053236e20d8c05d000e03fc05281b1048203e410b885d01b63d1210bc21b1e8a035406d8757104647745dc41b180ba085c05283bf0e6211b42e1861b0c5a18fc10f8223056a0b8423889a7175208a40d881af032906c60b7923708de06c2238c5c30c7e087c118849f17fd11be0e99099268911b602e8407865235021dfc3bf1752007c6bb43bf80420d4e00e8be685531294761421780ba3e146aa8bcb20d103fe052805d092e001c249855701fe085c2b982a901f221544238fdd0e061c1437c860f1f9620e41a988df21d2205415a82ef0b6205bc14c919100f2042413082851f72196c0ea814086a72d4462d42a98926125c10b857b086215cc07f83db014a0174003855704ba034c7b380f504f6096c38382dd062a0c6415483531f960a641cdc86b0ff6076c0ec859686a736e46a082991c0a07240df87e2855305bc2358159117a204c43588cd0c12182c30385b5084a19242e58699080e0f2c3498641043e0ad413786cd054a15240e982331a81085e02e800715260a3407f80a502de01742ab825d10aa211c2d882ef1fba1c0c382860f0252237c8748815042e464415490ff17963552154c0791b72350466a822704560aa432d81f103aa07a43fc421781fe017412e80a5108e237c87488151f96085c176cd4104622eea10bc0a502a6017412e885505de05bc2ab8f271f3a07440e98216857f089c11586a6842f0974111929d0c723c840c9826b02fa1a9c58282b3057e0af404787df12b20732094c25d10aa3f74381860f05de) (ReplayFast.packedGroup 6 0x15417b856f115e05d42b588bb08c6155c0ea88b70346096442382e7254e208c160826301fd089e09882aa83ab050c02e87ab00aa0bdc2b788af02ea15ac45d84630aae089c4238ee105ce09a43ab822b01fe0acc1608239104503fe2d9816f0b061bb437b86070cb6056c0f8807903aa03fa115c5b302de0a0414288230f9e0b042c186ed0dee181c32d815b03ea07ec03c880723a61faa113c56b117616cc17b816f04ba475c12c82790a52167c51c81eb04c209ec3e78823100e1d5c16082eb03ea1b748c1414380ba015417b856f115e15ac45d84630aae050c11388b70456211c8eb82591472098413d88230eae0b04217854c845736e424b82410492093c2a08e20844f068c12c81f39dc205268ee8756828736e402e80550ad622ec05388470492093c2d08e20814f09748eb85391472029645b850f104501763d5805505ee15bc45781750ad622ec003849707b20a340528c53189630846058131014e142c02e40a7892e3164053884704ba14e496e40a798b2312c6dc84970482092c7c88c5a814b1eac02a82f70ade22bc0ba856b1176029c0a188470a1602940a44175821e044c15582cd0f01052617384630aae0564304860b0dde1a7c32285830afe111c186802904a1050e02a87ab014e211c0528c23094631aa053c56f115e15ac45d846305ee05bc24b855704ba475c12c85390b3e28e40f58261116e208c29188070a1e0b0417581491889029617382410ade22bc2b588bb08c60bdc0b78557014a029c1218143047a208c89882c10b3e144c0a4c5b30b06328c37b81db0cb6201c0f881ea828722ec231828d0a16050c41182c90556043c0ac82210c1218ec37786290b060b140d941438a1622ec2d9816f092e089416085230b06068c37686f70c0e196c0ae81f103a601e407fc32113e2201a053c497188e15040d1854f183e31144b28602814b092c61c405d84663d24411863f12ca3d740d183c90a1a22da02ac497000e124c02e80ff00aa029c45e80a504ba211c125824d0a5a22dc0d181431046146c2b98571051a2594218851d07aa30fc7aa822082870974423824d017f092c15c40a5817e029405388bd05de015402e8497000e124c2ab80d31ece03e407a880704f647642b9885d053206bc0ac87eb0c1e260c38188b309a2166a05fc0a5014e22f417780ff00aa017400385571b72092c423825d01a603d413d91d904b6217418a80bf10460ad4152810f0222052c3c040bf84f6052412d40a781fe0154052805d092e001c2498557014e02fc12e80d31ece03d413d91d904b615cc2bd82dd062a0c6448b814302ea146c0e4826f07d207cc3fd87f7056a0a94087811102961dc20f9c0d303e6205c3ee82b7054a043c088814b0ee507ce0698db903e608ac3f182a5021e04440a5876e83e7089c2d8816f057a07cc15f86cd03c24d921f4cd4907fe3532137c0d310d61fd441a82bd054a043c088814b0f1505d648b80d3065a09bc11c8175056a0a94087814a854b056484682a484df0cb4003812f04de04443c5852b0f0d0cb6435852b10cd09be66e83ff19c1050e02e80bf000e097407a827b04b60c6418a82dd0926125c8ec85731ece029c07f80a502de155c87c83d50e0e0cb42da852b10d6204c0a1851f02ea07240a582b504de1fd43c581f30222191c366414380ba02fc12e800702850cb602e8007092e0f5405f825d01ea09ec24991d90ae61c1c12d8315014e029443390f902961e1c08888fa83fb129465840bf80aa03fc0538db90496029402e8497000e124c07c825f0422068c19685550e0e14742b98571102a245c1f481fd21f2042490588df0e8a1dd405f8b7487d30ffc2018c4e865b125c00383d5108607f41ff8403078e313c48b884a83fb314c20288df024e38ca053c05501fe029402e8497000e029c12e825f04220cb41f482ef0a62113c0fe850b08d215b428c83d91096210c21083c708be110c34a83eb018e47743a244438aae1be434e859b0886111488680291bed11a612e825f04220fa4298844f03fa142c0d184970926155c2b88853021245ac46f87450eea463c2fc8fea889f14c412f821103464a9c40a43e984ba097c10881a3092e001c24988550496093415c883512ca146c28e857107aa245c5fe42b98572307a196c0ff00ba029c12e825f0422015424b84930ae6146c196885510d6086c41a432d81fe0174053825d04be084424984970af6245c2b9851b014a001c29881fd0a320f548ee832c8703181c998432d84ba210c40a88df0e8a031c1f441fd83461552053c05501fe029402e8497000e124c2ab80d31ece03e407a827b23b2096c2b982dd062a0c640e4832d070207f428d80a7102d07f61c0816f044a029c3fd87e303e60af40fe91450d4e1c0c135860f0f8a46140d680430e3507f63fd84cd09a2050627e8864814f16c40b7829902b21834303860f0b9a1b14381859b089e05043ec81ad1282010c25480270ffa1c54406917d03fa0f040e080a6889f13340d784d109fa1fba1c0c86b102606bc3fa432d865a0e04295886b035e204a1c0c867035e203a161c2c3046208cc5f842c3a5722e720bac8350a5620b20a1c0f504f6096c18a8493092e476431b405580ba03fc02a814302ea001c07a80f904f6476412d831506320b0c24984970af60ffc0e4832d07020e6e4ce8d448703))) (q (q (ReplayFast.packedGroup 6 0x1ec3ff4061800e03cc04782630a920184580454985461abc3d280d5107d149609187fe89972d142528b0080c301844e7448d92aa2e52234c249049617da02cc1cb14b62a3402c874f1505030623480c10ee50c4623f8030858b0b0c73d8fef1ab50b0641f87f909aa215215cc249057105ae24981e520b5048e0f081dd1b71030623480c10e85015629284ca8063048c02a8497000e0014249848308f21214246834f06e60f642b8828d05ea0b3c1558121064205940b081f104b215140b582110aaa146c28c846f23ba11a42a484a70432260c41d807107060c4416282c100ae00c22a4c49309d207b41bf8bb7178e2af45ea824b091105ae249816b09d207b41bf851082d7001410c898300e205ac1c3805682d72a140b58aa88a3f13f41bf45119c1605ac77e446588ca1c44890873689a7300c74e82311b4d132e00380f7092e150426584d30ec21d0c3aa87450a2211a449a44d389a6214440a88430a22031c60244d381b2311c727913101821dca265c00701ee22dc4238899104614445eb893488c70e9c2f4412388c60c6c02a84cb024643f424644cb890a0152262c75f0e7613143b1448d892e124c23c84850af511a65eb874d0ea9118e23181a306360c7c18b8055092e124c23c84850af60aac0b281e922d213f4258446380aa120c002831b063e072402a846308d201dc249847908e30dcc1c1446f90462054235c05d014d11a618f81ab0169118e0028279092e068c2a0831b063e072402a80710712015c2428211155e127c53e42c185821d42229d0a71b3d113e18e81ea80b329ec54681bf1559015e02b80590fcd048e24b8493024604842bd44439b521294768425f85f64452108c25f042222da12fc25f117a14b442343eb85f64cea160c7570e960b0439d405b805e177a02cc05700b21dba02bc05b00ae0faa02dc70b00b61dea1f5c0590e3d0c36229830c87d30d8c3f6405980b2017c38943118ede1dfc356430d8fde130c3f942c58e4a1c4c390871d05830cfc35642bf833a0f0a15ec97308c2421215cce7d08023a4215ac7f901b61e4a152cac7158a076c56842a385461e4c03f870c8547020403e871484df30f41c98ac484c7310c617819d13e509460028ff4848b1f0406d878c845735f40eac4a51d4d05261548d9a814f2ff40538de9080237f2053c403080a378202ec24b049e453202ac007014e03e402e80550926052496184810b4211dc2d385a525ca05d404a822b0f3220fc3fc80810622075411988d3080a2d32119c03716b108ae11580db0f4a2cc4124824d25e610046f4422b97fa45447a24203a35e309a0eac48103a907ce64c824b18c9075641f87990b4e16940ba87f9012a02044ca8ad082eb07ac0f6820b0121052600390ce827f237c7708732814f015400380a704f603d42d0825c81ff1e4c06b873e814f015417e80a680bb0154003805d01f203d417e827b014f168412d40a5814a03fc0538b0881ff07640ee8dca814b05246dc405d8f56015424b80ff014a168c12c88470a8204fc02e41498dd62c72053c1db166d017607f8055014a168c12c88470b3e1eac02e885d05c2029c6258c23186e31a40ed880703d625c4104820b041a1fac3e78725116606fc0dd82650ca9029e05280ff00aa168c12c884700ba21743d5821b1046029c08893630f01029e05280ff00aa168c12c805d10ba211c10d8823000e029c0ba8c0a814f017442e8497014a03fc02a85a304b21504423821b1046146c2498579122e167c0038557014e4d8c097915b03b6190c40340a78862302461d8c4321f2116c61f8c3d079a0e447cd40a581fe017442e800704ba211c05388b70292029410d882302aa0a640a18175a6c604ba0aacdb90496316a052c05d014e22dc02a80a50ad2052442e88bb057616cc48b825d108e1eac170816f18da312c6118c3718c209140aa81110f0207540ba86070d9a07c40dc90c30fd5075603c81d9100e0c0424081e90416222c03e872482eb097442387d10f55055621882e10aae3034151845b0c96318c3078f3702a9052612e81f2827f03540a440a584ba211c42e87ab000e22bc09a80a503aa05d2053c25d108e017442e87ab00aa001c09f80a70ad222bc09a80a503ab045c96040a78a8e0974423885d092e22ec0ea88230a46086c28780a683ab1eac12e884701aa43a43ab413f81fe017442e87ab00aa001c0ba856903aa04fc9b1812f20fe1e0209fc8bb0a8e125c09f882283ab0974423885d0f56001c10d882326c604bc3c08111028505d612e884710ba1eac00388af026a029408b81439812092c60d40ff8f56017442e82e102de015418b831f04c2068c45b80ff0eae050c411827f0f9e07540ba82b705761fac45d8983096107560fa8203100e1f4c4594175885e16d432d86df236608f20a1c0ff0eae068c45b85b5063e0c5c3d5805d10ba0b8402a82b50286097413c85290b3e1f3c0f5880703ea1aa20a1c22501fe1d5c0d188b700ba217402a8497108e3b842a0821b014a15a445d813f8a4645fa07fc1a3116e017442e8055092e09ec14088470a82208c10d80a50ad222ec291850f18d6029e6e6824f1d41029642e87ab000e22bc09a811719ee30341278cc680bb01542b588bb00ba03fc0538ee10eae04fc0d18281014904fe02e80550ad622ec07f80a71dc204fa07fc1430f56) (ReplayFast.packedGroup 6 0x1d3e28392c487a3112c1e8474d8b2a445a3a5c74b1c2e4a2466e474b8e9a1d2c14f8e7e8e9b33b414d8d0e87a70f641e9850307f11d2e14e82991c791cfe6e9910d1c491bce12786f28e7700c47df4733853e44dc7cf92d88e6339c42ca8e6a8e471c2c7124721890a086238ec71d18e91c7e47e8cfe8e3b127c6124717957200444e34713893a3c4a388c02114ed1c3e919870d8e1a0a7c14d8cea8e1b3ea466d470b85362faa29ac24f0d9e439c29a4701893a126c24f8d748dfb08dc49746c99c2a2cb40ec8dc0844f279c50f856113f9070e1138a5303862bca13ac0a90d91040613a81008def0e9c0b480948de7054c0ec890a8ddf357465c8d890ac230a2375c19507161baa376c3fb22e51bae0e890148dc7141c27a83d88dbf0fec80e46dd872e40dc78841ef872607ba36ac24b25a91b160a98d188d7f03ec07946af87fe47f2356c1e112264a2a354c459237d1a9e20080e08d4b00c48ef469f88623dfa34ec02312a11a662118ffa8d2b1ef43dd800a8d1b0a14021810a891707643a0407380e201cc0db848a8d130e540ee8f7a8d0f4ba42e3866b068a02048114685890a11dc09a468187fe41ca33fc3970cc519de09d836a8ce312846cc466f86d635ba32dd3271aed19562f786519212037a325c249049a3502324c24901c1191e23f8483069d19163228e9308823a02322c43d087e3a2a321c1dd2555189667f80b718e9179e120923085cf092417340cfa15e179c067457f8c4a15fc5854625a3d607640ee8dd889eb11dc2e74041808213d2105c2070416484a2dbd2c30a890aee15d85b68b230ec42c841438c4a050a2cbc2ef0b2d0c4e13583128c6f02dc46e462581a64b02286c3db0a191836213868c8c130c9498945d385de05722e7c4ff25ad173605b89108b730ba435f45a7801242da2c4c0b921a915ae2838b6e8a43140496742d58a9e13fc29082d525c5153605b80f4898f0a6410e4387803e42c2188cdd7093e34ca185ce69093e3562173c24d1bb9086623f854483ff08c458041f1893e2d0a0ddc49f17c105ae09d8be281470bfc17c80f280db06ec32d404799d61294659403f853225fc0da4031807e131c0518079062200c424985a707d201642dc403f898e028c03c8047007e01b418880310926155c23e85f903da1eec3c987ff101a0dfc4098625076e452c8a240a3806211ec023806d062200c40b580a308fa169c0f8809505e605d20f8c1ed0fb20dfc5808b63037e2c9a051c16b008e01b41888031092611cc23e85a70a9a258c88f84fd0fb21e4c04a87ff10260c640f8821905de0aac38a810f0772056c30685cd0146014c1c3822703fd05ae1888031092605ac173847308fa169c185805912c60bcc9b4820d0ad207a2173c031092617e20b5c031092617e4188856b012a079c0b584cd0062155c27084730b4e15341558321021e068c173456b8062124c2d385f900b20fa617991e6844f43740de81bf14b1011e018849303a2016418881d1098e0254023806d0062124c2b7847308fa258c1c1822706fe2d5c5b18b27037e1fa41f487e6844f153400284fd0632483c0a78226898f11ec01841ff95e62c8459289b114a5011e0e880310926011c02cc47b1231011e091807900da00c4249804703b211ec23989631bde15ac700841700521442023c03f1b720d2409181d100da0c44018847b0b4e16240c6819d057e28bc023878f01021fa2023c2a300f2173c02c81770b4a02bc51c403f80da0c4401883fb092600fc0ff81d108f611cc23e809512c64bac1bf82bd054608540598047069615ac7218e551c6e0e4c44887e9098e3cd22b5c34903b238046f78de5037e0e4c3f443498246174a0e1c1bd03862c9215ec5790add07fe18882bd0f2601b43ec803f0062155c23d847d0ffe204c17792eb101a0dfc0ff83b70da90af601f820903d60bcc2d3403f806211ec01f41ab8532407a01fc56b099a0c4401884930aae13c42748209095211cc2d3854d06160d8c17982ab064201e42b4810f035600fc1a4806b0579180e00e801f24b5178e0b781730e6514363018bc90a1a20b21b1c2f31f750c2e018849308f615342f1822685cf00fc15ec7a3110e1e848a2403f807e0af40ad860d0c1e1a24381859b112e25cc461403f8f4a1ebc230897306c600fc34342bd82de0c2c17782e7112e2334461885507660af413d842f0ecd180e28a8bc88bf311ec23e84e88bef1f7c0bb8814844f0c44018800708e6089a2f1c2f309e115362a682cf0b4d177e40e84d50fed089e11385a68a9315245fc45db800e03cc3cb8815103e1d0c06a83de8ba735440ec8d3c8b9f070c0de8e548aff15fc5a2456f8ade2c022dcd1710545169e0188497092611cc93645a58fee207404087968b43092c1268c42857f1e6441f80810ff101b60e582bf00da01a40188497092611cc23e89770af5164659880a50ffd16263e580810f19161623d80948b072f8c2c0c1db177d15fe0ed8b1e8af312945a245739386076c4e042bf8a9a260c16c82bf16fe124c2768571890213aa2b7caf30adb076c57842bf806211ec2a682d913060c4404881ed054615ac1bf8b01162a2cdc7d281c91fe60c7c10791b904b62da41258719109e0afc3e0456b88fa00c22b4c3af012115360188497092611cc869454997222f8c5ea856117010a8e15187a50e42)) (q (ReplayFast.packedGroup 6 0xa7472e40ff81fe201a3d3c3ef0f260304023803105320a6c68a8aef19ae07641c987870ffe1e8e8eb91ca8f430fbc3c980c1008e125c003849307b2223c3ad87af01aa212c12e91d708fa46fc8e588c309e2202c04084d515c20a645934793892e001c23c847f07b10fbe0608031092611741b785490c8e11fc242816d05f60bfc278879309ea1d043ad884b115e03641f7479386de00c422e823f000e0014430812510ba20e43fd874101b20764152454986de00c422e8047047e001c002854910c21e6c3a087790f1e110421f8c870e162d4a3c7c78f087a2d840a98c9a8f1f2d6c0a98c908ef300c411f845d10c21d041b780470ef230745f58aee8ef31de4572870b18291de621d8c1317d62b8a3a0c0310aba252c674455d98fe00c44a645498062117402384f50a920a747248e5318ba2cac21e81530f5d152627a836f0062117402388f719d2302c66f8adb0876092444787af109602048eb895689eb0dbc023803105320a6c4da8c1d15de3b9400e8b9286df00c422e8047047e1adc6dc8861044f0a6496540c1808e00c411f8497000e124c1b9855d23d211dc23c834f01ea03042a282271b72029c42e88470532050a113c0c1044e124c2ae91e9000e0dcc23c80f5008e1e1c2a440c1844e124c2ae91e9000e0dcc23c80f5069e11dc218836f008e125c12e91d70a7a472c0d184a709e209641bf83150e1a0a8c9b984f501811526018849323d20d3c1b984770862011c11f849707de07b44f88fb909d22dfc98b84a70a8a08446198c1b18b62b4c65682992566061c3f143ef806208fc24984f107de26543ff87fb0e960e5c56443ef808e00c411f870d194e315c14d81d90ff5089e249855d23d2001c1b9847901ea0d3c23b843106de011c24b8005044e1de40268215016201ac3a084e903da0dfc386878907de151415f8787049632921f7c00708f203d412e827904b213d418a80c187de08ec06085488f13011c0188e0d1b7233446f28df918860a6c4ec474189260dcc2ae8227032e47a4003847901ea11dc023849709524bac29e84f104ba074410887411bba37f4623856119a91d0600380f504ba011c3c38c3318f600843a047879dc2092409f89228ef3089c249855d23d2001c1b9847901ea0d3c23b8431008e24cc278934905461c34975837e8e1b00c45a78b6b16ba2b445938b1505364652113c00500a2089c80284b2844f001402884930aba47a4003837308f203d41a784770862119425a84b303461c341a78047006208fc24b89bd044e0a8c4f893170a8a13dc41c827d0e951c3602380310e1e28f450d89ed232a29022aec49308920dca13ecf97107d011e249804704fa07442ae80a50e1a11dc278470d88ea011a2aec27d03a23edc023432d90b6031c40b427d808e11cc0238475006208fc13e855d10d60cb424988590e1a129c43284e9099e39ac70f8d630042407a386c27d006208fc42c885d008e245c42b833f1ab619162528e628abb11dc023432d808e11dc018823f04fa217424b853d065a3a6228dc8bd067e21ea13ec7890c8a1de20c2c7ff100e0cfc3fe404784fa1de4018823f0f0e011c386878f0aba218445787890f260a7c70d83ff1c421e840188497118614f42ad88c122aa146c3f68185104d1e8613e849325c91e4e018823f0aba21843c4827d09261de466c87a10fda4554460855b25ca230a2aec031047e1de413e878709260dcc3c9855d0f460744240886b0ab221a48aa87e30f4e32cc0df8cf28f4f10fc89b8d5f1b8e189c790817b03211e8e2ae827d0f0e1e4c24983730ef200c411f87fb0f4610fc6e381db03b23a3c1d38b328f471574018823f0ff6011c42e827d0f0e1e4c386878f19e2331c20081d903b6303456e86f719e9157613e87870f26124c3bc87890abe15743d092e50062233c8aa87f48f4300c40df87748f271de466c843f1c351c36249928c808f09f42498779006208fc023878f22f6480c3864047892609f41b983fb0f0e0e2c3bc8031047e011c3c98861053e3da470d4793887e399c6af802120311e3e13e87870ef200c411f8ced0e9639d421f88608f0f125c003849312c60f62386c47d014a07b4409880b0abe1fea322c4a50e1909f613e8497000e45d43224781894a3992322c031047e11743bc86450f0e21843c0878b893e1dd213ec0310f1609f422e87928c8b00c422e823f19de1e3c32288608f2712943c0478f8ef233bc14f8e1884fb09f43c084a50f1509f63c5847708f211cc7738f0526aa1e2c018823f04fa2174252878884fb09f43c585cf26a114ae42c88970ab6225213ec779006208fc3c7879310b2225c2ad85310a56225441f889304fa1c1a3c9c78b244e124c1c88405094a308c6b18f6709e11e3e01b8dce8f171de4018823f092e124c3868ceb1cca38546e08859133e117423b84731dce21747318391067e39ac42b84e9094e0cb429e80368f1300c44da8d448f0f10ec2208cf08f031de4018823f196635144cf8d5c8eff124c27885908ef7127c74d477980623a6c018849f1ad11dd63ba8779252a338a3bcc29b053234823bace1d1d360a7c679477385e607aa3b8d015200e41423b7d01720ae46ea3b4c41d01f11d9e14e82208ec71d8c0f081dd1b691d8e58781db16411886266862103c22c8a3b0c0b9081e05a446d475f806232323aacee916b9) (q (ReplayFast.packedGroup 6 0x28c1b78007006208fc0238299000a120c3cd847510c211ec3c780f9048243fc5ad843d1bfd03a6023806d006208fc0dc82bd08ea044c2ae8861053a120c08a87830d2e03a408b42bd808e00c415e878b257d0af603681b908ea36e4018823f10c20e8c0f687fb057a10fc3028e5c857b188472641b9814601b208bc8170f2e045c4134113808e00c411f92bf1aae352c22088608147125c003917480db011c018806d0372028c95f8299053a044c23c87a502221df434b881d01d308c45e640a3837203a40518031057a0f5c22e8741111d0f5e0188ce91962011c11f8497000e3c141eb881d0b1a43a4295840f24890f5e1188b88857b06e40368031008e0a6c4da8aef19ae07643ff89f11f72011c0188239172608c440e41b980da00c40dc874b01d2011c15e83d705362bbc1c98d1487af2b6c1c98cde857b00c414c829d1c920e4c59541b981d23b9c1a7847f08321522089c88f01d201b40238299022e1d043c987a481d303a4249837300da011c018844908ee11e423988970f4a0d3c445874b01821d4427887ff0f661884091840107fe2d443da8b2a81d3124c1b9806d014600c424b8473069e112423b84790e96030413d875109e21ecc1bf80e9094e14f412d831909f903a628d84d5030903060238031047e125c003854501f20abc06088470286085c3d540c1808e00c4200840511ee0a64728406d806208fc42c80c109260dcc03687fb08e621741a78431008e001c002844908ee11e443584f113c21e6c0408b4f0e1a2d7406983ff102101b624980c106e611dc2398031047e21740038005092603041b984790f3605bc4f88b7f0fc607b42668047092e21ac3a885b105de20e42a280f901b614c44988155188e30cc38281b9048601b2060c031047e216424b8007000a03043cd80e908e6245c23b885d10d6044c3a888390a8a03e406d8531230d044e074803108ee001c11f800501821e6c42c84930ff613c44f08081057903a6074847d014600c411f8861000e0014060879b10d60fbc17781ed1f721d44266883904de1c0c3078113021109be018823f10c2011c24b80070b3616742ac8529049614b443486b710ce1c1c1eb411381a627c41778031047e0564089872881d3001c018823f000a03043cd849707b2152407c80e90ea20fba074c0e9000e125c1ec80c10a9203e429c826f03da472c8e690e484df03a4018823f000e125c1ec88610e820dbc3fd81db0b521f22074c0a3000e030424b83d90a9203e413d8031047e00143cd8f6704b60bf41f740c1806208fc42c8047092e1e4c1b780c10c8e11fc0b6885d05f620e4390824900ba461a060c031047e11e443080a30f261d04242886b10b2125c07480e7069e21742a28839025614c413780c121a23c2a137caed0726344a060c99f087e3bd2051c031047e001c0028493018209bc3de87bf014613c43db88590f361fec4f0847910c2332c3e48e5d1c86110467247c9806208fc0ec8ae916ae267c5b540a3800e124c0f680a320c91ede13787bf0182124c3db84f10f651efe00384850f7311f407a47b7808e00c43dc8db90f7e0a747248b2b0c0a1eda3dec26f0182011c003849302a203d4079847308fa1d4427883ef0f661ee43de829d0f7f337c56d81230f6d1ef66dc803119d2181408b880a8f73011c01882990536345466b8aef03b61ede1ca87fe8f67011c01887b305320a6c6934751892607b44f88fb9262e13a21f7c031047e216424987fb09e227840408ae916ae2dac4cf8b2684df0304018823f000e001424983ef078a1e4c137812510b21e6c3a8886108e63b9c23b885d10d6035c21387b70ff613c40408acc8f6f07b43d184cd123a20e23d0cac7189e0e4c6284751800e00c411f8793000a1e6c42c87510ff602043d08b2b15b6110459047a1806208fc42c80070f2600143cd87510ff6020424b843107b21edc3dc883901aa1e844cf8ace8f7300c411f8859000e1e4c002879b0ff6020424b83d90926097423e91bf09e22784570899f16ad1ede42c87fb010200c42498b1b03b624645b547518862001c018823f0f2600143cd89f10f4620e406a87510f43011c0038c1302862b041c991bf18211d4608a872982961dda292c03118a2302c2208c5c84df0fbc3c980c1008e00c413782af0a4a1e8c3a88db9049220fc3cc811719be1ca456d4751808e00c414c829b1a2a2bbc66b8249107e1ca61c98ee70e95149615784310f26011c01880070e520a6414d8d1515de335c12481d9057e1ffc292825c8e53001c24b843107b2011c2498729053a157c56d847d09e2204c0918ce48e530abc0238db9049210c43c98031000e39245958ce9057e045c12e87a50a4b46fc1c9874a855f011c01882af05320a7462e42af808e00c4605829b183909be1f787930f422b241378473111e1ebc03e8729055e020440542af892607b429282af26ed14967dc89f1008e00c411f820d262e07a418490f084df2b241f783c50182011c0188497000e124c1ec834f0e9611dc29281ed13e23ee426684e9262e15143a8826f0726461c62886d519211d4600380051116210444b8751084e2472292c49309e21e9c1cb85248f4f00c4653829b18ad1e861f78793008e00c424987a11dce11dc239874b0f4e36e43c391d7239613c407f87b30c0a07843dac29d15b51ece023803119ca) (ReplayFast.packedGroup 6 0x1be42e5860f0ba6034c12c826104f609dc3668125102e08bc8c1408780be0104018823f00b61fec0f3802f0a52133403c8007000a068c12c80d302d21e6c17792e080b7164c02f804109260b1a017c05f092600bc8b4802f00be01040238031047e125c003805b01a6097441c847f08f2092442e904f07b2029a02dc031047e00bc020808d10b2021c38d83b900f2001c00280db04be4bc41f5812503461f14433820100b5036e018823f005e01040468839006208fc017848510d6017c0208497000e11fc23c816910ba413c1ec919f0a6208a4053402f80be011c018823f092e001c002879b005e21ac07484e7060211f423b92c310ba05047b383d9233e20e405380db049608a2074c05f01d20102017c05f008200bc074c3af012900be0038031047e00143cd804100f203a4089883904ba034c2e9860b0bea183c17785b102de017c17c8f6703ca096c99d80eb0636068c13b87c5024a219c40b842f02020c4c7f1802f0fc61ddc38d8069038d044e0038031047e00143cd82ef00be13340208079008e0934298852d0ba62174433860f03461c0c2c28569011611cc8cf826e81d3001c018823f000a1e6c177805f099a010403c80470b3a1c0c30785d302b6034c12e883901aa092410b87471b7235042c2856903a21a3480f87c502f205f431e405f847603a402f8031047e044c42e8041008e125c003814d10720af4435853102aa11e40b483d910c2050c656843f19310556018823f02262174074814d1072010411d82bd10d614c442c805f008e001c00280f90f3630cc0aa8cad1022407c1dec1870312359215ec031090a16bc1808094847703a40898041092e05342a284850b5a05d404a414d80820abc0b482bc81d3044c24b80e9029a07f62408544829b00c411f80e91072017c089885d0082001c240886b0a620e9424180a306de03e411440e98906090402f8031047e044c0208079008e125c00380050f3603a4240886b05de174c3078703028214a42ce83a508ea24041b78861250e1d020a0c00720f20972074c031047e044c42e8007000a1e6c02f804100f2125c16e8315062e0bf417c815d10d61fec303860f0e06050423a83d910c2010401883a507560dbc3a0812b01d2076c1ff859b1a2e1104779414190d616c40b78031092e14a4976859d09a2219425485cf0f8a08ec2c581f5102e20ac98e405f806208fc089885d0082011c24b800701a60504124883904ba475c0fe82bd022e0abc13d838b08ea2404976825910c21b8418a82f91bf61d041d587fb011e04ac0ed80a90802071c0a68aab1de61f8c3bb805f0e690af612e8497090a0bec29e81a304b10abe157809483fb00c411f80470282092441c8041092607f41b984791f6e0abe17c817483fb0e94020414181a600c411f811310ba01040a0849322f6125c1d28373089211e423b8fb7014e05d417c8544828300c411f811310ba010424b8007000a0dbc48083d908f23edc3cd817501b60be441c4113806208fc23e886b08fe11ec08987fb02ea0c6442c81fd099e05020fec031047e044c3fd847b08fe05d417c8839062e11f44358007000a1e6c177847310c2124c4b1804100f2011c1378ccb0e06092430785d282270744020847f0b0903a601880c11f96076c78b84411a49030672381db1df901b661084a518990106036847b03fa044c020806d09060e8c0f683bd055e0af407f80c101d22b6a1dec06d02260e8c0f6839d0146120c0fe8041006208fc08b87fb054a048c3c481d918ad030602380310532030208bc007000a045c09243a99dc204fc3ab42bd83da07f402082af0f66048c07f41fd808201b400381fd08f601b20dccf750325044e036847b03720dbc018806d022612040208047047e125c003848301ea1e8c3c38545055e47041144113808201b400381b906de1db408941fd890603d2089c06d08f600c411f806d0082044c0fe8475092e001c48084f50e821d6c45780d709061eba0fec007000a049423d8483022f217406b879a822701b423a8031047e0abc3fd88610a4a07645678ac108822b52060c0c1022503a66dc806d0716011c018829d0f660abc3568b2a808301b424180e90082045c47d4041808201b41d181ec822f0104074806d0062045c0fe878b136907f6018823f0ff6076409183a319a1045e074806d008e00c411f8aef15b20a6c3fd81db07462ba2020c0e900da00c411f8475022e21840208ae315de10ec0518dfe808307f40208031047e045c3fd806d03b2028c1b741fd806208fc0368475022e21840518740822f03a4018870f03fa12944da40c185360764577404181d201b41c5803103a207b424084e300820ea43a5811308f6028c0608241239a44647b84113808e00c49658db8808307b4266806d09c600c424089f108ea08fc00380050f362184435886502de0bbc1e38461077a045c15e871b0082156408943c7806208fc036847510c20744074838b000e11ec051836f0ef21d0407c8f790482122457142bd890221ac0f684cd1f7227c454480e510ae20e423d869910b9045e01884c30227163c43440e9808e03a414c806d006208fc23d8475014621744308113074607b43fd8115078e0fc442d41158c421d52089c031047e011c14c806d08ea2184051848108f6125c1b78113133e10fc5a9870921fe47c477a411380da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d8c156852305ee0bc429f84f101e6022c024849309e2025411480a5045e05c412585a50692048c0d2414d88e60532133c32d0e8d098e2528e6c84c308c431a414d88ee053201bc25d000e00bc09a849300920dcc23f8211006e050a12fc02f000e48fa119c161005d00de0178031092e001c0f9847902ca0f6412f8233006e3a24723870b1e01097e024834f006236e40538dcf1c260a6c42e4247990a37a41248e7c82e308a40b8824d0549053601784970a9a14f412e814c847700bc003847705ee04d2117c049012a205416082bf03f908a6409880f0a5a1fe2045c1f3009214440a1805b01160bb46e7414d892e3eb436381f30752053210bc37f099507fe02485a503fe08c483b8bc703b22eda0ffc0311b1a0d246c08dab1b2e24b46a841fd83fe2af20f9c049005e124c725413f806204fc2c741d380920d2c080827d13dd072e024802f038f0594048413f805e001c16d82cf247d04960b0854c809311ec092813f059a012208bc1cb022e24da024c049005e001c0b081b988ea04c209fc049005e00c40038161024a03e4093c2f10559021e2868087103d045640f88170fee1f740d789848217243c09a40a386320c74156408980620b2415640878a1a2f2428788a280f700c47508f190536397a024c1b908f6125c0fe808700f6022423d80310926120410884750906028c09281a3094e41642758049080a100c09f82b502160114093808f022a38ca024c0890902124c23d80870422129c0928483006211d482c84eb0146012403d81c7109e21543fc84d104c632548fc83ff1901071e0928483006211d482c80a30a62204c461818d014e312461f8c43073a0eac21d8762810f0494043815981d6042202ac02f0062125c096812112920152043c47b09060ea47a24049811211ec04387c1095a12041088f45090604941d480eb0092042a043c483010d030615c80a6810f01ec044847b005e00c400384750902049409882cd055a0c640438f45042214c425687d6810f0ea4043824480f711ec03d8481117901ee044847b108e00c4249859308ea03043e7807b0422129c24181251166416440384eb031a1344621824d1b9501ee044847b01821f3c23a84970b2615144238031038e0564092848301d641643d5882f100e1c94047818d00f62c620e3c8af005e00c40038133129225d441182cb059e1fac45d81770ab236c2060c475011211ec2c980c1095a08440ac804924d1056645784970b261514423803102b221742af8ea31c2609246564159892e164c2a2884705d200bc087803102420ea482c87ab18b6311c0ac880703b64022060c02f000e120c09840898112193406040e984ba477429e40c1896a4774044408b806e3a240608ff6811312040928089011603a410a81ad005e001c23a848302620b340e3913f029d071e09280db08f6120c1d4803108ea416401780070262125c2a280e901120d34249924f00d60dc435c84eb0952053610881438452311a074c08b011200c4002804d028606b2046c4750269022e0758124811306e423d814d011a02241d485e3011601e40028051069a00bc0878031042e071c08980a3045a029c2be81f300ba099c2138989190a316c6368cad1866091c14d819d0f8e1eec3c6835703a617840748fff086a0f747af422d8f9e1d5c01a8874838f0ea44f381c70af9085e24b81fc838f279c4f4802f021e04043e087f9108e1e6413881d71ffa1832046c14d000a014423d838b0062125c23284b3038e023c1d481d10902023427189eb13d227e42a2843113e60a6c2b289f6838f0594017414d829a07b427184b2829b0014028814d08ca11ec0188007037212d424183a913d627a44fc89e713760a6c2be81d90daa122413387fd0e2a1a544fb842d07820804311854f13e906e606d812482ab036c2a2414d806202cc0a1c319063a0ab4092c02f000e11d42418134822f0c3498841139efa1d12080c4f7143213dc51389e681eb03d46dc803121160a6c62480fd177903d661b8a1901fa2eb206dc0eb05e20962046c08d005e001c06d813481d700c418b831b0559036e018808d20b1021e1428940805f00bc018805f8eea1274387405b8bbe20d2023c249037101068bc84b4805f017c01785a9010e00bc24b854508fe00c411f886b00b61fec0438497005e151441c82e90a52017c266804100f2011c003800509261e6c2b4808b0b3a103438191e90c1e0dbc12487d0810f00bc294805f099a010403c8031047e001c00280db060e021c43380eb08fa11fc435879b00b61fec2ce81e70dfe1c0c30785d301a6096413d92610249021e0178031047e14e4043886a81d700bc02f84970a8e16a429e40db806208fc06d886b090a03aa078c33f01e21a6c20440eb806208fc01780db10d614e4433847d10ba1094020805f0b56001c075825901ea040404a808f09be45e42584101805e14a402f84cd008200c411f84e709c22164048886522f20edc3e286db04e503ae0038031047e00143cd802f01b621ac29c88670b6a11f442e852900be13340208079008e098413d8277024a045c40b80e905d61fec27384e110b221941db913a81d305bc0ae860b0c0e17d4366822d0d55036e017852900be13340208079008e00c411f8497000e00142c985b100b61fec0f3808710ce14f423f879b02de0bbc2ce86ff0e06) (ReplayFast.packedGroup 6 0x3ac03c813f009200bc087803100f60594254809505e641640ba84e10bd60ab426682b30596017406d91d901a614a403b85b30146029403088190f3e21ec3e380930fc90296024802f021e225c3d2881d0f96024c3f440a3805e043c3d588bd10461fac3e7809382de055c177826b03f6426203bc049112a21e445d8061884603c202ec037000e469201bc03700ba0184254807b006e068c030805d00fe06b402481cf09520294017800709260d8c276807708e60dcc23f847d0b2204c41bf82cd1f8a08e4363822f0b421444092854f07e2134c06b407780c200dc256807700920d3c01b806109520174178809280ef017403f8005006e068c03081ad009a02c402484a909260d8c0178031055a45941668077014604b423840a38092124c276802f0062125c003854d0262036c23b83a90a8a0dfc6528ca718ae310c63486d515a101fe01880a280c30014030805100920d2c02e80370346124c05691d90d8e12cc05983e9200a1194080883f0e321fe403f85731392273c02c827c8167017401b81a3015a476436381f3000a01840288049069600bc0188165012a4164239844d0752074c0a1822d08d6044a056c05d006e068c024802f0062125c09080ad012a01ec179905902ea1384239854d02a902b601b81a302420014030805100ba029402480ad07d2401423282a30a9e2742056c061096501ee024802f0062124c0b28091012a0bcc82c817508ee426a030c06100f60d7a049c05d0092124c17b82f505e613c41bf80bf090d018601b807b094e0174024802f0062001c249834f09e6106423f847308fa17e412e905902620dfc04a82cd055a0c6405982a300c22b443c687c101aa1cda03dc005009600dc02e8049005e00c424981cf094e01ec0b28095015a0bcc82c91ff03d501ee01b84a703e6017405281a3009200c42498093055a0bdc17a82f105e613a41bf86c70b2208e411785a10a22153c092807b09a6176a05fc1f30b221b1c024802f092e10c4239844d0e1a15141d482bf086e1442049c005063a0b3416589290161017601b81a3027e01240178007000a124c02e8373026a024c07a816702ca121423f812104b20d3c0998051094e02fa099c03700ba024c0d18007005e04d40b281670266001425681a9009a0c840a380b081eb001c017805d02c204d2049c007005e017409a8049006e068c0a784ad095206b451b8209042a024c0b08049092613b41b9834b0b22001c01781350062125c8eb848506fe11fc090851107b2168442a884b1072211c13e80f50abe100c771414f800e00bc02e8135092601241b98037034604fc018816102ce0594242847f024209641a780bf094e4014232810110aa212c41c827d0abe292a05fc049092613a40f6877f06fe14442d0883f0e8a214c42a88390f82213c3fc817304e207e415d405d88f200dc23981a3009200bc0038005092604bc2a6805d04b202fc23b84f109d212a410684a700a20c840b8814711c902fe02e803708e600bc2a681a304b20ea4003812f027e125c0f98477089a15142aa8143017e4d8c29340f5809220fc3fc88390fbe06bc3d040bf805e153401b81a304b2125c2a2804902ea0d3c04a877f0752147423780bf045d0176017803708e61534003812f00920d3c0d1813f092e0c5418c815b012202540f3806905f20c042a283a903e611342aa8143034a0f6c28e846f029e01ac05484fd039a131418688f3110220f402e80f4839b00c46508c2d133632746448c6704a6324a0d2c037034604fc24b82390a4d056e23b8319005e11cc2a68049069e124c0ad82f903da13a40b8c0370952125c00285450752129c860805108ca074a0adc319062a00bc05280370346012424984f1060a056c11c85a509fa0dfc26984730a9a153c12e415b809200bc0ad84510efd056e0178451060a012424984f106320b74218802f021e00c4003800502e22c9c58a8b6b169e0a6c3cd886b02b6183c381859d0a523d8412e8b5d0a9a0f3c7824171809200dc09f8031000a0dfc25484a700a2430423289d31392272c1c8852a829b0124580856f15f62be41c887fe824f44ac3494121805e125c0904125805e001c76e412182c2059c06cc2590e41035e11e802f0062048416681270bb5029605284a109462e6a052c50b006e04fc11e807b014a229c289881e814b00dc285807b1e0a04fc11e80a501ae0f9c1f183e50dfa00dc78281a30aaa04fc41885b30e8600dc24b86c701b203fe23984770a8903662948049103a068c0178031000e036423f8537026a1e5c41a905901aa428206cc049103a124c1b9852902e6125c411854501b246c42d48c87071e3252052c50b006e00bc29d81250149035e40a88530a2a210a03dc1a3000e01ec1f986570aa90296285823d006e068c024802f092e001c249853b01b6097412c853905f60be409a809509e201ec13383d501ae029407f83df1005035e024849309e2142c11e82350f2e208c02d874301ae1e9a03dc02f089a0fca01bc14d006e01ec12e8497011311fc242853c80f708cc0a64037829a00bc0b0814d08f200da02ac8230a1e01ea01bc14d00aa00bc24b8167090a3eb4044803680ab053409f8497000e148c242847f1f5a0f64108803707e60152034c2d700d207320a6c13f009200bc0188497000e124c0a68131026a416407582cd012a)) (q (ReplayFast.packedGroup 6 0x4541198a5514ba092c7de8a5884670c9425d823b04e6006408a823301ea09f499491f316d909f624f8b3484e72c745298019022a170c594863f0496087c1188ab484d7127c5e9423b89760c9408a823b04d609bc3848271893e2aba137c49f152109ae10b823a848b0454737423b894a08b41928e15030a08ec1228e270afe38ac78e839724de1bb480c423b8b8e0c9412284bb064a08ec133c1151c5d097e2528251893e38a2123c49f14b1091607a84a31c5908ee3359215072e38aa119c5c30c5a08cc9948145166d08ce59d928f16d108be24f8a42845b4a640fc4229894a128c5a342178032084210ac019039508460de923683ff06f47ac41fda46e05ec24541f9894a127c75441f38042491a0e9d0210d9d07362528eaa8397129454b41af894a3ab20d6c19d21224d620d2c49f1d19068e95a8768830b008400c8a8682eb0ffc7b94173805234720b8c1d12551059e80c90bb205d0596281807682c34bfc31f415b849a2fca0acc67b06d1055e7908f2b0b3e12dc0c98191048207447c7900f09e105560ed8d0a829f0e440608f6e829b06fc90c41438a9e13fc0a141458b764864790817b2259050e158841d25d9050619c88e2827f08c410f413d8b8e497a002c005208904ce0029140825b001449e4125800a1b2a091c0050c1104860029148822f00144a84115800a3e9a089c0050dd1041e0028c82820300148ce40f5800a4562078c005208503ae0028fce81d300147f040e5800a3f0206dc0051fd1002e002800a8183076c1c880c080bb090402e40d7882a02e437140c18d6604f205fc005064e3e9c2a785050b1210442e785410b46159c96d8258816710bc234407f833a01fa051cfdb014502c60bf9068815b47e41fd88d0814b104c02d40a3a2220172049d2fd1969022e38f84a525f9021e1a8907480ff4084896407b8806093c9838f83258d01de0028fe680e3001424c4069802243b2030c2d504724b8a02ecf2b1e420d0c8c9819280ab015467d405b922e3ca202bc3ab0695015624e8d10809f141c58840499e3e0e44813404587f64d1a020c0050d3900c60068d1e805f013c0264007853618d2002c02f000e01540028031006f058407c4031806e010424292a3006101060228055092e001401b91dd0a820104024849309e2084408482810115011601b8041028900c60178031000e08ec23b8fd4800b015401b849700ee03a4024849300ee01043a884f1000a0c6428f8007006e039c017800505e204bc13d83150472012402080770ea201541a781f30efe121c226849309e20184151806922f207fa002c049008201dc3a88055069e00dc0f9877f005e039c243844d092613c413d813f092e001c12d853d000a04bc02d805d26c6149c022811500ae0b0c151818522f2048c0ff40618082012402a834f092601dc3a884f103e605343bf824103fa1d7455e405d800e00dc073802f000a04bc02a849700ee09ec12d853d009201043a8834f00ba07cc24984f126ea0a8c12880610299016e01b80e7005e015424b807704f6096c29e8049090e113402d400580aa125c03b803704f6096c29e8049005e039c243844d006201fc7e28a39055a0b2c002805b8a9e0fca002c055092e01dc29e804900821d441a7803703e61dfc01780e7090e113424984f104f604fc2938045000a45e402b85a503fe0b0c091818480af07cc024849300ee01043a884f100aa0d3c0a68ab72482016c5a7400580ba07cc09f80051fea01c41c28057022d0116024804100ee1d4402e803701ce124c27884a7008a0dfc15184ca80ef00dc13d802f000e0bf412c80e708ee04d4098807f1f89017602a8037005e001c083816111b50156020804900aa0d2c249847d08e611fc0188007005e04d482c84f103e60174151814d00fe13f4030c37f0af1017601b81f3008211cc23f8031000e00bc09a90590092124c23e84f100aa0d2c2c880eb02620b3411c807f00d245e4084841b081e13f41f8837f03fe01845804055806e11cc23f8031000e00bc09a905900fe010402480550db20a8a02ac04100ba1064024849308fa11cc23f8031000e00bc09a905909e207cc0a6840f00aa0fc4030c007005e00dc23f8473026a03ac09882cd04720124249847d006241642788041027e125c29386c3156e021c02d8b6680bb00dc003802f08fe11cc0ac813480ab001c017803708fe11cc09a80eb02620124249847d00624164278807f1f8a010424b841b1f5a20bc15184a7042d0106024802f0062001c020847f08e6025482c8134808300dc0178007008205940e5804511b6041a020c037027e01240178007008201540d1825f02ca072c09a809522f211dc02e8f6723b90176024809500d201e424b85290a8a0abc17c80e5099a096415982d301a601dc2d980a3014a01843cf887b10ae156c2cb4055808200dc017849700aa150429e827b05fa096423b901a80ab0124017805d00aa058c04a405580ba0be4180805480bb010401b805d00aa09ec978814080ab084402a405d805e001c3424055827e00bc80e805d008200dc03d885d21d222dc24b852300a901ee017901d008201241a78037000e07cc12f81650396050c03490e9026a1a342268245018217dc341405d80920d3c44a88bb10f2214c465833f0a5e091a020c02f02ca012402e80eb006e0104048405d80fe) (ReplayFast.packedGroup 6 0x61c84443c1896e167c48d8902876f191424f832301ea128c74b42638946098a1d5c49f0946395a1d4c0330f010e3e596849d16690e261c8934e870b3afc3528ec286ff007455c43739cd60dc624e8e9486df128c63c40b18b763c8412580b116f90d8e11892b0869b0c9c35243498ebe3ad215ac187031218f2138c54f0b9e40fc29f426f830e06047974247894639b202ed1610a7e0fec02e423b84822dca116c4a503e1072e2518ec8835b127c7594115973a007c6b5410787164a92019c1130065011e1cb9018806700cc3378107008e468c05d88fe808f0b3c019c325022a06b42f48ae708b60e2c01981cb008e118c122822d1a8e35646b9823b184908b6123933e808f072c01981ad0bd20e2c22d84bb064a011c6a38af71ab207648db8d770a0a036c24090c8808f00cc023822d048f197c7cc41cb806604540d68ae708b617a419281cb074209146b58d5b0cbe309a0e5c033069200cc0d68247022a17a41c5845b027609bc116865f1586010482e81ca84df3514133c65f1841091e0198349008f00cc08a81ad016e0c9407885e90716116c023849d15fe283c00a81ca845b00cc99f4047a3ca00ce08a81ad15ce17a41c5845b00660c94116804708c60914252825104fa127c63a823b1d8d011e2f4838b09760d842ab8247094a011c13782bf080209248b18f6d04ce17c422f81d9268a1844223426f98be1b24734921b206a4aa2023cb1f189a38542008249008e47f415a8686848f0c9407884a504a208bc0ce8013091607c2122c0e900de04920d6c1ad006623fa08ac11507122b9a108c13b24e907fe2508da68397076480f8f3b0699045608a81ad806612ec1928cb509421cec6604185893e38d208ac115030a06b42f4838b08b6118c25d84a503fe072c05b8211153e2a3c532823b83b6099a108c0190421072e1c589b902a2057c08b800d04222a3c0e58a64842306f42e190190c5a10047ac8c7683ff2efc70a823103fe26e405b8c4d0492100446b821e83ff05440af8c4d0397092420085f0835b061408a85e90742072c00c8115030a17a41d08463094a388c75581bd243106160198211006606b419284a5037a00642df86291eb2128c68080f51a0504560c281ff047617a41c5824504de12ec1928115048e07648db827084cf09242009010847700cc0ff8211894a29a20ffc1ff0bd206141c5801920320ffc1338019042212ec19281150475099e00c838b20320ffc25d832504cd07fe0198325035a00640de82110b8618b47ac8ae901ea128c57541ad806623c20c2c1ad06c612941b792030afe061493f81ff1e3a2b2a0ffcee50b86299463b862d03fd06160c28c4d1c56417c58f436f952e2cfc63780191dca388a1b1c4a51c2a398c5479203003206c60de92191cd506b601981b1094a06b405b85e908b60e2c1b1836f14ae045c00681fc86df116c2f4838b06c612ec192821709461cec5a34363816e061458f8e23240616fc2bf8f95010a05444dc41ad95be33e453492030032170c680861b035a4c544ff89691a090d360ec85d88363129470a8a8f0d923422019c1b100650d2e7cc8c24861b2ed46b542ef985a3c9c6cf42b9a21a30ca100cd6b0ac2309a0e1cb0315fd068e1cb86dd16e623d2019c1a3061a041c25d8325038600cc10082b9022a0bba100c107040200ca177cd77027600540208a128403351c09d801505dd00ce25d8107171e0c9410084bb020e2e3c2ab85c723fa0d342e1861b1ea6090c01941c3861a041c25d83250696070c1b18709022a0d5a1b1caf7003629420e1c30d06960a642e1862d1f02070c91643579aee006c53e434d89760c9408a83251aee36a407a93248403045458240338b7e3e542e386bd22520e5c0f08663010600cc10081a70c3e1be42dc84da8697041c4a941a3820e068c1a4d2991ad5068e09d82f5020e0c340d1833f0b8618b4799832c867f2be49018b00865b35249018d5083470c340d18313853217120d1c30d0ac204ec0838af31a9230847a982410496355428281a2861b041c6ac8107267d0c1e1f08b9685eb003408b42ef8082280a176c01f15650b763528d9e802f29cc00b8b9c820f044c08342db897614242d342d79c4e47cc9948ec101b63b0a0a6c4a51cd638540a68e68820f041c167c4a5058d06c625d83a503610b2601082c7893e3af2160c4a5057f127c63a42bd8716074447442bb8202276a15ac64105690a96252827d893e39a2083c22d054a041c25d82b9064a11b4010801d04f90ae63578641218d09ce00e8bbe820f08b408382a509760c9415c827304cf129413342738d5e09cc1258641033a087c11889d6857312ec1928101027604545df8e2f046243cc35742b582fa087a158cbe70d4a2f8a157c02124390a9611684bb064a045425d8a4d0d5e0a94357801d0b8d0a962e38021179d0a8e252849f1d95091624f8a8a846708c408141078466091408384a5150e2a3c54d8455234646f405c8a9f1e4e2992083c245045a129493e84a50976171c35781071545091611982450032170c31684a5054606f47ac922d1cce39ac22a91bc854712ec71385090b4e468a122c22d094a12ec00c85c70d5e170c3168325054606f49168244854712ec2e386af020e38ba142cec101ea3afa13ec11517cd09ce3578f7716f908ee24f8b64846712ec192823b04e6))) (q (q (ReplayFast.packedGroup 6 0x22c05d8bde820704f400e80210206034410980010012106404580b716f22efc12484010612128c5f180f5245504f608180d104260004004814d027a022c05d81750b8618fc1f29305226a129414241758002084c0688103029a04f41f1808a827b00240ba846d027905d625b875f094a0b5a09ec9ad0b8618fc2e3866b02ea092478e915d0336066425289af177e38ac1188391027a3c7c0ef821d205e198c1dd83fd052219620bac4a524dd053608180d104260004004813b029a022c05b849f084e31d20a6c43d02ea1024352846d1c5d040e10983dd0206008400e921d06ba2efa081c001029a022c05d80d1001206c40d281d5067649cc5ef823102064c141c241b18002053404580b701a200241ee813b036212dc07a86a50376413c02c84a303a231e40e98ed4837731bc16192b0836304ec12881b1093e18920d8d2b1046205145f1414d81a2084c00083dd029a06c43af81bb004200749388bbf1e4e2f8a0ddc75f0376128c0e685c3265206ac31681db250a3c3c05f8f0c839b1d7c0d581db039906ee0c280b90b8618fc0dd849d189a44d471680b1017e38ba0ddc5c30c7e315489a80b11cae02fc72c41b187ba000410980d1029a06940d88021003a004c753927114823c9c9668ebe8363128c0ea833b1d824cac2e1862d034a4a3c21241a59c660cec713414d827606940a641ad9c464b3451541a580260ad47118f512001053609d8009029a170c31f843d1ee60fec82786a507e6431c756414d881a0fba068c2630002002407a81f30299033e1f38e2480f73a0c24e8e6480ef0084236400180ee01ec88d83db21f20fec22c832707ba069406781ad094a48740d882310b7600047d885e5093e034409b896b024a05443248c748363487421189da835b446c1ed90f907f61164193810101d604b400684a5037608c42dd80011f62179424f80d118ea04dc12490e312d5033e0d283dd00ee01ec88d83db21f206b4252921d036208bc1188233019e040c51e86a9148d08ce85f8c6e845f48744ed819d056106c690e83c501a616241e7823307a906b622c83270202015c075812d001a12945ed836318dd069612f803307ba01dc03d817122360f6c87c83fb08b20c9c0d681b104d600742528a33033a069462f80cf21ae08dc21641b1806601dc0b890f907f606c42528a331cc61aa42c48e6f21b6317a0d8cbd10d522f640148bd2835b0c9c08080eb001a129412381b0834b057c0748125025a019404782bd0121062e0ce801322b90436118818a80f70f5c13e807b021a12945ef8e27148208c40ce842e821b069403dc27d00ee0f74252807b035a08bc0ce842304623d2c12082490496043468585c30c2618fc0c5d105031504366268e2f02be03cc08684a305023c1c7164423833a342c2dd80b10b06055c5f341ad835a01dc211819d056208c4128842f8b86184c30d863f031644140c842b197b62efc19185c30c3644b45be82b088470f745158a3d13b608c495889ed0c6e1074211407b84fa129403b83dd085e08bc0ce81bb1c2a418c68585c30b7619ac0e881db0c3639ac0c98157048239bc686807b18bd10be117819d1c2a398c19185c30c36128c896842d9cda03d47354427849216ec9588f21076f05fc0c943098722076c808427d84260f7403b8427076e129413e849f0162128c5f0823125622a7408080a91d9231d476583091e0d0ede1db85c3093e186c31684a51c5206f41a481b302fe086c0c943b7894a38540de85c70b86342433e862d03a2076c0d98e6b051a0f041db8e6e884f084c1ee8033084e129424f8a9d02663aa2213c25f094a0d742138231069306f41a44427837a014c73192cd039e39ac1c581db0aee43bc4a2435d97b64b340e78be30b060e2c25f8be08613153c24a815f20a2023c1c581d106124624138859f03d50d262e190690c2634240c6818a80ff074484e407780fe008490e807f0042006400e807705920c9c0808a6080ff12941ae807f00660d2486b849f0ebe3b1a1a4ce25064e170c30d8427020228fc0ce912d0691109e2e1862d153206f47ac8348810f065c04344259d1e4a14781407f80fe42fc1ae4423944a291a1aec077059d01fe1ae8423094a28f4711807f0ebe3aaa211c07703a90d761ee81f900af0d7402b41b19c2a06c4547407787ae01da20cc2b50042094203bc08b042610f403b91c302ea127c1fd8409094a072c8a78eca8813171c33e8389029f127c2528ec680ef084c0a7808b0812127c2068077094a072a03bc4b7093e140403b84a51d51103624f84a51d524a7c2e4928f1d8d102610983ef01150fce1d584b70a0201dc0c243efa696061202ec59f0a9e01720b8c49f1275053e0198171003200840098e65001a0484731899d151e28cc080849504c60084045843d07ba004c5198019151e053c73580a9076e39bc2cf854f1cd2173c29f81bf048211fc8da9088876f00a473441718066022c4ce83b70f02170c31685c70cfa10f4817838902ea12941c58e6b1cde12dc2cf8e6902e213c21f4c4a51cd50ede4ce83b707d1091e07a824687d7140403b43e9894a05147354213894a06b601981ac835306a410943e7893a39021f2c4a5240d0f8e05d88f887bb07c41ebc01d004206ea1e3c1d904960f1a0f8c4a503e207f412f43d598de105475643cf97b62f7c2c48b78878f) (ReplayFast.packedGroup 6 0x10460de86b087fb0a6497343e784622ec21a7c29b25cd0bb602d81f100b605c2165c38300e907c648f8d6c820f497454c80191ad9033e02d811303e202ec05c808b05da0f9c1fe82cb08220d3c1e98107019d0b2e02d83fd01720b2c1f343fd961e000457d43e79852000461e42cb867a016c05c80bb01160bb4165807b069e0f4c067838b0c850f4e75a849d1ded0ea697b8c7083e3013c284890d00b6044c1e983fd03e237141d48d5c83e310dc0f88d911a6e09341f341f1886e07c46f78db5252e37b221bcb0f03e22bea1fecc2903e230f2165c3fb0596239c6318c510e1230f2165d2ef059637cc1268dc487a7016c08982ed85da00041e8cd6d003e2e7a176cd370042374a165c0011b1a364461481e10d8909ce80981ce80b709cc22a805a84e70d8413982ed11aa1044284804f069e112c1e8848107a60fe42db85190aea3e8416682cb1f250bb602d82ed218a0bb4139805b001a2cb473780eb1c2a1b246e08ceb07fa162462f43fd8de6415c48a435387fa008400f8b7085db016c00680eb04e6022c847800106a60bb457b435386a6007c5d48709086d0d4e1a98709087110be6b9801f17490ff6612801d16f10d4e1a98d7686532bd40108b2c856b34cc00c8a8084e709cc20891f904e6141c208805b085e10d415a83fd06520e2c95043fd93be27fc0088b8a879f0abc865427384e60f3a1bfc2ed06fe2bda176c02105d90f3e1e7827307f911568f6860307762982139c2730893104c8fc4439886e2efc00e8d46886f008400f8b9687fb016c006827301ca022c2068435086e0ff43848d770026291a1fec3fd145510de010801514261c24501440da0fa1032139c273086e016c561802115950f3e1e7805a886f09cc02d800d01d6022c21b843915ee2bd45838b05053a3d8c19b863f088f3cf4969443980422d242118b2c886f2bc40108b0a886b277c5198011179d10be2178a4f149110be008801517d1109600a83fd80222efa139c05b04e60ff4611801d16ed0ff6212842f186a0ff4619442f803a2e14216c24b030206243608b7c884b307c00e802116f1108e124818103121b049634419803e2eaa206c4c11a65102624d8ba284e7016c204840d248e09cc6bc83c78e16351a139c2730e160f1c76c440d8812016c010801f173200848f2870b265d1026847805a87e73f441c591ac87d339b424d8e6880b7016c1f4800108122bd402d83e9000210241f9858915850fce02d83f307d200042048b01260a2bca204c05b07e60fa40008509081a10442c48409185e171c1ca81e11ea61af42f3440991aa022c00081530b7e3e5420c8d63081235ca20cc395255d102600082490811103602d83e9000210346ac8d7700b6092c1f483f3081a00047a98d72881b016c1f48001081a14244868f98881b016c1f9840d07d10f9e78e8f5307cd1036000840d1ace417c6d4440d849e102624e8f531b3d0fce3af83e885470a8c32d43e987d20f8e0e5841107c6173a1f4c3e907df0a9411943e987d208b410243e983960fa402d80a507de0fcc61a83fd8daa30821f9c05b1e3a07644a943ef986636c43858d5487d3072c02d80b1014a0fa46568ee51cc10fa605292b318b62f2c95843e783b235421b7c3e5094a0dba1f2cc3109423092131c2630be5070e11481c287c7104496141cb8e020f5c0e58d7087af12842528da086531104816829d0cf23d1c37391ee84fb09f46bc42e79bbe0b9c5f94233a12e358205fc25f12a5016e158805b0b1230e44a78db900b60ca404583d707c602fc119840687c70a642df91f30c5238247888b16865336e402d832311aa0ca407a83e3046700a411943e39c0a2c6494b8e0a86530ca412680291c7e380a1eec49d16150f5e3af805a87ab167c5084141865e05021e9c4110e9d0c7617982ac84170c74105426984d2152a108c21124f50f3e4ef871687834c6c31243bb804249421c2c327000905be0b785e0816709a4059435d802a310216bc5031dbd0b0e99a8d32857b0aec251894e85774af46ed42b58a0e02ec588405b80b636e2158cdc1052312746e4428584622eba140c4410e9909f62518ed684d7127c7664251804a002a0efc41303be0d3a123c4a5046f127c6eb4233894a375a117c4a1194508769978d78840b425457f41bb9ae637546bb405b8376016c1098205129d084e3198dde840b104c8fc829b12aa08c424f82210d4228820efc47507a506ee02d81bb01160a640ef8af11a861e4460f41df853216fc2fd81df18922b14220876b0239077e2e1862d250a381c0ef8b12837706ec4a741f3894a2d2a0eac4a51da5059625e8164837702ec2058edb0a0612942518dda80b706ec20981d500b617ca0eac1bb0826016c13141bb83762bd46118d6903be32cc05d804f1ace10e40ea8d62837706ec04581f3167a171c220829f0b7e19f49699139166907ce102877b03bf0a7c3c841bb817606ec0278dcf161237440eac4ef0b861aea0ddc43907d103160e881ba818703147ec83c901863d920e9c6671e5617b432840c788060924958906d018e3c920e6d0cd098d06ee14683c0836304044ee41a584821afa0cdc0a924460c6c9a08fdf2425066615d8a6082eb1164096414d887a0a642648f8d213e492209ec639218d040e0de863c81a32fb419d8bde800304f400e802101a200040818bbf056a)) (q (ReplayFast.packedGroup 6 0x6b40b0805f0172013c045827d08820a747e8838b06d219e47a386e70ece3d8c2b185131da902d602d805f0172013c209832302be03a42e6901d04f6096c18c82f905e2023c89280b48077057c07485cd203a041401d825b05f2023a0d6c1ad02ca02940b0805b00be02e40278413209e12847088dcd1c1e38247e8838b0c6e46b466941ad82ca058402d805f0172013c209904f1bbe37646ee8dc11fa20e2c31b91ad19910296052805e82e7090480e41658892017a0b0c58900bd057675c873f1d6901b60f08dd280bf0f8c02f8e9900be04a402f815d00b601b4966904f07f60584127849d146a41bc5e94161849e28cc8378bce80db057402f806d06e605840b281731d163a140ed84a10d9e3a1c30b82d70c52480402a417380be01b40ae816102ca0dc40b0805b00be01b40ae8165049e076c36790890c36185c30c81b71e7a1ad436881730ede05740b081db0d9e186c02f806d02ca4bfc51d4173a3f2073c1fd838b23760d941ba837b209a2a520b2c7311ce239ac0ed86cf0a6a185c1fd86b520a9058602f839a82bb017c158406d85620004119405f80be3d140ae805f02ca09243af8fcb00da03ac0068bf30e263b62036c05b02ba4b3402f816504921d7c7e5806d13be2fcc389406d8e1e291c94e801117cd017e1b9805f0752016c0ae816500be1d7c03683c7049605cc0d6849d1942058460b41ad85360a6460e41738e1e303c63e8161888205ca02fc16502ba1d7c0b0824b00b6413c1fd83ad035a017c075800d08c906b682783fb075a43dc7ce863903a23ec423141618ebe092c02d92cd067a0cfc0d6849d1cb6338c0b08a2c835b06b43878425253905962038165187105ce1d68f9d00fe49220b2c05b02ba413c1fd92cd06e609340b2875f02e637d450e86d70c723ec49838bb082e7093402d92cd02e603ac16b800d08de2fcc71f8d4282e7089c87b863f0c763cf40b992ff145227f42058a2082e733246ef8dd7088244e4969416580b64b346d98a170ebe36fc0b08cc505ae36ea0aec15d1e8a057413982491f96059411780eb05ae00340b9422f871e34947689337004236a20b2cfcb08864c140b281ff801a03aa0b2c00105710576139824b02ca07fc177815d05ae0a040ed822f18ed0a068998cab18f9057602d827302ca07fc177846906e6092c12e8079047e0a041e98c19194e0a648639109093a128431f863b03ae17fc372815d0882322a0aed24902ba046c396856287a7092c8868c1d053616544b342ef85de0f1e16b836e85df0dcc1778c8b221a0152177c28105de00a464e42efa21a2fda140cc77221a303a0ffc06d02cb09cc125828102ca03ac16b800d07f205ce9828bf3078e128478a4165850209cc0b982ef094a059415c81fe82cb0dcc0b9816485df092c38785bd253a076c2118d7282e70a04139837302e6015488683d282e700041b982b900520bbc0b9428184e6092c1b98281067f0cfc16b935c867f03ac00682d7067d0fe616b83f8850311ac140816526b90a061408e2a88d70b9c00091e485cf00046a34273880e30e46dc846b04e603ac00682e701d6003416b824d094211be5f98e1084e736e42358469049a0dcc12e8227047e259c238827308dd11c66f785951be909ce11390f70c7e3cf497f82730b2a18ca139c3611446332c139446f9bb216546ef446b82264c2c6e980291bad11a623e92c288cb092478e85c103a217b4231d0e30129102e1bc92d28573022c79382b887f30fe488d43c797e63b4a1cec01f26510a061408cda871f3c9c6008d2c82e705cc02a437380b6102c32e433f9c5a43b45df42d781760b5a140c10f0e1e38c470a82811c49058614e816121ed0a0e2ca8282865b12140b682fb0a890bb62508e8684d73d5c6e941e19d6a3c9c71241df9cca1c8c75d41d59af2006c53f415b894237c202dc05b24060bb2067cd6d020e00540998a0a80b7056c1c780cf02b6016c0ea826b1845033e0ad837302b6033c001805b234607546b481e11a6107560ad82a480b7056c02d807a82b70754067856b0006003402d81df1b1a36a40ad826b185d056e02d8d8d234636ac19e815b0659077e0a781d583aa081411681d5819e075419f81df04d60d2a0efc33f0006016c0ef8c28867f000c19f91a3073a087423483c6873b0cfc0068003234608741a78d2e867f016c0f8426b873a3f420eac0cf03aa07cc006834f04bd07ce252826a83ab000c02d91a302e1033e06781d5046507860f081f31966115c8df8d670b2a14d413183fb0a060f620f9c1e103e6359c127913d1ea60e2c0e7843483e746fc21887331a89075615280cf85da033c19e81d503e60cfc6d58d3d08c630bc05c804f1b521b541964463867a0cfc385832c83e707cc5788b0708c62b0c05c811688c7300457941f383e6118c232811701721274616870b1a9d11a638591e488cb4c84231c3c51a66078408b80bb017249e465a846f267107ce6bc8d4303c2045c05c8bab186a007c78e41d585da033c0f98117017202ec0ea84a51bb22f8c6808c77003a4ce20f9c0cf08c602e4234846503e511a623180b90176033c1e28469094a11ac0f0846f20be49c421b8c0e88df492c815835288d733248478437175d11a605c84a51bbe31f45f481e1003a3c72232c4a516162b2c6008b1e88c7045c176444b893a499221bc2312005) (q (ReplayFast.packedGroup 6 0x171c33583ff21c20a861978f24852f35646b68117001a34cc01981db234e35e201cc03908a503060558024807302fc01c80c1079e0a4e1c882818cc6077e1959066818300e469983cf018216ea0b0cf271a6500e601c81df1ada282c04580150b8618b469b81611ab900ae0ee839707fa0a6478886271e56175c01542358b7e18a49478d3883bf077c192800b001a16fc3148235196634c401992011ad108d62df8629264200cc0ed928f19860c3c80f41df864a002c0068cb50b8618b46ac928f1a6500e601c8d6d1b12282c00a83550cfe2bec11a8c2903be23b211ac0391ada282c1aa8d890502282c1aa823485030fec1ff901d1b2234dc120825703b63dc41c58770846b0d0c3338f5b0792077e1f08b9e807300e40ef823484fb281450a8a01180227920efc36b1b7a3e640ef88ec846b01bc0d2c0331a6501be6128d591af230046994039807201ba0b9caf125762c1a037c117001a05cc0d2838b046a2b9c22d806f114908d60638765142a26fc1a78a04834b17a40639333072e198c1aa8dbc82e7009408b40c79ab235e41a78af68073031c055838b034a031c14981730ce200e44e24173936e35bc6998d591aea2e6c6bc907103b608d414d83fb02e63d3a0d2c38b018e0a4c0d28d5f1ade28346ce8d3906aa0a6c0ed8f711e9a09047c48d9a834b0e2c0638293050200e450289d5140209f41f081db0b7a41c4079c2410dbd00e619280e906aa48a433086650cce19ac79585d10d6a3d1c7bb849d1ac2014c006815f00f206940e884d91fae00e407d85cd01e60fec1208f1b12122e520d2c00d02be023c8928097051a00e40d2822285030e2c19e8d331af2076c140835f095d02ae19280e902be0254828806501561dcc0974293864a2b9c22d824485030a048148d76850335bc1ff8d76818f0c94063427d851a0a6c80d845b142909ce2188265882a42d2117c391131e34c40ed83991e3644b49008f591e72136c149829704ca07ec7d985b882b30a7c0ac402b80560d02113cb711e4e2e520f0c29b0b2a056204cc34f120a4062007c00f013104e609c8b9482cb059450a402b8056020a0b2c011175504ce14e813282bb092490b840103a5056e5398101141104ce21f8f7e824f06f484040cf87f618da058c42d0161031e01280e8814b45bc1ca81dd1fa63c42042cf3b010901b6036807b1aba01ec036878080f701b403d80a523f2073c1fd838b018e431425287491731031e6ac800122ee39c2052c04f054101ee158806d80f6013c191812702b604cc6b6833b0202033c53a816500da36440ae91f9260a1074614406d80f604cc6b6806d00aa049c0ad80a5009e0cec0678323020229d40b28afb173e0f84294824b018e30a401d83fb07923f647f8868b0d2608946c78fdb0c8214cc36b85470a42364a0b2c1d90b8618b48a38d8a82b701ec6a5813380f605c2093c07b04d5029602792051d6101ee052807b02b6049c1bd84a502c9049e0ad807b014a04cc0f0801f094a1a3c09341e1a3f2073c1fd838b22ee298a0adc0b500f60294099800102b60dec8fc81cf07f60e2c1b286791eb60f240efc49d0159056e000815a83670fec01d4133809e0cec099416582ca4844823416597560f848fc81cf07f60e2c843415b893a29e2093ca5f268629fa052c0a500f502b61f08ba280f702d403d812702ca0c8c0ad81e1053606cc22a8273015a4acc0ef822700760fec8fd9176844f2d2452b824b082106ce0278d6f153647e400c81bd253a06cc639862b083a3d1c7b18ec283c3013c7628d79154a47e40e78019042e0fec1c584271696412463e92cd08621074769901b1db2076c146909282b70c8c078815b053607841138353184a08bc0ef42278876092436b83590c7d07860278d6f03c231cc76184232539056e19180f1009e3b141138ed917d2056c63e427388aa0784056822fa3f2073c1fd841d071645dc5f4836318f9089e20b91f883c3013c6b78bdf23f208c400e841d256231ca056c0ad1af1077e8fc81cf07f60e2c8bb8ed917d2031c63e41ad81623b0a0b2c165093e351a0b2c04f024e3af48fc81cf07f60e2c8bb8ecc82b7092c0b24127816a056c09341658806030c063415b80020c8c0e7838b02b61a946b981db097e35c20adc0011aee00a46b8412785ce02d6985831080f7022c036c0b500da01ea083c29d1f5501b605a806d020e049c0ad81651b2202d4087804f12d21bba0b2d10d0e1205766c692cd15f5056e05a8d4a824f01b405a8d6c820f01b405a8d3680db12940b2800102b602d40878ebb0e1e47e41fd806d2076049c75b406d816a05940d68b4100da4b340a1815c80db3894638806d266e379c08341ad9c4a00040ef870918e2050c75c4165894a02d46e941619a964a3c6c6415b816a013c75880b5009e481205ad29100bf013c02f80a5809e365202fc2c71add016e4e68334809f017c209805b0cba02940b0804f00a902960b280b4809f0584052804f05da3992027c05b00be02e40278413209e0584052815b02ba128477f8efb221a39120adc161014a056c6e9416183c20584052935082c3016c02f80b9009e05840f08165014a06b405a8413209e12841138d231a5234ac1258abb19cd089e0f084a5094202940b0805b00be02e40278413209e369c6d683f31b5d07860f080a507d107860b280b5014a) (ReplayFast.packedGroup 6 0x2b693d835303f5026605d808a80cb00ac02480bb078a35cc6a392791ab2058465a40498056012401580651ab204ec6af4065805600ec0238065027602640648d89015a32ec7938d38815b0e4409d80ad24cd03260198d38813304ec93d926b003e08d2032c02b008e06946b682ef0075011e0158047017602e40328d511ac610bc65f8c2f266e34f2032c065017e4cfc05c80bb0132007c1138b86813302e405d828101323e62032c0b900c301bc6a340478056011c024cd730276365a023c02b0cee35bc6bc802b0076356414d804700c234cc06981db24ea2e6c0da843f0c5a00fc7ae80c92081011e015803b1ab205d4015803b196a02dc037403b9a8e04ec6a6402b8056114a01cc11904a100ae05f80470076019419e802b06c20ec41c88039027207740ac812d03da435c0d38529218a07742ab8391078a03a40b390b312c20fec36e8f3500920a541bb8599206611120d3c25d12ba192c6988b7b1acd04b6611812d02ce022a0accd5901d242cc1fd86f10cca43646b8413986fe435a023c03b00ca00ac0378293008e43140ee806f072204e414d83371ef104e620c806e80cb00e4015803b01a6019409c9333025a022c0ac90c502cf03a414c822f2165056601c802b21ae0192096c1dd0aae0e441e2810f21f20fec36e8f39215a3c7c02482e306ee04b209cc55707220f146ac8af703ba03a485983fb0dba3ce48568f1f00920b8c14c8461025b1994351923481d310c422c86890532022a032c02b007600e41c880e900ca099421883690cea3cac1a0833305250196149801f218a01945d540e99ab235e457b829b037609cc34440658536091201dc02b007200ec03280e9064e040422a90d681d30c9c080806f08aa0a4a032c06521ae417421a840d04923c9c18490fb01150196037835d04f900ee0b3802b00720c9c0328101007603a4537801b21ad03a61938101010a022c1c8829901d204b4132843106d20e6433c81a70bfa04e2096cd4106ae0c4a074d10d264100ee01c832700ca04040b3802b072200ec04580e91ad20e7c69840e981160e44074812d225e12840ed8d3f01ae3502096c1d5050103a688681591a8500ee01c832700ca04040b3802b007629bc1bd8263215a035c0d9403b864e03a4006803b025a078428384150dc648220f0d2bb1a8104b66d88d43082a0bb201dc101072214a401d83fb0486350c0f084310259090e0ed906080cb059c015803900ca0f3c86b40658722090c032808b061e1e7422083990cea3cac9148a0080cb0e44193806508620da479c867507f63cac790901d2452090478d8a0080cb03a4032802484870d7450a416780720c9c0b3800b801a002a0acc595088205620b3c02b02ce00e20bac3131a65059e1c881671ab235e4699829b15760e64125843104ca35da015c297123e0bd4015404795862c1c1948c0115e100ae01c91a300560a5c023832f02ea026460381fb8626307a0bad1a3050102666009320808f00e48d18297265e4cfc01c829700560a6c02384570cae0a8a023c047091e140c04c404788ae011a04cd039071622741b7404787b20fec1418f9880570a5c0fd80471aba011c0158afb03ba0e5c01c81ab0132022a015c04700563572092c327025900ae023802b01160c4c69b402b808e00e4193802b020202146c98d3703b60492042c32702e9011e0158297059a00e4042804704860cbc0b9c34f02e5011e8b983fb008e4cca121cd6919860ff458340858082115c13291a308ae0214195824302e62bd2121c2d704850cae6b3834f16090b5e14d933e810b29fc5838bab072e077497d901f0bae0212166c02b052e010401c825123460b5c1974251864e115c09641258356022c14d85bd1e9a09046c88415203900ae14b802b123d01960af901b024a0b3403282ad05e6023a015c29700720944195802b061e0cd45028cb315ea34c41aa862f24010cd61a7856d203d0cae8d1845704ca4cfc997829b069e2bc458281db1e9900ae0158d69006634c2015c28100662804657802b15e109468d1825102320cac197cd691a620c3c2e2432b85020c3c80f81db2641094619382508503350c1898cc2848b2ea45598243872e375208cc32708ae0462117c3fb0db9046612283a506d900e6229866f017e00e408c8060834f040453541198b0e3e62030cc251ab234cc200824918020c246bc80331ad900e60308d6f007236241c88ba1015b007c140403980c2357c6b78d4d007201043888d390066076c8d38d9c80c3069c0568d4707222e5c1f0811920e235541fd935d09fe153c2a0825507e2018208cc3ff048502b60d38391015a022c1c4843d0cea19e433e8f210d6617f42e48119045e0a647c69049047708ec08e40ad834e0bbc05690c5052502b601c81a705de0e441b0833d015a0ec40f6832b03b60a4c40080f107750cae8478280815b02b41fd849d05da34ea056c49d01590bbe69981db221635c2176c1db072240741208f1b1f3a186c1468f3d0d22406a173c33711c102b60568243879242ac34541a7817e0a5c01c81a703f7003400f8117173d069e1738d5d132e266401385bf0b7618a47908d3703b63c6c8968f59203e0b7c12181fb034e0adc32942e7a67e0b5e01385bf0b7618a435a8f21264200cc0ed8f591e3644b426b901f056e0b7c12181fb0536069c4d486528573))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe20b2ca4913da29146008a2a81e73cac0b280f3124d064605483af038d021e7908f2b0682021c0c8411d887a0472022d1bd08f2011202ac43f00a907663e68845031a2012061c2490802030a0eac2990c6906ee14d81ba839f171c349829d208210fc1ed8f86837718d41128f0680c7451c1be8fb503a2459c031417382e617020b2cf2b1e421bac914414384921852072c5ad060901ee2a28473026900962188024805b00b41a14071849230ca037c14303a901960a78452802f085400b403f840a00fc337806500de34d4191800f1a7a01c407a82c280e301bc0328d35001e34f49018d37172a350c21d8d33211e4c0a037c065061a056419181cb01ea019403892031a96364c6ae806f256501c6038808b00f610e410e895f25e901ee2e1862d043a0fd497a81ba80e3480c0368071001a10d40b2807b01ca1c2c82e40718b86171c3168693043a3f340e780710375073e8b68d5883770c1c6a340ad88fe0cb2032c03f00ca19ba038c1d9239101964a7807100ca06ec1c980ad07fe40641738d58815b35dc1df80ac83770e4c32d91b703b202fa032c07100ca011c0e580bf03b2073a032c1bb1ad201946ac41bb872606ec24e80651b4906ee6bc8d4703b225b2032c39300c901c60e5804700e200cc6a581d91ada073c0dd803307a1073e280859f0a9e09c429f838b07a901c60388233039e02fa091c123008d01c60ef8046807f02fc01f804f061a077419386a503ba01c40efc1cb024607c2038c1dd0a0e0c9c1c9894f03b208cc10e81cb00e24724138862709ba0d1a0eec75f129e08cc0e7c2a30daa08720e2c54f0395069e28381a6837702b415c8d9081930e4c06441b3872640c20d3c325097201c20d2c4b9070905ce2fe8f4702e5068614d81858b86440c31f8fae81a3034409d8bda82eb0a6c0df910282e73d6c14e843f207608ec111416788064a0a0b0c021002628f20acc00f08a5050e01080191549050602781f88273011c6c0412d881e43e2083c00f1ae503f60fc8d6a81d349dc1b340cf803a0982063c43b22720d9a060c49f156102ae14d8ed2814b03f48a1409d830a352204dc29b0dae18fc31d8f3d06ce44e46bf40938152008c91140838152008c0254061880a2f148ea405f826a3f140984045874a444a018c4410ea5003e266803f001d009605c8264801f0464007806d004a00cc4a7400f8466017c01880bf079e081402281dd072a170c007901f0b7618b435d828f0bae428c041809d01360e5488391a9038a18c427c405f823200940f884bb00660fac1614057887a3dfa018c23300620464012805f00ae32c403d8d2f00664d2c6a54057804a046402f803100ae022c94f85c9251e253a02bc8ef03e100c60128557021e00c44c7898d140a10d46a28d3103b6170c80f861b0c5a44b40ca8f59033e068416f82b70c9d00c6012811912a60f3c087805f00620484108833b260a34ca018c8ef03e2253c0ed93050062407c218828d20360d2a012c047004a013c186403f809e0462012c025007e2e646b48d311a8a32cc6af843f240218b47ae80a4807f0464030806d0126015c055803f17422bf46a68d6f1a72007c959403f81820cec0208455007e2e5c55992b3172900fe1f0810714da00fc52840c197362bdc01f8d46815700945d58d570502007c6bc40578232015c030c02500c2357c5cc8d69086a32cc21f85c70d2602968d08d5880c3018401280a51742283457e8cbb00220ff46a64093804a024a052c061004a0294055843f079e03042e386932342031c6a340c1972e0ff455940ab99622b5c4fd8b87061e077479640a582ca330c58383fd1aad018608c8025043a01846af8b99086a32cc0528d5d26ae3562052cd5f014a32ca030c11900be087401280cf01160a746fd83cf008e01840608b97140602ac6a340cf8cde04641e7821d004a024c052cd530cb90186037934d1a9500fe21f932303ba18b4315803f1eba3d1c1e580cb0ecd01166de8a06804b011c0128061079e011203dcb970022280a030c36100f62e746ad8d871afa352412983e11ad501160128061014a018401280451abe2e646b48a05199e3562055d063263d011602f80ab087603045cb8a031a5e351c8d0868b1f623f6c9ae80cf18421b4c1248d55008a4c1a067c1430c6e35541fd92d08183094c95d8b9507c234ca055c05f1aae35e45d58d4307c24c1479280cf18690296055805f1df2355c5838d790b860cec2e385bb0c5a19f42eb80a48157357c77c8d6880c3011c0748d86804b011c012800d00de0c941e7811508aa045c078806106764312037cd7b173e01b40088a0a80772e740088a08804b0094119821d02e602fa012c047004a35ec6a58d5d1b2634dc036829b03b6300461485bd0c6e092c20e8d90804b04641d081cf04660464012803b016e0cec0374025823203041d08121004a02ac030812d1a9a099c697412d825a30ac6008d38825b3e6432f932081830e846ce8d691af2350c32f833b186a03040904119808e0c32074cd5b1a924aec69a40db9e861e72002c327093a00141eb40c9a316476c81740ad8726077c471406582824292024c0db0395011e01580470092019422980c9015a431416d85c71aba19f41c8915f1ac1032621c82db1a96171c33e910f06f2353a056c0b9078a02b404c8f2705b6423c79382931a6d) (ReplayFast.packedGroup 6 0x861f7802f00e2038c041802f00420c9c1928191043a022c11f808704de09144318ccd00aa341c03b8e48810f00840178083043a022c04384a5064e0c947588e2700e63b12043c3270cdd020e0418001005e0084191821d0231020e0418241011600bc05f82991f3a074464b4083800201c4010832308363e3c08c4071805e02a4010832706460c9403881050106021c0af847f0112023400082351af636441ff824b109102360468327064a481404683250116023c5fa8f0109ca3642047c325064e1174191824b109221341ff812a811b0c9c19183251ada3a947588eb900020ffc22e8cfd11610226193815f064a022c0048089011a121422e8cfd116223144268531077e3b0c0b98ed8811b0c9c1918557000202fc0ad8d771ade0a6421e8f608113022c1938089000202fc02d8d9b073a2e82044c32501160c9c22e84a51bf62134125805b1b35021e004809108f603e2038c0a900e1020e132825a80e305a43ca8090805f00bc01f832502e200fc252832704a20c8c0388b2d1cc639c473381ef1cdd01c601f84a504a201c4116832301620efc75681b31db101c619382c9035900be0178315062e08e4017831504a201c42c7860080e30234041402f805e01c40438083875600fa038c071064a008c041832105a20222041c0210012095408280f707f600fc128832706460c940f982cf03f205c4475822c805f01c4017920d005e01c4010808306420b6430081ca810709540828082805f0fbc193802f1e0e023601f84a3038648ac0fe4087864e3c1a017c02100e200bc01f8325004608f42a78087064202261698928810f009c12a8105010e05ec3ed818d0fc1021e13f87c30faa02cc39c40838aa20a2a038c1cb035202bc0118325059500be192802303d202bc10382ca804312540108317063600bc0358551010601c429e847704a200fc004810b055a023404540718042008c017806b011209ec13c805106a2012c2a882770482094418d849107f601c404384b08113154424a8fac810f18740e8805922e1020e24a808880e311f4239832706460fc4783858b058a20cc41488370e5e1564777406b892a01ac1338fac80d70a1c1448082805f0c9c191841f04ba00bc043802f064e09748d583270646107c049402f9e8a0c9c12e8323083e00bc0728e7d1b0a09240388848805f0c9c0a44021864e0c8c017841f04ba01ac0478f4502920c8c0728e7d1b0a3bc4756824900422fcc71d40e5880221241248e98811f0c9c017825d0646107c043808f0127080c1ff8849049604a2047c3272355021e1938323049e21242028403045501c61938d1b05520c8c20081ae80d700bc128800100d6022c64b81d1017e0fbc14c8f9d221201c2035c25101520004191806b02c6023c0f3811880d709440358325070609d2035c06b04a100be24a8087025e00bc049803e805f04bc0438495005e024e0548f31011e058c12c8481043101ae19283210126083c076402f825e002424a802f04b20bf417882fb026a11cc0e2853c805f00040978009092a1c84017810b092a03fa017c327092a1c8409780870012008c18a80e505ee14fc2a2847302620fc4017806b26ea063c0ec854f0369063e11c8001064e12a42a7858b031e06d637a83df130a06fc1f782490fc1063e410887f115222842618978805f00bc2569222825f021c64b803f04a20c94193845d011608fc046c78b10c60c9c192893e810f0744043825113e20c7403d808b017e0fbc14c81b504e218b203dc1ed004601ec0f480af0412488a03dc009092a0be42d582ff00f5021e0e880090152021c097818f03c207940b1808d012107960fd81ea83c30bcc22782ac831f0c9c0048325004607940f381910642051c4ad922e825f07440438009092a00040c780470b3e07940f38321054e09640a38219025d063e0e883231ab6309c12482010c3607840c74201864604542e14087864e0c8c04583ef017e0a640da86270c5a09c40008087040235f2043c0011e4202a424a8195008e021c120859f071608640484271864a022c193845d047e218c6668d070042170a137c23f064a0c9c22e843d10c6016c387426784f609e4041426585f20bec0474261a40601b2129c1bf24720fba128c001007d091614c829d1c91090e14c9254847730bc6b9865f1b2d08d66f580011b1108be0078d3c844f0fdc11340d590921d6406a87ac844f107c5d980a711350876054815f0ad108561ee8b128423092401f83b7043d08161a68d76836f0e8c228919e82b735ac0008eae802b008400a40ef85720ccc19c868080cf019c82840e38152038c077815b02d2023a0adc15b01d903be05480ef1e62120c04740ef83f603ba0adc20701df07ac18a81c901db0e0c82640e38152008c1928117036e03c40ad808f01de038c0768083227e12b42428542836f008c08b81b7017a08141d28f30840b02a40fd81eb02c60e9404841fb863e082404941b78152008c0758c9702b7082c0f58315244904de86f8e0080e702a40118441053e01ca00ac0150036056a08dc3bb0202277a074c26f03f901ce039813702363f942fe81b70cf203a20c8c19108b907860cb809280ab10ec02a41df81ea35e20eec3270202057c20788da824b1134092402b805635aa031c00d0b86171c2df862d0cfa175403141c789720e9c910416b82d6)) (q (ReplayFast.packedGroup 6 0xfc6b5810704c2413c8548a06807b007c01b8249001210047398f6d0d161a4c1c58fb11e421904070819500fe084200fc00902760c2a004c3ef017e015c01b824900a602ec0278009003e00f45c68fbd17dd00f601e801f801200dc02b80530176013c65b8115266d0026004863f00d6170a004c0530176015c00f8059170e013c08c80370492002486386d717521a945d5406b80ae016401b82490c7218ec79086290326065c01f8053017600dc0698003079e066c22a405980ae00dc124805900d601c426386390c763c84314819302f248b2038c249030605f49168f23032501ae01b805f849248e40e6817722b9016604c8052803f00f402b8053017600dc02c801f266e32d424e9262803f015c01b824900a602ec1df801f080a028c09e924a80b3014c02b804f02321d7c01f80bb034e022c02c8603079e007c6bc80731ad9016699b803680af12341588053048e02ec02780570232280402c875f1a85016601f8caf053a016413581c7237a1a7c5354059853a00fc2208f7f14d601cc69740578562014c123831100ae0d540088037017632bc01f8d2f03560e1c0e880972681015e0278d3480ab061c3584053859e19ba026c0110492029494e915d0e560b840cf8380807b0a941238231003a00f2025c0370492087c1518639080a028a01ed2b1006f00f401b80b900960b1c93c404b807a1294225403d807a00dc02683ef009601b41e780b70276022c029934b1ad9014e05b813b011602e40008cfd00a5012e09d803d2406041c025803d240602fc03280370276013401e9203020e00cc05b870f093e4a3c3158f47044208c45f0405380da0abc09d8d1f055e00045ee84371d75013609d80531a65010e4c083ec807b02fc026803d0086014e09d8236809b00f4021813b1a65010e09d8037016e010c65a804b893e0f02021c3ef0276010c5cd800108da0ef45f4404387de0a6409d80cf007e011c0218d6d006646f41d386f71af211e40e88133012206ac53880a9079d010e1f78299019e011c01f813b001210f402b8f6114e235dc3528d79124201cc6ba83cf09fe073a01ec13b01f900de38e849d094a30b2017d0831bc5008601080f080470404010c495092201540178037004601e401e84f109d208348e58545083600bc24a803d006e0c9c01180790922015427884e9041a472c2a281e905fe0bcc18b8021064a30e403d84730116240c0a986b70f6100f601b85a900a9008e01b802f00aa008410a80a9012200f48288043007a015401780a90122124401184e9009a039c025404d8922015401784e9015200dc24a80231fea14fa021c32501160c9c2cf823f08f2010a01ec055005e3cc40f380a9012200dc24a806b01b100de0178055099a0084193832300a6009c01b807901523cc401e8c39083e0974053888d10921c9c1dc80a10bba1be402688bf09c20f0c45a404d85d2167412682b0807b00bc01b80a91c7100de02c803d005e015400484910046013418c831f09f6096c276820b08fa00da026c03d005e0154248804d09da0c040f4404d80b200f402a800909c20134082847d00be0c0c17e80f880bf11f4004849104b645a407c404d80aa00f4270849122d2002401e87b900b1012e02684ab0095016601e8021064e08540178323083e029c242888d0f5a020403e88090e4e0c0405781e8807b00840178055092213c427489f1041a472c0f482f3062e0c9c10a803f06460c9411c803d083e029c446884910be209410d80870726370a01ec2ff05e60c9c004849509220c9407c8473026a15ec045814b0d6e01d2017c05500420c9c004849506461244192807100be022c0178059007a423c03b803f042a11ec8b48475090203e412d831505e2052c11c857b124a1adc043886325021d2a03bc3af00a9010e35b88630e1e090c148403d80b200bc038805500420c9c00484950922008c013841b22d212043ca80f909d614f401e825707e23fd4057804306420acc16a8bb3047a20143d48821115a1f3417585b103ea414a03ac8630f6204443c24059805e017c045807100aa00842488c3900ea325c10a81530106016403b4083892a02b4193832504b20bc423a89e30f6101de1938495064a3e3c2a2845d0d6e16ac03b407580be022c0388055099a0084193832300a6009c20f825d014e202403a80790152022203ac323064e029c20f8c39092208540a991690f5900be02f808b00e20154010832706460c5c18d82ab011e30e464b821502da054c03a841f005d01d623a8327064a278c03b405f80e2015401083270012124403a80af0906016423a848107e2017c18b810b011a020c047c1050f29023624a85510a79020e2ab83270646020c12e80a70aa6212445f889b117210ac134405f864e002424a832300be03e42a28c390212029c06a4089864e0c8c20f80a70e4e21240fb809f05ca078c2ee407580e2008c02a808d0922023c0a3808900ea15c490781c8811f00240dc408d892245a2044c325070501c62418021211e01540048089015e02a40f482f308ea01c409a808a811301540048325004602241d78475026a0bcc8e982ca811301540118021211e022c105807189c607441c5800909220ebc2fc821523963d04038408787ce3712041c3270646089a03bc215187205b45fd407181f230e202ac021048e08ba017c0a70f59) (ReplayFast.packedGroup 6 0x14005812d03aa022a00bc011129e12941424011802200841f7401180220c9c00d800b002e02fc6bb803d00be022a010c011003f02c41514017802e006e00283ee802f0044193800b00be129404580bf007a4c9a008c0230ec2004c002801104c5004e00b801307dd005e02781410231005624e801b017e005c01e8015042637243af8012802f02fc00a801b064e005c1f78313247207040de8da505ba368a00bc01504260c9c987849d0d4a004c6e44015803600c424e83ef017e006c984803d08da368c99681231b15004e02384a5008e005400b801f2536286c002801309460aec2818dd9009609ac01c846d1991007e00a8047003e011c000801500423b4c0aa8a4880430c9c00581a1008d005e0238005002e00040108b1f0afe2d2c14d8f4d0452035c5a44021808e005400b80e9003f00145158bbf094609b471680d71c5d005e00a8047002e08546d98dd920fa0d3c03c4017842a0054023826b20fa01cc03185030575005600a8017008e00146d98dd90afe34245408041004209ac045908f00d5005e00a8005008e00042bf80170e1e007c283841501ae014200fc5bd0482092c5a48e2f00b23b4200bc015008e02c400280211dd62d2455182171c5d005600b8047002a00040118005003e1c3c058873d09462a8c06b8aa0803f005c0238015000203ac0068185028a02aa00bc015008e00140588e2f01ae0eaa00ac0472536008c023800515022ebc118812702060a6c6648085042500460d3801e800b01840088017000a0504019804f064e352401f8d87006a04e48de8457196e00dc00a8d6a800b005c008803300c20924002803b0e1e16f405f81cb03b60694032403b88ae00bc01d80bf039600d41c284b9029d00ee01981f2805f00fc8de8046800b004425280470972001200ec00d00a5005e008802f048e011c0d282c28023005c008802e802f013400880610492005c01d801d094a013c5f9815a803b013c1938013003a01d201dc0170022013c011803b009e004402680610492170c0218bf30c7e01549568b9c802f0184124804d0022013c00b85c3008618fc36b8055255a44d45ce4055809e01540008d83003e04e202ac04f1dde007c7764017809e005a026c011009e0272008c0bf002201340e5801f008e00040308249094a059402a8427004601ba02ac29b00aa2fca026c04d0579018e2518046809b09ac0088503003e018c9218a1b00460ad2008c06100e2004400f804d1f46140c031c04b026d01360c580468023018415e8249017e0044034818b017e1024008c18b0012268c4d08ba70492004483480370099018603183a906de01840d2807680f3044c10940778582011a031c06300c20d8425084a5008e007c618406380c20d8415f8047003e0f9202fc0790249007e00f8071017e07fc02f84a507de018c000823680c717047a38063093e31d476682490dad018e10981751bad017e119894f064e018c02f849d185a092436b80f51b49018e01f8327184a01dc01180eb14e2018c6b8407784920f3c5f981de80e305c40f84061809e080a00fc01f094a4c84045801f094a254c1938077093a00dc616405f864e18fc03b85c2803f022c027805f1ad635646998d6d1a8e309414c824900e235dc00f81430c72065c7958fdb00c101c66a382991ae20d346bc8223088218fc31d9139088d017e045807f00be423c6e09239037e375a02fc3ef05321cf4038825318ea017c1f74071864e004c00e807080ff36cc70a8c4d00021c3c0a18181084d01f60118454805f013c017404b872240bc025901880d7036c035821280970fec218804a80f706940e54003800605ca03cc00303b901de001811a802b000c00a4075800606c2015c003005501ce00180c88017000c005407180060662035c00321ad016600181a28083000c020405780060482029c003022d014600192088047000c011404b80060f6201dc1610075010e98283ee807b4ca41f74037a66e0fba01acc0107dd007e86383ee801301e401f4003801204ec188803d006a186c001803d001204ec5cd801f006a00dc12480090946000430c8f47043e0894368803d02760f145f48be502ce3c1c5f34035807a007c01b8249001204ec01a81950b02000e001801f001204ec1e28b9b01a205ac13082af0b8500d601e8009003e00dc124863f043e04ec01a81928007007c01b8249001204ec02181950326000c31f821f006b05fc5cd4003832e074401b80090802007c124813b000619a42f7834324361a9c06f83510716054404080fb006a025402889c6808700dc0048401003e092409d861b0c3219a42f78f5d1e8e0d0c90d80dd1ce60f3410f8429076a117c28b8042807b007c01b82490012014c200803d0c363c8432a403d80a6015c01b8009003e465c09d8d75007e092420081d3068a0e2c0ae8351078a034c05e803d067a06540c981d1032e02548c6811f04ba107c02580cb1255015e00f8009006e0574124840103a60d141da83c501a602f401e842901861a1c087813b027e015c31c835b1f623c8433686a7032a181c9a24053803e00dc12480090276014c09f86391fb6015c251849f00b201ac0368a4280d7127c000800902763b34901849f003e002409d8037029e3b24521816723c63b2a02cc01f006e09240fc805280af007c01b82491b6d014e004813b006e))) (q (q (ReplayFast.packedGroup 4 0x4cb48a782a2801302fc009815906c20fbc004803f1326281c0368007002a171c2e085bb002e19f47a38f210116006c1fd840107fe30946bb901d04822fcc1118195018a35e200dc99313223dcc80c8f25019a10cc1c6842921710056009807d140d004e05f815907de002401f801301160a6421e801500b6264c00b800d00ae001c7b08d77029a09047c783fb0df61a2c795802d02ad005e05f83ef0532170401b91f716aa47848e181ab0bfa0ecc233842103ae05bc08e40158026022c02d8005017e0d84009808b087a0fbc14c845d047e218c6bc8003184a00dc1249195001a015c04d40038016000a009c01507de009c1e785c70cfa16fc00b849d0026369477c8006802f02fc6bc8d710536031a00ac0bf004e0f3c2dd8159096e072c28083eb000e004c6b8802900ba0a8a009c5bb007e161c0798f9880230c8c005400783f20c32002c005000e08b4003825f016a03a4003c03f000b004400289430029001600a849f016a0fbc00280150026005c14d800703821ac403d849d00e2092c80680251aed001e00a80071271005e05a8015002612746bc80331ada00a4102401580220fbc002804f1afe001c53c8d71002a049465e4011839602d41f7800501ae007a003c011056200446dc8011064e002c00b801b000e084a00dc017064e) (ReplayFast.packedGroup 3 0x1c9018158801f00fc02383a723023e640298067008900360058003001e00340db8118801b0984032400b8012247a001c0090006001c0458071017e011c1f7803f005e12e41d3847709e2074400e81aa8007022c00280bf07de002c01980532406003400183130475000e19180bf07de0a642e280031b55002e00280bf07de0a6401f832300121bbc00585c5007a363495b8d90801300240098361002a004400b800700da36f200bc2a1019900460088331000d00560048015079e008c1dd4015807e05641fd904f000e0024077849d1b4602fc002815900120fec1f7803f209e001c0778015093a36940dd932c802b)) (q (ReplayFast.packedGroup 2 0x1411880070536298a003c3ef017e000c0c48184800b001405f83ef000602d400c8185043605fc8914005817e0fbc05a800300320d22000c0b50002000e4a780050cde02fc00183ef001235b40198d7905360c940058007005600bc25c84311ec201246bb400ba406041a001c3ef0006002c32f800d001e) (q (ReplayFast.packedGroup 1 0xf3c0c285c30536184c30d863f14922fa40ce810d0ce500161f780bf0006001c002829b1aca061c0c240058006000400280c0800f000c1f780bf0002) (ReplayFast.packedGroup 0 0x612940028023000202d41f78003017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31094 : (runProg 6 (evenMask 217) (s31094,get4 s31094 0) p31094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h69 h74 h82 h83 h85 h89 h98 h110 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s31094 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4392,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1218 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,(R (R Z7286 u74 74) u118 118),Z2204,Z2204⟩,⟨Z3451,(R (R Z7623 u83 83) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z320,Z4598,Z320,Z320⟩,⟨(R u96 Z1451 96),(R (R Z6961 u83 83) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7366,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3675,(R Z7705 u89 89),Z3675,Z3675⟩⟩,⟨⟨Z590,Z4913,Z590,Z590⟩,⟨(R u96 Z1607 96),(R Z7091 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2924 113),(R Z7449 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3884,Z7817,Z3884,Z3884⟩⟩,⟨⟨(R u50 Z899 50),(R (R Z6195 u74 74) u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1950,(R Z7184 u74 74),Z1950,Z1950⟩,⟨Z3180,(R Z7535 u82 82),Z3180,Z3180⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4444,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6813 u83 83) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2243 48),(R (R Z7308 u82 82) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3510,(R (R Z7641 u85 85) u89 89),Z3510,Z3510⟩⟩,⟨⟨Z375,Z4660,Z375,Z375⟩,⟨Z1488,(R Z6998 u98 98),Z1488,Z1488⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7391 u118 118),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3739,(R Z7730 u89 89),Z3739,Z3739⟩⟩,⟨⟨Z647,Z4985,Z647,Z647⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7110 u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2993 u114 114),(R Z7482 u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4018⟩,⟨⟨Z997,(R Z6389 u82 82),Z997,Z997⟩,⟨Z2016,(R (R Z7208 u74 74) u82 82),Z2016,Z2016⟩,⟨(R u111 Z3249 111),(R (R Z7558 u82 82) u118 118),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4216⟩⟩,⟨⟨⟨Z181,Z4484,Z181,Z181⟩,⟨Z1360,(R Z6841 u98 98),Z1360,Z1360⟩,⟨Z2315,(R (R Z7327 u83 83) u118 118),Z2315,Z2315⟩,⟨Z3561,(R (R Z7662 u85 85) u118 118),Z3561,Z3561⟩⟩,⟨⟨Z472,Z4702,Z472,Z472⟩,⟨(R u32 Z1532 32),Z7053,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u50 Z2747 50),(R Z7408 u82 82),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3827,(R Z7751 u98 98),Z3827,Z3827⟩⟩,⟨⟨Z694,Z5225,Z694,Z694⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7129 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z3049 u115 115),(R (R Z7499 u82 82) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4068⟩,⟨⟨Z1105,(R Z6735 u83 83),Z1105,Z1105⟩,⟨(R u48 Z2048 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3323,(R (R (R Z7578 u83 83) u89 89) u98 98),Z3323,Z3323⟩,Z4266⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4534,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1413,(R (R Z6907 u74 74) u98 98),Z1413,Z1413⟩,⟨(R u48 Z2350 48),(R Z7344 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3642,(R Z7687 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4751,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z7073,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2822,(R Z7427 u85 85),Z2822,Z2822⟩,⟨Z3866,Z7780,Z3866,Z3866⟩⟩,⟨⟨(R u111 Z763 111),Z5561,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1871,Z7157,Z1871,Z1871⟩,⟨(R Z3128 u57 57),(R (R (R Z7517 u82 82) u89 89) u118 118),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4110⟩,⟨⟨Z1167,(R Z6761 u74 74),Z1167,Z1167⟩,⟨Z2145,(R (R (R Z7252 u74 74) u98 98) u118 118),Z2145,Z2145⟩,⟨Z3395,(R Z7598 u83 83),Z3395,Z3395⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4400,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1232 96),(R Z6797 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2214 u47 47),(R Z7294 u83 83),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3462,(R Z7627 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z335,Z4622,Z335,Z335⟩,⟨(R u96 Z1458 96),(R Z6973 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2464 48),(R Z7372 u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3684,(R Z7710 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4920,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1630 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2936 113),Z7453,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3976,Z7828,Z3976,Z3976⟩⟩,⟨⟨(R u50 Z903 50),Z6287,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R Z7190 u74 74) u85 85),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨Z3191,(R Z7539 u82 82),Z3191,Z3191⟩,Z4182⟩⟩,⟨⟨⟨Z153,Z4452,Z153,Z153⟩,⟨Z1310,(R Z6817 u83 83),Z1310,Z1310⟩,⟨(R u48 Z2253 48),(R Z7312 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3521,(R (R (R Z7647 u85 85) u98 98) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z380,Z4668,Z380,Z380⟩,⟨Z1508,Z7014,Z1508,Z1508⟩,⟨(R u116 Z2672 116),Z7395,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3759,(R (R Z7736 u98 98) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z654,Z5122,Z654,Z654⟩,⟨Z1723,(R Z7116 u85 85),Z1723,Z1723⟩,⟨Z2999,Z7486,Z2999,Z2999⟩,Z4030⟩,⟨⟨(R u116 Z1034 116),(R Z6397 u82 82),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u111 Z2020 111),(R (R Z7213 u74 74) u82 82),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u111 Z3254 111),(R Z7562 u82 82),(R u111 Z3254 111),(R u111 Z3254 111)⟩,Z4228⟩⟩,⟨⟨⟨Z187,Z4492,Z187,Z187⟩,⟨Z1374,(R Z6847 u98 98),Z1374,Z1374⟩,⟨(R u111 Z2332 111),(R Z7331 u83 83),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3591,(R Z7666 u85 85),Z3591,Z3591⟩⟩,⟨⟨Z477,Z4718,Z477,Z477⟩,⟨(R u96 Z1546 96),(R Z7057 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u50 Z2753 50),(R (R Z7413 u83 83) u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3831,(R (R Z7760 u98 98) u118 118),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5236,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R Z1812 u115 115),(R Z7135 u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3075,(R (R Z7503 u82 82) u85 85),Z3075,Z3075⟩,Z4080⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z6739,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7235 u74 74) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3328,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3328,Z3328⟩,Z4278⟩⟩,⟨⟨⟨Z287,Z4546,Z287,Z287⟩,⟨(R u32 Z1420 32),(R Z6936 u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2360 48),(R Z7349 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3649,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3649,Z3649⟩⟩,⟨⟨Z545,Z4771,Z545,Z545⟩,⟨(R u32 Z1579 32),Z7078,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2834 u115 115),(R Z7433 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3871,(R Z7790 u118 118),Z3871,Z3871⟩⟩,⟨⟨(R u111 Z768 111),Z5721,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7168,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3134,(R (R Z7521 u82 82) u89 89),Z3134,Z3134⟩,Z4122⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6767 u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2156,(R (R Z7256 u74 74) u98 98),Z2156,Z2156⟩,⟨Z3420,(R Z7603 u83 83),Z3420,Z3420⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4414,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1241 96),(R Z6803 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2229,Z7298,Z2229,Z2229⟩,⟨Z3467,(R Z7631 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4634,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1472,(R (R Z6987 u89 89) u118 118),Z1472,Z1472⟩,⟨(R u113 Z2516 113),Z7376,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3704,(R Z7716 u89 89),Z3704,Z3704⟩⟩,⟨⟨Z621,Z4924,Z621,Z621⟩,⟨(R u32 Z1639 32),(R Z7100 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2962,(R Z7463 u118 118),Z2962,Z2962⟩,⟨Z3986,(R Z7847 u118 118),Z3986,Z3986⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6361 u82 82) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R Z7198 u74 74),Z1989,Z1989⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7544 u82 82),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,Z4196⟩⟩,⟨⟨⟨Z159,Z4462,Z159,Z159⟩,⟨Z1315,(R Z6826 u85 85),Z1315,Z1315⟩,⟨Z2295,(R Z7317 u82 82),Z2295,Z2295⟩,⟨Z3528,(R (R Z7651 u85 85) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4676,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7030 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7399 u82 82) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3764,(R Z7741 u98 98),Z3764,Z3764⟩⟩,⟨⟨(R Z666 u69 69),Z5176,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1727,(R Z7120 u89 89),Z1727,Z1727⟩,⟨Z3018,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3018,Z3018⟩,Z4052⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6473 u85 85) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2026 u104 104),(R (R Z7219 u74 74) u83 83),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7566 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4236⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4502,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1383,(R Z6887 u82 82),Z1383,Z1383⟩,⟨(R u111 Z2336 111),(R Z7335 u85 85),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3615,(R Z7671 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R Z484 u9 9),Z4733,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1556 96),Z7064,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2796,(R Z7419 u83 83),Z2796,Z2796⟩,⟨Z3855,(R Z7764 u98 98),Z3855,Z3855⟩⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨Z1818,Z7143,Z1818,Z1818⟩,⟨(R u116 Z3087 116),(R (R Z7508 u82 82) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4090⟩,⟨⟨Z1148,Z6745,Z1148,Z1148⟩,⟨Z2130,(R (R Z7239 u74 74) u89 89),Z2130,Z2130⟩,⟨Z3351,(R (R Z7587 u83 83) u89 89),Z3351,Z3351⟩,Z4294⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4558,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1430 32),(R (R Z6949 u82 82) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2364 48),(R Z7354 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3656,(R (R Z7696 u89 89) u98 98),Z3656,Z3656⟩⟩,⟨⟨Z557,Z4779,Z557,Z557⟩,⟨(R u96 Z1599 96),(R (R Z7082 u82 82) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2839 u115 115),(R Z7437 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3875,Z7796,Z3875,Z3875⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6045 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u69 69),(R (R Z7174 u74 74) u82 82),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3152,(R (R (R Z7526 u82 82) u98 98) u118 118),Z3152,Z3152⟩,Z4134⟩,⟨⟨Z1201,Z6771,Z1201,Z1201⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110),(R Z7262 u74 74),(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110)⟩,⟨Z3430,(R Z7609 u83 83),Z3430,Z3430⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1247 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u111 Z2233 111),Z7303,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3503,(R (R Z7635 u85 85) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z354,Z4650,Z354,Z354⟩,⟨Z1483,(R Z6993 u98 98),Z1483,Z1483⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7381,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3719,(R (R Z7725 u89 89) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4931,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),(R Z7105 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2984,Z7472,Z2984,Z2984⟩,⟨Z4002,Z7852,Z4002,Z4002⟩⟩,⟨⟨Z990,(R Z6371 u82 82),Z990,Z990⟩,⟨(R Z2001 u47 47),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3234 u47 47),(R Z7549 u82 82),(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4206⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4470,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6837 u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2304,(R (R Z7322 u83 83) u98 98),Z2304,Z2304⟩,⟨Z3555,(R Z7657 u85 85),Z3555,Z3555⟩⟩,⟨⟨(R u65 Z447 65),Z4684,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1522 32),(R (R Z7043 u74 74) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2719 113),(R Z7403 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R Z7746 u98 98),Z3823,Z3823⟩⟩,⟨⟨Z676,Z5200,Z676,Z676⟩,⟨(R u50 Z1732 50),(R Z7125 u89 89),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z3032,(R (R Z7494 u82 82) u83 83),Z3032,Z3032⟩,Z4060⟩,⟨⟨Z1096,(R Z6609 u118 118),Z1096,Z1096⟩,⟨(R u48 Z2039 48),(R (R Z7224 u74 74) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3317,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3317,Z3317⟩,Z4250⟩⟩,⟨⟨⟨Z262,Z4522,Z262,Z262⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6896 u118 118),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2340,(R Z7340 u85 85),Z2340,Z2340⟩,⟨Z3619,(R (R Z7680 u85 85) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z522,Z4737,Z522,Z522⟩,⟨(R u96 Z1560 96),(R Z7069 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7423 u85 85) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3861,(R Z7768 u98 98),Z3861,Z3861⟩⟩,⟨⟨(R Z747 u47 47),Z5432,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1843 u52 52),Z7150,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3108,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3108,Z3108⟩,Z4100⟩,⟨⟨Z1160,(R (R Z6753 u74 74) u89 89),Z1160,Z1160⟩,⟨Z2135,(R (R Z7246 u74 74) u89 89),Z2135,Z2135⟩,⟨Z3385,(R (R Z7593 u83 83) u98 98),Z3385,Z3385⟩,Z4314⟩⟩,⟨⟨⟨Z300,Z4582,Z300,Z300⟩,⟨(R u96 Z1444 96),(R (R Z6954 u82 82) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7359 u98 98),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3666,(R Z7701 u89 89),Z3666,Z3666⟩⟩,⟨⟨(R Z564 u67 67),Z4907,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),(R Z7086 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2866 u52 52),(R Z7444 u98 98),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3880,(R Z7811 u118 118),Z3880,Z3880⟩⟩,⟨⟨Z895,Z6085,Z895,Z895⟩,⟨Z1930,(R (R Z7178 u74 74) u98 98),Z1930,Z1930⟩,⟨Z3156,(R (R Z7530 u82 82) u98 98),Z3156,Z3156⟩,Z4150⟩,⟨⟨(R u32 Z1210 32),Z6778,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R Z7274 u74 74),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110)⟩,⟨Z3439,(R Z7614 u83 83),Z3439,Z3439⟩,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1219 32),(R (R Z6794 u82 82) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R Z7287 u74 74),Z2205,Z2205⟩,⟨Z3452,(R (R Z7624 u83 83) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4606,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),(R Z6967 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7367,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3677,(R (R Z7707 u89 89) u118 118),Z3677,Z3677⟩⟩,⟨⟨Z591,Z4915,Z591,Z591⟩,⟨(R u96 Z1608 96),(R Z7092 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2927 113),(R Z7450 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3885,(R Z7823 u118 118),Z3885,Z3885⟩⟩,⟨⟨Z900,(R Z6237 u82 82),Z900,Z900⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R Z7185 u74 74),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨Z3181,(R Z7536 u82 82),Z3181,Z3181⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6814 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2247 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3514,(R (R Z7643 u85 85) u98 98),Z3514,Z3514⟩⟩,⟨⟨Z377,Z4662,Z377,Z377⟩,⟨Z1489,(R Z6999 u98 98),Z1489,Z1489⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7392,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3741,(R Z7732 u89 89),Z3741,Z3741⟩⟩,⟨⟨Z648,Z4996,Z648,Z648⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7111 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2994 u114 114),Z7483,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4022⟩,⟨⟨(R Z1011 u52 52),(R Z6391 u82 82),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u111 Z2017 111),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨Z3250,(R (R Z7559 u82 82) u118 118),Z3250,Z3250⟩,Z4218⟩⟩,⟨⟨⟨Z184,Z4486,Z184,Z184⟩,⟨Z1362,(R (R Z6843 u98 98) u118 118),Z1362,Z1362⟩,⟨(R Z2316 u47 47),(R Z7328 u83 83),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3572,(R Z7663 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z473,Z4706,Z473,Z473⟩,⟨(R u32 Z1533 32),(R Z7054 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2748,(R Z7410 u82 82),Z2748,Z2748⟩,⟨Z3828,(R Z7752 u98 98),Z3828,Z3828⟩⟩,⟨⟨Z695,Z5226,Z695,Z695⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7132 u98 98) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z3050 u115 115),(R (R Z7500 u82 82) u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4070⟩,⟨⟨Z1114,(R Z6736 u85 85),Z1114,Z1114⟩,⟨(R u48 Z2050 48),(R (R Z7231 u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3325,(R (R Z7579 u83 83) u89 89),Z3325,Z3325⟩,Z4268⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4536,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1414 32),(R Z6916 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2351 48),(R Z7345 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3644,(R (R Z7688 u89 89) u98 98),Z3644,Z3644⟩⟩,⟨⟨Z539,Z4768,Z539,Z539⟩,⟨(R u32 Z1576 32),Z7074,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2823,(R (R Z7429 u85 85) u118 118),Z2823,Z2823⟩,⟨Z3868,Z7781,Z3868,Z3868⟩⟩,⟨⟨Z764,Z5592,Z764,Z764⟩,⟨Z1873,(R Z7163 u118 118),Z1873,Z1873⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7518 u82 82) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4114⟩,⟨⟨Z1173,Z6764,Z1173,Z1173⟩,⟨Z2146,(R (R Z7253 u74 74) u98 98),Z2146,Z2146⟩,⟨Z3397,(R (R Z7600 u83 83) u118 118),Z3397,Z3397⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4402,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u96 Z1235 96),(R Z6798 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u111 Z2226 111),(R Z7295 u85 85),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3463,(R Z7628 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z336,Z4626,Z336,Z336⟩,⟨Z1463,(R (R Z6977 u85 85) u118 118),Z1463,Z1463⟩,⟨(R u48 Z2469 48),Z7373,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3699,(R Z7711 u89 89),Z3699,Z3699⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4921,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1631 32),(R (R Z7097 u83 83) u98 98),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2946,Z7454,Z2946,Z2946⟩,⟨Z3978,Z7832,Z3978,Z3978⟩⟩,⟨⟨(R Z904 u17 17),(R Z6295 u82 82),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1977,(R (R Z7192 u74 74) u98 98),Z1977,Z1977⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7541 u82 82) u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,Z4186⟩⟩,⟨⟨⟨Z154,Z4454,Z154,Z154⟩,⟨Z1312,(R (R Z6819 u85 85) u98 98),Z1312,Z1312⟩,⟨(R u48 Z2254 48),(R Z7313 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3522,(R (R Z7648 u85 85) u98 98),Z3522,Z3522⟩⟩,⟨⟨Z382,Z4670,Z382,Z382⟩,⟨(R (R Z1513 u85 85) u89 89),Z7018,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u116 Z2673 116),Z7396,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3760,(R Z7737 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z656,Z5132,Z656,Z656⟩,⟨(R u50 Z1724 50),(R Z7117 u85 85),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z3005,Z7487,Z3005,Z3005⟩,Z4034⟩,⟨⟨(R u116 Z1035 116),(R Z6433 u83 83),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u111 Z2021 111),(R (R Z7214 u74 74) u82 82),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3255,(R Z7563 u82 82),Z3255,Z3255⟩,Z4230⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4494,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1375,Z6855,Z1375,Z1375⟩,⟨(R u111 Z2333 111),(R (R Z7332 u85 85) u89 89),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3595,(R (R Z7668 u85 85) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z478,Z4722,Z478,Z478⟩,⟨(R u96 Z1547 96),(R Z7058 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2754,(R Z7415 u83 83),Z2754,Z2754⟩,⟨Z3832,(R (R Z7761 u98 98) u118 118),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5237,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7136 u98 98),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z3077 u52 52),(R (R Z7504 u82 82) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4082⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6740,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7236 u74 74) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3333,(R (R Z7584 u83 83) u89 89),Z3333,Z3333⟩,Z4282⟩⟩,⟨⟨⟨Z288,Z4550,Z288,Z288⟩,⟨(R u32 Z1424 32),(R (R Z6946 u82 82) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2361 48),(R Z7350 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3651,(R (R Z7693 u89 89) u98 98),Z3651,Z3651⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨(R u32 Z1580 32),Z7079,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2835 u115 115),(R (R Z7434 u89 89) u98 98),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3872,Z7792,Z3872,Z3872⟩⟩,⟨⟨(R u111 Z769 111),Z5723,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨Z1911,Z7169,Z1911,Z1911⟩,⟨Z3135,(R (R Z7522 u82 82) u98 98),Z3135,Z3135⟩,Z4124⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6768 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2159,(R Z7257 u74 74),Z2159,Z2159⟩,⟨Z3424,(R Z7605 u83 83),Z3424,Z3424⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4418,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1242 96),(R Z6804 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2230,Z7299,Z2230,Z2230⟩,⟨Z3495,(R Z7632 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4638,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1474,(R Z6990 u89 89),Z1474,Z1474⟩,⟨(R u113 Z2517 113),(R Z7378 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3706,(R Z7717 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z622,Z4926,Z622,Z622⟩,⟨(R u32 Z1642 32),(R (R Z7102 u83 83) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 Z2964 50),Z7466,(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3990,(R Z7848 u118 118),Z3990,Z3990⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6363 u82 82) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1990,(R Z7201 u74 74),Z1990,Z1990⟩,⟨Z3211,(R Z7545 u82 82),Z3211,Z3211⟩,Z4198⟩⟩,⟨⟨⟨Z160,Z4464,Z160,Z160⟩,⟨Z1316,(R (R Z6829 u89 89) u98 98),Z1316,Z1316⟩,⟨Z2300,(R Z7318 u82 82),Z2300,Z2300⟩,⟨Z3531,(R Z7653 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4678,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1519,(R (R Z7039 u74 74) u82 82),Z1519,Z1519⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7400 u82 82) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3820,(R (R Z7743 u98 98) u118 118),Z3820,Z3820⟩⟩,⟨⟨(R Z669 u69 69),Z5194,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u50 Z1728 50),(R Z7121 u89 89),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7491 u82 82) u83 83) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4054⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6525 u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2032 48),(R (R Z7220 u74 74) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7568 u83 83) u85 85) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4238⟩⟩,⟨⟨⟨Z247,Z4506,Z247,Z247⟩,⟨Z1385,(R Z6889 u85 85),Z1385,Z1385⟩,⟨(R u111 Z2337 111),(R Z7336 u85 85),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3616,(R Z7672 u85 85),Z3616,Z3616⟩⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨(R u96 Z1557 96),Z7066,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2797,(R Z7420 u83 83),Z2797,Z2797⟩,⟨Z3856,(R Z7765 u98 98),Z3856,Z3856⟩⟩,⟨⟨Z735,Z5258,Z735,Z735⟩,⟨Z1820,Z7145,Z1820,Z1820⟩,⟨(R u116 Z3093 116),(R (R Z7509 u82 82) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4092⟩,⟨⟨Z1149,Z6747,Z1149,Z1149⟩,⟨Z2131,(R (R (R Z7243 u74 74) u89 89) u118 118),Z2131,Z2131⟩,⟨Z3352,(R (R Z7589 u83 83) u98 98),Z3352,Z3352⟩,Z4298⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4562,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1431 32),(R Z6950 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7355 u98 98),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3658,(R Z7697 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R Z559 u67 67),Z4782,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1600 96),(R (R Z7083 u82 82) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2840,(R (R Z7439 u89 89) u118 118),Z2840,Z2840⟩,⟨Z3877,Z7799,Z3877,Z3877⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6061 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u69 69),(R (R Z7175 u74 74) u83 83),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3153,(R (R Z7527 u82 82) u98 98),Z3153,Z3153⟩,Z4138⟩,⟨⟨(R u32 Z1203 32),Z6775,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z7267 u74 74) u118 118),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3432,(R Z7610 u83 83),Z3432,Z3432⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1255,(R (R Z6808 u83 83) u98 98),Z1255,Z1255⟩,⟨(R u111 Z2234 111),Z7305,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3505,(R (R Z7636 u85 85) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z359,Z4652,Z359,Z359⟩,⟨Z1484,(R Z6994 u98 98),Z1484,Z1484⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7382,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3721,(R (R Z7726 u89 89) u118 118),Z3721,Z3721⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4971,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),(R Z7106 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2985,Z7473,Z2985,Z2985⟩,Z4006⟩,⟨⟨Z991,(R Z6373 u82 82),Z991,Z991⟩,⟨(R Z2002 u47 47),(R (R (R Z7205 u74 74) u82 82) u98 98),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z3235 u47 47),(R Z7550 u82 82),(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4210⟩⟩,⟨⟨⟨Z178,Z4474,Z178,Z178⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6838 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2312,(R Z7323 u83 83),Z2312,Z2312⟩,⟨Z3557,(R Z7658 u85 85),Z3557,Z3557⟩⟩,⟨⟨(R u65 Z450 65),Z4686,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1523 32),(R (R Z7048 u74 74) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2724 113),(R Z7404 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3824,(R Z7747 u98 98),Z3824,Z3824⟩⟩,⟨⟨Z677,Z5202,Z677,Z677⟩,⟨(R Z1734 u33 33),(R Z7126 u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z3035,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3035,Z3035⟩,Z4062⟩,⟨⟨Z1100,Z6732,Z1100,Z1100⟩,⟨(R u48 Z2041 48),(R (R Z7225 u74 74) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3319,(R (R Z7575 u83 83) u85 85),Z3319,Z3319⟩,Z4258⟩⟩,⟨⟨⟨Z263,Z4526,Z263,Z263⟩,⟨(R (R Z1408 u83 83) u89 89),Z6897,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2341,(R Z7341 u85 85),Z2341,Z2341⟩,⟨Z3620,(R (R Z7681 u85 85) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z531,Z4738,Z531,Z531⟩,⟨(R u96 Z1561 96),(R Z7070 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7424 u85 85) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3862,Z7769,Z3862,Z3862⟩⟩,⟨⟨(R Z748 u47 47),Z5455,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R Z1844 u52 52),Z7151,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3109,(R (R Z7513 u82 82) u89 89),Z3109,Z3109⟩,Z4102⟩,⟨⟨Z1161,(R (R Z6754 u74 74) u98 98),Z1161,Z1161⟩,⟨Z2136,(R (R Z7248 u74 74) u98 98),Z2136,Z2136⟩,⟨Z3388,(R (R Z7594 u83 83) u98 98),Z3388,Z3388⟩,Z4316⟩⟩,⟨⟨⟨Z308,Z4586,Z308,Z308⟩,⟨(R u96 Z1445 96),(R Z6955 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7360 u98 98),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3668,(R Z7702 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨(R u96 Z1604 96),(R Z7087 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2873 116),(R Z7445 u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3881,Z7812,Z3881,Z3881⟩⟩,⟨⟨(R u50 Z896 50),(R Z6115 u82 82),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1931,(R Z7179 u74 74),Z1931,Z1931⟩,⟨Z3157,(R Z7531 u82 82),Z3157,Z3157⟩,Z4154⟩,⟨⟨(R u32 Z1212 32),(R Z6779 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2189,(R (R Z7283 u74 74) u118 118),Z2189,Z2189⟩,⟨Z3445,(R Z7615 u83 83),Z3445,Z3445⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1221 32),(R (R Z6795 u82 82) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2209,(R Z7290 u74 74),Z2209,Z2209⟩,⟨Z3456,(R (R Z7625 u83 83) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4614,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),(R Z6969 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7368,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3680,(R Z7708 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨Z1624,(R Z7093 u82 82),Z1624,Z1624⟩,⟨(R u113 Z2930 113),(R Z7451 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3886,(R Z7824 u118 118),Z3886,Z3886⟩⟩,⟨⟨(R u50 Z901 50),Z6261,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R Z7186 u74 74),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z3182,(R Z7537 u82 82),Z3182,Z3182⟩,Z4172⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4448,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1307,(R Z6815 u83 83),Z1307,Z1307⟩,⟨(R u48 Z2248 48),(R (R Z7310 u82 82) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3515,(R (R Z7644 u85 85) u98 98),Z3515,Z3515⟩⟩,⟨⟨Z378,Z4664,Z378,Z378⟩,⟨Z1490,(R Z7000 u98 98),Z1490,Z1490⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7393,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3756,(R Z7733 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z650,Z5060,Z650,Z650⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7113 u85 85) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2996 u114 114),Z7484,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4026⟩,⟨⟨(R Z1014 u52 52),(R Z6393 u82 82),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u111 Z2018 111),(R (R Z7211 u74 74) u82 82),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u111 Z3251 111),(R (R Z7560 u82 82) u118 118),(R u111 Z3251 111),(R u111 Z3251 111)⟩,Z4222⟩⟩,⟨⟨⟨Z185,Z4488,Z185,Z185⟩,⟨Z1369,(R Z6844 u98 98),Z1369,Z1369⟩,⟨(R Z2318 u47 47),(R Z7329 u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3575,(R Z7664 u85 85),Z3575,Z3575⟩⟩,⟨⟨Z474,Z4708,Z474,Z474⟩,⟨(R u32 Z1534 32),(R Z7055 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2749,(R (R Z7411 u83 83) u85 85),Z2749,Z2749⟩,⟨Z3829,(R Z7753 u98 98),Z3829,Z3829⟩⟩,⟨⟨Z697,Z5233,Z697,Z697⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7133 u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z3051 u115 115),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4074⟩,⟨⟨Z1121,(R Z6737 u89 89),Z1121,Z1121⟩,⟨Z2083,(R (R (R Z7233 u74 74) u85 85) u118 118),Z2083,Z2083⟩,⟨Z3326,(R (R Z7580 u83 83) u89 89),Z3326,Z3326⟩,Z4270⟩⟩,⟨⟨⟨Z284,Z4538,Z284,Z284⟩,⟨(R u32 Z1418 32),(R Z6922 u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2352 48),(R Z7346 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3645,(R (R Z7689 u89 89) u98 98),Z3645,Z3645⟩⟩,⟨⟨Z541,Z4769,Z541,Z541⟩,⟨(R u32 Z1577 32),Z7075,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2827,(R Z7430 u85 85),Z2827,Z2827⟩,⟨Z3869,(R Z7787 u118 118),Z3869,Z3869⟩⟩,⟨⟨(R u111 Z765 111),Z5603,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7165 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7519 u82 82) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4116⟩,⟨⟨Z1184,(R Z6765 u82 82),Z1184,Z1184⟩,⟨Z2152,(R (R Z7254 u74 74) u98 98),Z2152,Z2152⟩,⟨Z3412,(R Z7601 u83 83),Z3412,Z3412⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨Z35,Z4406,Z35,Z35⟩,⟨(R u96 Z1236 96),(R Z6799 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u111 Z2227 111),(R Z7296 u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3464,(R Z7629 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z346,Z4628,Z346,Z346⟩,⟨Z1466,(R Z6978 u85 85),Z1466,Z1466⟩,⟨(R u48 (R Z2471 u47 47) 48),Z7374,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3701,(R (R Z7713 u89 89) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4922,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1632 32),(R Z7098 u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2958,Z7459,Z2958,Z2958⟩,⟨Z3982,(R Z7843 u118 118),Z3982,Z3982⟩⟩,⟨⟨Z941,(R (R Z6357 u82 82) u89 89),Z941,Z941⟩,⟨Z1978,(R Z7193 u74 74),Z1978,Z1978⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7542 u82 82),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4190⟩⟩,⟨⟨⟨Z157,Z4458,Z157,Z157⟩,⟨Z1313,(R (R Z6824 u85 85) u118 118),Z1313,Z1313⟩,⟨(R u48 Z2260 48),(R (R Z7315 u82 82) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3524,(R (R Z7649 u85 85) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z385,Z4672,Z385,Z385⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7027 u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u116 Z2674 116),Z7397,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3761,(R Z7739 u98 98),Z3761,Z3761⟩⟩,⟨⟨Z660,Z5158,Z660,Z660⟩,⟨Z1725,(R (R Z7118 u89 89) u98 98),Z1725,Z1725⟩,⟨Z3006,Z7488,Z3006,Z3006⟩,Z4046⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6453 u85 85) u98 98),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2022,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2022,Z2022⟩,⟨(R u111 Z3256 111),(R Z7564 u82 82),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4232⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4496,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1376,Z6867,Z1376,Z1376⟩,⟨(R u111 Z2334 111),(R (R Z7333 u85 85) u98 98),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3613,(R Z7669 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z479,Z4726,Z479,Z479⟩,⟨(R u96 Z1548 96),Z7059,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2787,(R Z7416 u83 83),Z2787,Z2787⟩,⟨Z3852,(R (R Z7762 u98 98) u118 118),Z3852,Z3852⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5239,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7138,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z3078 u52 52),(R (R Z7505 u82 82) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4086⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6741,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7237 u74 74) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3335,(R (R Z7585 u83 83) u89 89),Z3335,Z3335⟩,Z4288⟩⟩,⟨⟨⟨Z289,Z4554,Z289,Z289⟩,⟨(R u32 Z1425 32),(R (R Z6947 u82 82) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2362 48),(R Z7351 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3652,(R (R Z7694 u89 89) u98 98),Z3652,Z3652⟩⟩,⟨⟨Z550,Z4777,Z550,Z550⟩,⟨(R u32 Z1581 32),Z7080,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2836 u115 115),(R Z7435 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3873,Z7793,Z3873,Z3873⟩⟩,⟨⟨(R Z771 u80 80),Z5733,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1919 u69 69),Z7170,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3141,(R (R Z7523 u82 82) u98 98),Z3141,Z3141⟩,Z4126⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6769 u98 98),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2162,(R Z7258 u74 74),Z2162,Z2162⟩,⟨Z3427,(R (R Z7607 u83 83) u118 118),Z3427,Z3427⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1244 96),(R Z6805 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2231,Z7300,Z2231,Z2231⟩,⟨Z3500,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4642,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1477,(R Z6991 u89 89),Z1477,Z1477⟩,⟨(R u113 Z2518 113),Z7379,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3707,(R (R Z7723 u89 89) u118 118),Z3707,Z3707⟩⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨(R u96 Z1643 96),(R Z7103 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2965,Z7467,Z2965,Z2965⟩,⟨Z3994,Z7850,Z3994,Z3994⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6365 u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1993,(R (R (R Z7202 u74 74) u82 82) u83 83),Z1993,Z1993⟩,⟨Z3222,(R (R Z7547 u82 82) u118 118),Z3222,Z3222⟩,Z4200⟩⟩,⟨⟨⟨Z161,Z4466,Z161,Z161⟩,⟨Z1317,(R (R Z6834 u89 89) u118 118),Z1317,Z1317⟩,⟨Z2301,(R Z7319 u82 82),Z2301,Z2301⟩,⟨Z3533,(R (R Z7655 u85 85) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4680,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1520 32),(R (R Z7041 u74 74) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7401 u82 82) u98 98),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3821,(R Z7744 u98 98),Z3821,Z3821⟩⟩,⟨⟨(R Z670 u69 69),Z5197,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u50 Z1729 50),(R (R Z7123 u89 89) u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7492 u82 82) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4056⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6569,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7570 u83 83) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4242⟩⟩,⟨⟨⟨Z259,Z4510,Z259,Z259⟩,⟨Z1396,(R Z6890 u89 89),Z1396,Z1396⟩,⟨Z2338,(R (R Z7338 u85 85) u118 118),Z2338,Z2338⟩,⟨Z3617,(R (R Z7678 u85 85) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z518,Z4735,Z518,Z518⟩,⟨(R u96 Z1558 96),Z7067,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2807,(R Z7421 u83 83),Z2807,Z2807⟩,⟨Z3859,(R Z7766 u98 98),Z3859,Z3859⟩⟩,⟨⟨Z745,Z5259,Z745,Z745⟩,⟨Z1822,(R Z7147 u118 118),Z1822,Z1822⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7510 u82 82) u85 85),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4094⟩,⟨⟨Z1151,(R (R Z6750 u74 74) u82 82),Z1151,Z1151⟩,⟨Z2133,(R (R Z7244 u74 74) u89 89),Z2133,Z2133⟩,⟨Z3375,(R (R Z7590 u83 83) u98 98),Z3375,Z3375⟩,Z4304⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4566,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1432 32),(R Z6951 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7357 u98 98) u118 118),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3663,(R Z7698 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R Z560 u67 67),Z4904,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z7084 u82 82) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2864,(R Z7440 u89 89),Z2864,Z2864⟩,⟨Z3878,Z7801,Z3878,Z3878⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6065,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,(R (R Z7176 u74 74) u85 85),Z1924,Z1924⟩,⟨Z3154,(R (R Z7528 u82 82) u98 98),Z3154,Z3154⟩,Z4142⟩,⟨⟨(R u32 Z1206 32),Z6776,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u108 108),(R Z7270 u74 74),(R (R (R Z2186 u74 74) u98 98) u108 108),(R (R (R Z2186 u74 74) u98 98) u108 108)⟩,⟨Z3434,(R Z7611 u83 83),Z3434,Z3434⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4438,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6810 u83 83),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2235,Z7306,Z2235,Z2235⟩,⟨Z3506,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3506,Z3506⟩⟩,⟨⟨Z360,Z4654,Z360,Z360⟩,⟨Z1485,(R (R Z6996 u98 98) u118 118),Z1485,Z1485⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7388 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3733,(R Z7727 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4979,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2988,(R Z7479 u118 118),Z2988,Z2988⟩,Z4010⟩,⟨⟨Z992,(R (R Z6381 u82 82) u118 118),Z992,Z992⟩,⟨(R u111 Z2014 111),(R (R Z7206 u74 74) u82 82),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z3236 u47 47),(R Z7551 u82 82),(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4212⟩⟩,⟨⟨⟨Z179,Z4478,Z179,Z179⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6839 u98 98),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2313,(R Z7324 u83 83),Z2313,Z2313⟩,⟨Z3559,(R Z7659 u85 85),Z3559,Z3559⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4690,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1530 32),(R Z7049 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7406 u82 82) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3825,(R (R Z7749 u98 98) u118 118),Z3825,Z3825⟩⟩,⟨⟨Z678,Z5208,Z678,Z678⟩,⟨Z1765,(R Z7127 u89 89),Z1765,Z1765⟩,⟨(R Z3046 u115 115),(R (R Z7497 u82 82) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4064⟩,⟨⟨Z1101,Z6733,Z1101,Z1101⟩,⟨(R u48 Z2044 48),(R (R Z7226 u74 74) u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3320,(R (R Z7576 u83 83) u85 85),Z3320,Z3320⟩,Z4260⟩⟩,⟨⟨⟨Z265,Z4530,Z265,Z265⟩,⟨(R (R Z1410 u83 83) u89 89),Z6899,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2346 u110 110),(R Z7342 u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3639,(R Z7684 u85 85),Z3639,Z3639⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4740,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1572,(R Z7071 u89 89),Z1572,Z1572⟩,⟨Z2815,(R Z7425 u85 85),Z2815,Z2815⟩,⟨Z3863,Z7774,Z3863,Z3863⟩⟩,⟨⟨(R Z749 u47 47),Z5524,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u116 Z1854 116),Z7154,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3115,(R (R Z7514 u82 82) u89 89),Z3115,Z3115⟩,Z4104⟩,⟨⟨Z1164,(R Z6755 u74 74),Z1164,Z1164⟩,⟨Z2143,(R (R Z7249 u74 74) u98 98),Z2143,Z2143⟩,⟨Z3392,(R (R Z7595 u83 83) u98 98),Z3392,Z3392⟩,Z4318⟩⟩,⟨⟨⟨Z309,Z4594,Z309,Z309⟩,⟨(R u96 Z1446 96),(R Z6957 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7361 u98 98),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3670,(R Z7703 u89 89),Z3670,Z3670⟩⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨(R u96 Z1605 96),(R Z7088 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),(R Z7446 u98 98),(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,⟨Z3882,Z7813,Z3882,Z3882⟩⟩,⟨⟨Z897,Z6153,Z897,Z897⟩,⟨Z1934,(R Z7181 u74 74),Z1934,Z1934⟩,⟨Z3158,(R Z7532 u82 82),Z3158,Z3158⟩,Z4158⟩,⟨⟨(R u32 Z1215 32),(R Z6780 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2198,(R (R Z7284 u74 74) u118 118),Z2198,Z2198⟩,⟨Z3446,(R Z7616 u83 83),Z3446,Z3446⟩,Z4382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4398,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1229 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2212 u47 47),(R Z7293 u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3460,(R (R Z7626 u83 83) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z334,Z4618,Z334,Z334⟩,⟨(R u96 Z1457 96),(R (R Z6972 u85 85) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u111 Z2453 111),Z7370,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3682,(R Z7709 u89 89),Z3682,Z3682⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4917,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1629 32),(R Z7094 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2933 113),(R Z7452 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3974,(R Z7826 u118 118),Z3974,Z3974⟩⟩,⟨⟨(R u50 Z902 50),Z6285,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z7188 u74 74) u82 82),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3184,(R Z7538 u82 82),Z3184,Z3184⟩,Z4178⟩⟩,⟨⟨⟨Z141,Z4450,Z141,Z141⟩,⟨Z1309,(R Z6816 u83 83),Z1309,Z1309⟩,⟨(R u48 Z2249 48),(R Z7311 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3519,(R (R Z7645 u85 85) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z379,Z4666,Z379,Z379⟩,⟨Z1502,(R Z7004 u118 118),Z1502,Z1502⟩,⟨(R u116 Z2671 116),Z7394,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3758,(R Z7734 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z651,Z5116,Z651,Z651⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7114 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2997 u114 114),Z7485,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4028⟩,⟨⟨(R Z1015 u52 52),(R Z6395 u82 82),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2019,(R (R Z7212 u74 74) u82 82),Z2019,Z2019⟩,⟨(R u111 Z3253 111),(R Z7561 u82 82),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4226⟩⟩,⟨⟨⟨Z186,Z4490,Z186,Z186⟩,⟨Z1371,(R Z6846 u98 98),Z1371,Z1371⟩,⟨(R Z2319 u47 47),(R Z7330 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3589,(R Z7665 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z475,Z4714,Z475,Z475⟩,⟨(R u32 Z1535 32),(R Z7056 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2750,(R (R Z7412 u83 83) u89 89),Z2750,Z2750⟩,⟨Z3830,(R (R Z7759 u98 98) u118 118),Z3830,Z3830⟩⟩,⟨⟨Z705,Z5235,Z705,Z705⟩,⟨Z1796,(R Z7134 u98 98),Z1796,Z1796⟩,⟨Z3052,(R (R (R Z7502 u82 82) u85 85) u98 98),Z3052,Z3052⟩,Z4078⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6738 u98 98),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2084,(R (R Z7234 u74 74) u85 85),Z2084,Z2084⟩,⟨Z3327,(R (R Z7581 u83 83) u89 89),Z3327,Z3327⟩,Z4274⟩⟩,⟨⟨⟨Z286,Z4542,Z286,Z286⟩,⟨(R u32 Z1419 32),Z6930,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2359 48),(R (R Z7348 u89 89) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3647,(R (R Z7690 u89 89) u98 98),Z3647,Z3647⟩⟩,⟨⟨Z544,Z4770,Z544,Z544⟩,⟨(R u32 Z1578 32),(R Z7077 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2833,(R Z7431 u85 85),Z2833,Z2833⟩,⟨Z3870,(R Z7789 u118 118),Z3870,Z3870⟩⟩,⟨⟨(R u111 Z766 111),Z5662,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7167,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z3133,(R (R Z7520 u82 82) u89 89),Z3133,Z3133⟩,Z4118⟩,⟨⟨Z1194,(R Z6766 u83 83),Z1194,Z1194⟩,⟨Z2155,(R (R Z7255 u74 74) u98 98),Z2155,Z2155⟩,⟨Z3417,(R Z7602 u83 83),Z3417,Z3417⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4410,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1238 96),(R (R Z6801 u82 82) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2228 111),(R Z7297 u98 98),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3465,(R Z7630 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4630,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1471,(R (R Z6982 u89 89) u98 98),Z1471,Z1471⟩,⟨(R u113 Z2515 113),Z7375,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3703,(R Z7714 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z618,Z4923,Z618,Z618⟩,⟨(R u32 Z1634 32),(R Z7099 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2959,Z7460,Z2959,Z2959⟩,⟨Z3984,(R Z7844 u118 118),Z3984,Z3984⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6359 u82 82) u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1980,(R (R Z7197 u74 74) u118 118),Z1980,Z1980⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7543 u82 82),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,Z4194⟩⟩,⟨⟨⟨Z158,Z4460,Z158,Z158⟩,⟨Z1314,(R Z6825 u85 85),Z1314,Z1314⟩,⟨(R u48 Z2261 48),(R Z7316 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3525,(R (R Z7650 u85 85) u98 98),Z3525,Z3525⟩⟩,⟨⟨Z391,Z4674,Z391,Z391⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7029 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7398 u82 82) u83 83),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3763,(R Z7740 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R Z665 u69 69),Z5163,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u50 Z1726 50),(R Z7119 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z3009,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3009,Z3009⟩,Z4050⟩,⟨⟨Z1044,(R (R Z6455 u85 85) u98 98),Z1044,Z1044⟩,⟨(R u111 Z2023 111),(R (R (R Z7217 u74 74) u83 83) u98 98),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z3259 u128 128),(R Z7565 u82 82),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4234⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4498,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1380,(R Z6877 u118 118),Z1380,Z1380⟩,⟨(R u111 Z2335 111),(R Z7334 u85 85),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3614,(R Z7670 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R Z483 u9 9),Z4730,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1549 96),Z7060,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2795,(R (R Z7418 u83 83) u118 118),Z2795,Z2795⟩,⟨Z3854,(R Z7763 u98 98),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5241,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7141,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z3080 116),(R (R (R Z7507 u82 82) u85 85) u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4088⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6744,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2110,(R (R (R Z7238 u74 74) u89 89) u98 98),Z2110,Z2110⟩,⟨Z3339,(R (R Z7586 u83 83) u89 89),Z3339,Z3339⟩,Z4290⟩⟩,⟨⟨⟨Z291,Z4556,Z291,Z291⟩,⟨(R u32 Z1426 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2363 48),(R Z7353 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3654,(R (R Z7695 u89 89) u98 98),Z3654,Z3654⟩⟩,⟨⟨Z551,Z4778,Z551,Z551⟩,⟨(R u32 Z1582 32),Z7081,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2838 u115 115),(R Z7436 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3874,Z7795,Z3874,Z3874⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5800,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u69 69),Z7172,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3147,(R (R Z7524 u82 82) u98 98),Z3147,Z3147⟩,Z4130⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z6770,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R Z7260 u74 74) u118 118),(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,⟨Z3428,(R Z7608 u83 83),Z3428,Z3428⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4426,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1245 96),(R (R Z6806 u83 83) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u111 Z2232 111),(R Z7302 u118 118),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3501,(R (R Z7634 u85 85) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z353,Z4646,Z353,Z353⟩,⟨Z1480,(R Z6992 u98 98),Z1480,Z1480⟩,⟨(R u113 Z2519 113),Z7380,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3708,(R (R Z7724 u89 89) u118 118),Z3708,Z3708⟩⟩,⟨⟨Z634,Z4929,Z634,Z634⟩,⟨(R u96 Z1644 96),(R Z7104 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 Z2966 50),Z7470,(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z3998,Z7851,Z3998,Z3998⟩⟩,⟨⟨Z989,(R Z6369 u82 82),Z989,Z989⟩,⟨Z1996,(R (R (R Z7203 u74 74) u82 82) u85 85),Z1996,Z1996⟩,⟨Z3233,(R Z7548 u82 82),Z3233,Z3233⟩,Z4202⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4468,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1327,(R Z6836 u89 89),Z1327,Z1327⟩,⟨Z2303,(R (R Z7321 u83 83) u89 89),Z2303,Z2303⟩,⟨Z3536,(R Z7656 u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z443 65),Z4682,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1521 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2718 113),(R Z7402 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3822,(R Z7745 u98 98),Z3822,Z3822⟩⟩,⟨⟨Z671,Z5198,Z671,Z671⟩,⟨(R u50 Z1731 50),(R Z7124 u89 89),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z3031,(R (R Z7493 u82 82) u83 83),Z3031,Z3031⟩,Z4058⟩,⟨⟨Z1095,Z6601,Z1095,Z1095⟩,⟨(R u48 Z2038 48),(R (R Z7223 u74 74) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7571 u83 83) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4246⟩⟩,⟨⟨⟨Z261,Z4514,Z261,Z261⟩,⟨Z1405,(R Z6891 u98 98),Z1405,Z1405⟩,⟨Z2339,(R Z7339 u85 85),Z2339,Z2339⟩,⟨Z3618,(R (R Z7679 u85 85) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨(R u96 Z1559 96),(R Z7068 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7422 u83 83),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3860,(R Z7767 u98 98),Z3860,Z3860⟩⟩,⟨⟨(R Z746 u47 47),Z5266,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1825,Z7148,Z1825,Z1825⟩,⟨Z3105,(R (R Z7511 u82 82) u85 85),Z3105,Z3105⟩,Z4098⟩,⟨⟨Z1159,(R (R Z6752 u74 74) u85 85),Z1159,Z1159⟩,⟨Z2134,(R (R Z7245 u74 74) u89 89),Z2134,Z2134⟩,⟨Z3384,(R (R (R Z7592 u83 83) u98 98) u118 118),Z3384,Z3384⟩,Z4310⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4574,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1440 96),(R Z6952 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7358 u98 98),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3665,(R (R Z7700 u89 89) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R Z562 u67 67),Z4906,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1602 96),(R (R Z7085 u82 82) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2865 u52 52),(R Z7442 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3879,(R Z7808 u118 118),Z3879,Z3879⟩⟩,⟨⟨Z894,(R Z6081 u118 118),Z894,Z894⟩,⟨Z1929,(R (R Z7177 u74 74) u89 89),Z1929,Z1929⟩,⟨Z3155,(R (R Z7529 u82 82) u98 98),Z3155,Z3155⟩,Z4146⟩,⟨⟨(R u32 Z1209 32),Z6777,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R Z7273 u74 74) u118 118),(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z2187 u74 74) u98 98) u110 110)⟩,⟨Z3437,(R (R Z7613 u83 83) u118 118),Z3437,Z3437⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4442,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6811 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2239 u108 108),(R (R Z7307 u82 82) u83 83),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3508,(R (R Z7639 u85 85) u89 89),Z3508,Z3508⟩⟩,⟨⟨Z374,Z4658,Z374,Z374⟩,⟨Z1486,(R Z6997 u98 98),Z1486,Z1486⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7390 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3735,(R Z7728 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z645,Z4984,Z645,Z645⟩,⟨(R u96 Z1652 96),(R (R Z7108 u85 85) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2991,(R Z7480 u118 118),Z2991,Z2991⟩,Z4014⟩,⟨⟨Z995,(R Z6385 u82 82),Z995,Z995⟩,⟨Z2015,(R (R Z7207 u74 74) u82 82),Z2015,Z2015⟩,⟨Z3248,(R (R Z7557 u82 82) u118 118),Z3248,Z3248⟩,Z4214⟩⟩,⟨⟨⟨Z180,Z4482,Z180,Z180⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6840 u98 98),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2314,(R Z7325 u83 83),Z2314,Z2314⟩,⟨Z3560,(R Z7660 u85 85),Z3560,Z3560⟩⟩,⟨⟨Z471,Z4692,Z471,Z471⟩,⟨(R u32 Z1531 32),(R Z7050 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u50 Z2746 50),(R Z7407 u82 82),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3826,(R Z7750 u98 98),Z3826,Z3826⟩⟩,⟨⟨Z692,Z5222,Z692,Z692⟩,⟨Z1770,(R Z7128 u98 98),Z1770,Z1770⟩,⟨(R Z3047 u115 115),(R (R Z7498 u82 82) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4066⟩,⟨⟨Z1102,(R Z6734 u82 82),Z1102,Z1102⟩,⟨(R u48 Z2047 48),(R (R (R Z7228 u74 74) u85 85) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3321,(R (R Z7577 u83 83) u85 85),Z3321,Z3321⟩,Z4262⟩⟩,⟨⟨⟨Z267,Z4532,Z267,Z267⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6903 u74 74) u82 82),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2349 48),(R (R Z7343 u89 89) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3641,(R Z7685 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4743,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7072 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2821,(R Z7426 u85 85),Z2821,Z2821⟩,⟨Z3864,Z7775,Z3864,Z3864⟩⟩,⟨⟨Z761,Z5537,Z761,Z761⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z7156,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z3121,(R (R Z7515 u82 82) u89 89),Z3121,Z3121⟩,Z4106⟩,⟨⟨Z1166,(R (R Z6759 u74 74) u118 118),Z1166,Z1166⟩,⟨Z2144,(R (R Z7250 u74 74) u98 98),Z2144,Z2144⟩,⟨Z3394,(R (R Z7596 u83 83) u98 98),Z3394,Z3394⟩,Z4322⟩⟩,⟨⟨⟨Z310,Z4596,Z310,Z310⟩,⟨(R u96 Z1450 96),(R Z6958 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7362,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3672,(R Z7704 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z588,Z4912,Z588,Z588⟩,⟨(R u96 Z1606 96),(R (R Z7090 u82 82) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2921 113),(R (R Z7448 u98 98) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3883,Z7815,Z3883,Z3883⟩⟩,⟨⟨(R u50 Z898 50),(R (R Z6177 u74 74) u82 82),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1941,(R (R Z7183 u74 74) u118 118),Z1941,Z1941⟩,⟨Z3179,(R (R Z7534 u82 82) u118 118),Z3179,Z3179⟩,Z4162⟩,⟨⟨(R u32 Z1216 32),(R Z6783 u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,(R (R Z7285 u74 74) u118 118),Z2203,Z2203⟩,⟨Z3447,(R Z7617 u83 83),Z3447,Z3447⟩,Z4390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31094 ok31094)
