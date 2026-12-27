import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31546 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 963859940119330832) (lf 1071972167417741354) (lf 1204363)) (node (lf 12684992653) (lf 8855220867485170778140) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967695) (lf 1157552656710696968) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464106941382832) (lf 78068144455694) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 96217938911371) (lf 963862690173468712) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319459988) (lf 8855274911780210950174) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 117112149942421) (lf 84671052791834) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854496202495295672) (lf 945837291111497748) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 972878685320454280) (lf 927851485340483656) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 7896125292435443646508) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253801626) (lf 17248977012) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178789) (lf 107756703334422) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104910) (lf 6198817661073102192664) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14430101705) (lf 8855337975369133785142) (lf 14430101705) (lf 14430101705)) (node (lf 1810593) (lf 107761266884616) (lf 1810593) (lf 1810593)) (node (lf 3359063) (lf 1098968476816850980) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 927831143637172248) (lf 1108019656671526962) (lf 40134926082057)) (node (lf 1071961176731410574) (lf 7600896313666168111132) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465169) (lf 1157506477624295438) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 1107963581577904142) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 1135001675037114412) (lf 114908697059465) (lf 114908697059465)) (node (lf 16510337207) (lf 9371720700947792756776) (lf 16510337207) (lf 16510337207)) (node (lf 65426781003799) (lf 1157559255659610148) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153061708850118878) (lf 1107966880112853012) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 120407194820755) (lf 1135020366734786638) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 6863008546213539004462) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 6051198663690790535176) (lf 16980353243) (lf 16980353243)) (node (lf 3506477) (lf 1107996566926999574) (lf 3506477) (lf 3506477))) (node (node (lf 160532187643941) (lf 6715425574329711493144) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027399305) (lf 8043708259921224646714) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803273) (lf 76968364261388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342691) (lf 9076843009546522525732) (lf 3342691) (lf 3342691)))) (node (node (node (lf 909811796654784651) (lf 918823944650850332) (lf 9003083092232709718120) (lf 909811796654784651)) (node (lf 11879702673) (lf 8043735265026314502172) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 141297176461332) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538359) (lf 8781695092272004923406) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 86321931657363) (lf 900818892459933748) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622761) (lf 8855256902879259574312) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 141303216980010) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 1044919782924828694) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280084) (lf 1144034163059310682) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 8855337970971087274030) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1107960283042856968) (lf 6376054815) (lf 6376054815)) (node (lf 3408193) (lf 1071941381091803162) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241189) (lf 6346391615862070296604) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 9371909871923351961676) (lf 119860593524939) (lf 119860593524939)) (node (lf 16913400012) (lf 9395585036) (lf 16913400012) (lf 16913400012)) (node (lf 3449251) (lf 134148203626534) (lf 3449251) (lf 3449251)))) (node (node (node (lf 774704907479523466) (lf 927831144039825438) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325524299827) (lf 6862963501421172195358) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089990970954113170) (lf 10805739540) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643749955258445950812216) (lf 693635709025861652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 981884785264377910) (lf 3691192343) (lf 3691192343)) (node (lf 12617998490) (lf 7600842279266732589100) (lf 12617998490) (lf 12617998490)) (node (lf 16711884953) (lf 1098986069003108385) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 111055640772630) (lf 3473689) (lf 3473689))) (node (node (lf 34636696870935) (lf 7895981161854204739600) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 6863008549512073887796) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 909801896485896200) (lf 778321) (lf 778321)) (node (lf 3293515) (lf 130852219371546) (lf 3293515) (lf 3293515))) (node (node (lf 8560118009301034107016) (lf 6641584557038233780252) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832738501) (lf 9372081032898448162936) (lf 14832738501) (lf 14832738501)) (node (lf 140203773255855) (lf 78068144324622) (lf 140203773255855) (lf 140203773255855)) (node (lf 3441023) (lf 1108013059601661990) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 122889) (lf 1134996725959720976) (lf 16375513130) (lf 122889)) (node (lf 61026184060971) (lf 7527082315773431414812) (lf 61026184060971) (lf 61026184060971)) (node (lf 131406606491851) (lf 10805641224) (lf 131406606491851) (lf 131406606491851)) (node (lf 135256306770130) (lf 945833992576614414) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 783713206245908618) (lf 1134999476013858856) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34638307680295) (lf 8043699237328807100446) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206597) (lf 1157555956453589018) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711438235534327868) (lf 9932423188) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 50029859676187) (lf 1117002669690388552) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9150539918246993887276) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 76974940848136) (lf 6241869909) (lf 6241869909)) (node (lf 3326245) (lf 134148203626518) (lf 3326245) (lf 3326245))) (node (node (lf 270365) (lf 7600770210677578252312) (lf 270365) (lf 270365)) (node (lf 1753294) (lf 7896125297933001785398) (lf 1753294) (lf 1753294)) (node (lf 2105553) (lf 127552476479496) (lf 2105553) (lf 2105553)) (node (lf 3375457) (lf 945846087204618276) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 111063828348996) (lf 110512261243017)) (node (lf 3288719405) (lf 9150422815860589019164) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 141296773939214) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 1071934784022134798) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850312) (lf 900815593925050414) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 8855220874082240544808) (lf 3825655833) (lf 3825655833)) (node (lf 14564384979) (lf 17247387686) (lf 14564384979) (lf 14564384979)) (node (lf 2105473) (lf 8560235087493820203028) (lf 2105473) (lf 2105473))) (node (node (lf 8043618172539944263826) (lf 1080980469741125716) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325087) (lf 7896026214343152943150) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 9002677715489687502856) (lf 14832803997) (lf 14832803997)) (node (lf 3162419) (lf 1108000964973576214) (lf 3162419) (lf 3162419))) (node (node (lf 94569275629730) (lf 8043591147639215128600) (lf 94569275629730) (lf 94569275629730)) (node (lf 119310502109321) (lf 8855419042361449857082) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355549880520) (lf 693631311784656908) (lf 136355549880520) (lf 136355549880520)) (node (lf 3408241) (lf 111055640805414) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42334217707533) (lf 981874339434151964) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 9371909845535072895004) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 882786895388745748) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310421719) (lf 738671705165316116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339658901) (lf 963869287243235380) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 7822338313941447966760) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 141300398063666) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 90162503909398) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 1135043456478969976) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788214909369626001440) (lf 9150512897748741242926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 738665108229881864) (lf 14967070935) (lf 14967070935)) (node (lf 3522881) (lf 84665751126042) (lf 3522881) (lf 3522881))) (node (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 16913105068) (lf 1098955282677383180) (lf 16913105068) (lf 16913105068)) (node (lf 3187075) (lf 945863679390810150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 918828892453732493) (lf 1116982328389730334) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538661720085) (lf 8855220868584682405918) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 17247289366) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554777) (lf 738671705299648532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 47832447049751) (lf 1144014371850010678) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 7822230229749414133804) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 1044946175029739594) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 134148203528214) (lf 3293467) (lf 3293467))) (node (node (lf 52231030431771) (lf 9372026932528314974224) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 8043618184630142189620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 1098953083654029320) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 882795691481808932) (lf 3457357) (lf 3457357))) (node (node (lf 1342130966965354539) (lf 7895963154052764991516) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8117504253868195217548) (lf 134151224172660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788145326) (lf 1107963581577740302) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 734172510832263184) (lf 1108019656671526950) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 319503) (lf 756694357796782104) (lf 13556596786) (lf 319503)) (node (lf 61026049810447) (lf 9371756723147742019612) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966972559) (lf 141296639590412) (lf 14966972559) (lf 14966972559)) (node (lf 66528305913909) (lf 1107963581577871374) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 819749701120606252) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9371927861033094037534) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 10335821850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980353213) (lf 1098959680723828756) (lf 16980353213) (lf 16980353213))) (node (node (lf 1270064576834289691) (lf 954875282128011340) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 9371909854331165917228) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 639585916427550728) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 945863679390810134) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 7822176175558769311768) (lf 1319069) (lf 1319069)) (node (lf 12101532535098123517960) (lf 9371900852629469298742) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1990819) (lf 135249057988616) (lf 1990819) (lf 1990819)) (node (lf 3490145) (lf 11006263332) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109962438312073) (lf 734173611149213724) (lf 9002956974950468698186) (lf 109962438312073)) (node (lf 3288703017) (lf 7822338307344378200092) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 945844441963970574) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 8781532962685419290638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161240211) (lf 963865988708352046) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 7527082322370501181480) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 141303216980006) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056881) (lf 9076897043945958047764) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 981902377450422358) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 7379535394676855488558) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 738665108095549448) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3309875) (lf 1108016358136594454) (lf 3309875) (lf 3309875))) (node (node (lf 3154452519) (lf 9371765728147973521432) (lf 3154452519) (lf 3154452519)) (node (lf 1663051) (lf 9372026955618059157562) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 738667308058443788) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506545) (lf 134148203560998) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112709673787531) (lf 1144003926019784732) (lf 112709673787531) (lf 112709673787531)) (node (lf 8855234388183685070992) (lf 9371927859933582409756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410953392339) (lf 945837294265974804) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822262) (lf 882786895388655636) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 810733705035423890) (lf 1135006073083625524) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638576115755) (lf 7896161319033439420456) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 141303619682354) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 1044925280483049494) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 6420151563962208682000) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564833) (lf 9371909855430677545006) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 8560027915313891016712) (lf 14967038159) (lf 14967038159)) (node (lf 3342661) (lf 1098962979258777626) (lf 3342661) (lf 3342661))) (node (node (lf 89464347826477860678565896) (lf 7822131141761518780444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249052440094493458444) (lf 9372081013107238862932) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 666610811652964366) (lf 69826572574799) (lf 69826572574799)) (node (lf 3416479) (lf 945866977925742630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43432789811215) (lf 783718705078321192) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 8043591150937750011934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 141301337702422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238745) (lf 7453223277486374420500) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84626873552489231146975240) (lf 954865386523361338) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094074909) (lf 9371756731943835041836) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 1157559258746617938) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473693) (lf 107756703268886) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798358) (lf 6198808653873847435288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178125984563269) (lf 8043735278220454035508) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 1044909887320309768) (lf 1827037) (lf 1827037)) (node (lf 3457359) (lf 1071946878649942052) (lf 3457359) (lf 3457359))) (node (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322848423588720623630) (lf 1157506477221642248) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161132323209264) (lf 693632411296284686) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 783715955024183312) (lf 134148203626538) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 4899282953) (lf 819744752580083736) (lf 1099005860212703282) (lf 4899282953)) (node (lf 131404458745999) (lf 8043600157037493141532) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1157555955514064908) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 909805195020812302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82209907429036952849072136) (lf 954857689941966892) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135252682408119) (lf 6715389554328785485864) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002017000365523092) (lf 141298250367012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093889002892771967038) (lf 945837291111596052) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 102814874558611) (lf 1135019267223158860) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 8781289765007005958152) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 13153894422) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 9372062982216054931510) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195235) (lf 111061680865316) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13624254603) (lf 810737553593761820) (lf 130855440597066) (lf 13624254603)) (node (lf 7583703081) (lf 9371864809538799108124) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 1157559254183215118) (lf 16174948557) (lf 16174948557)) (node (lf 1684412239320891446) (lf 111060204470286) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46731190542357) (lf 1135002774548742190) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 7379517376979811090472) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 2105382) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 84665214124054) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025421) (lf 1144031964036055126) (lf 33537051025421) (lf 33537051025421)) (node (lf 9371806279240076607646) (lf 8855274920576303972398) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 945830694041600008) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 16509747222) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 9372026936926361485336) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972619) (lf 7896161338824648720460) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980517069) (lf 945832893064986636) (lf 16980517069) (lf 16980517069)) (node (lf 3252619) (lf 111055640870950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95118293082253) (lf 810737553727979550) (lf 95118293082253) (lf 95118293082253)) (node (lf 168229171806259) (lf 6715371534432717832222) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605092909203) (lf 1098959680723755028) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 1098959680723664916) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519273109) (lf 918834390481076278) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11584834534455804051482) (lf 9150666016837537234984) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 2105394) (lf 16711885013) (lf 16711885013)) (node (lf 3326229) (lf 11006148630) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 8043483056850111528976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 9298239972726016966702) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 90169080578056) (lf 14966972575) (lf 14966972575)) (node (lf 3490121) (lf 111061009776666) (lf 3490121) (lf 3490121))) (node (node (lf 1044936280432255140) (lf 9150296715071022415900) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 112713566560397) (lf 9372026973210245202010) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 9002677718788222386190) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539325) (lf 1071972167417741350) (lf 3539325) (lf 3539325)))) (node (node (node (lf 113809185431691) (lf 900812295390167080) (lf 113809185431691) (lf 113809185431691)) (node (lf 846777897163456660) (lf 7600896314765679738910) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330785989) (lf 141303753916438) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360920) (lf 90169885884436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715094446217) (lf 1116994973108994106) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 8043600165833586163756) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1157560359734657128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440927) (lf 130849266024470) (lf 3440927) (lf 3440927))) (node (node (lf 122606218076303) (lf 7526974227183351070744) (lf 122606218076303) (lf 122606218076303)) (node (lf 116561924391109) (lf 9371927873127721943092) (lf 116561924391109) (lf 116561924391109)) (node (lf 1826977) (lf 1044909887320375304) (lf 1826977) (lf 1826977)) (node (lf 3293523) (lf 90163309264932) (lf 3293523) (lf 3293523))) (node (node (lf 11879686309) (lf 8043555121041219354652) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967755) (lf 88519813152776) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194345) (lf 738668407570071566) (lf 16175194345) (lf 16175194345)) (node (lf 900809545336029200) (lf 1098986069003108394) (lf 900809545336029200) (lf 900809545336029200)))))) (node (node (node (node (node (lf 1335435) (lf 981874338628845584) (lf 1098993765584617514) (lf 1335435)) (node (lf 846773498580074636) (lf 9371729701549977747484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1071945231127920648) (lf 14966972619) (lf 14966972619)) (node (lf 16577896691) (lf 78068681326606) (lf 16577896691) (lf 16577896691))) (node (node (lf 113810124955787) (lf 981877088682983464) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424645268) (lf 9150422816960100646942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 141297579343898) (lf 134704470319253) (lf 134704470319253)) (node (lf 1711438235534524508) (lf 1044916484390043668) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 7969822190145161560200) (lf 954873083104755784) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 8043699245025388494892) (lf 12685058221) (lf 12685058221)) (node (lf 990912328639266970) (lf 17248993398) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227941) (lf 111055640870934) (lf 3227941) (lf 3227941))) (node (node (lf 999903581619609742) (lf 6420178589958019465240) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14362984648) (lf 9150485880549023481910) (lf 14362984648) (lf 14362984648)) (node (lf 1777873) (lf 8781695088973470040072) (lf 1777873) (lf 1777873)) (node (lf 3424599) (lf 11006197796) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001391241) (lf 954852741401444376) (lf 16375513138) (lf 92919001391241)) (node (lf 1071961176731410574) (lf 7822257242551085383708) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448841) (lf 88520215674894) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863572) (lf 9529802766) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559503) (lf 810743601377476654) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515577) (lf 7379481348182792060968) (lf 1515577) (lf 1515577)) (node (lf 65427317907479) (lf 17248321572) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153061708849987774) (lf 9932521492) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073901723) (lf 1144027565989544014) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 7379517380278345973806) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 666607514191822856) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 13556596758) (lf 3522861) (lf 3522861))) (node (node (lf 160532187676709) (lf 6862999526919656341528) (lf 160532187676709) (lf 160532187676709)) (node (lf 15638143177) (lf 8855364999165921312826) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 1071933684510277644) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211625) (lf 134151425392676) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1155085) (lf 927831143905607708) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9298113862040845713436) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 1157515274120101908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672215) (lf 9003083042754686468110) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99516071190675) (lf 918833290969448500) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 9150404808059149271080) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 344097) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 1071941381091704854) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 9150485876150976970798) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 9126985736) (lf 8523604047) (lf 8523604047)) (node (lf 3440961) (lf 1098962979258679322) (lf 3440961) (lf 3440961))) (node (node (lf 57727649128487) (lf 6420178592157042720796) (lf 57727649128487) (lf 57727649128487)) (node (lf 113263389532298) (lf 9371927886321861476428) (lf 113263389532298) (lf 113263389532298)) (node (lf 16913399980) (lf 909804095509250060) (lf 16913399980) (lf 16913399980)) (node (lf 3473785) (lf 135247849472038) (lf 3473785) (lf 3473785)))) (node (node (node (lf 918820095555379338) (lf 954852741804097566) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 29140480991253) (lf 7600833264370896437278) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 17248190484) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 693635709831168020) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 1080963977066709046) (lf 47832447000599) (lf 47832447000599)) (node (lf 12752216218) (lf 6715425585324827770924) (lf 12752216218) (lf 12752216218)) (node (lf 9150562459341049888920) (lf 1157559257807093828) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490073) (lf 115454224154646) (lf 3490073) (lf 3490073))) (node (node (lf 52228882915351) (lf 8855220860888101011472) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 7527091336166825705524) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 945830694041731080) (lf 761945) (lf 761945)) (node (lf 3342667) (lf 134150754304026) (lf 3342667) (lf 3342667))) (node (node (lf 32438747504683) (lf 6862945485923151052828) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 88519813898248) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084813006) (lf 78068681195534) (lf 139654084813006) (lf 139654084813006)) (node (lf 3506559) (lf 1099009158747635750) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 188425) (lf 1144003925214478352) (lf 1098986069003108402) (lf 188425)) (node (lf 34637770743847) (lf 7822230220953321111580) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439694991) (lf 1157503178955145228) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007157) (lf 1044913185855160334) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764490) (lf 1144006675268616232) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 30239992635415) (lf 8855419026968287068190) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 1157559254988521498) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025498824769596) (lf 81367216242708) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50031738724379) (lf 1135017068199903304) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 9298113870836938735660) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 639585915353808904) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 135247849472022) (lf 3211559) (lf 3211559))) (node (node (lf 270361) (lf 6346436649659320827928) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 8043699250522946633782) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 9003083039456151584776) (lf 1712289) (lf 1712289)) (node (lf 3408225) (lf 1044925280483164196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92369178460297) (lf 1116982327987077144) (lf 115461874925636) (lf 92369178460297)) (node (lf 3288719401) (lf 9297996768450533867548) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 141296773971982) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 1098956382189010958) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252833928) (lf 918829992434565166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 9150368779262130241576) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 141300398063654) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056895) (lf 9002956945263654748180) (lf 1056895) (lf 1056895))) (node (node (lf 8043618172539944263818) (lf 1117009266760155220) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 8855256906177794457646) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 9076464691784659927048) (lf 16980353229) (lf 16980353229)) (node (lf 3195187) (lf 14093533206) (lf 3195187) (lf 3195187))) (node (node (lf 98967322140834) (lf 9371756720948718764056) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595131529) (lf 9150566947541339553850) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355549880488) (lf 7231817308207136849932) (lf 136355549880488) (lf 136355549880488)) (node (lf 3441009) (lf 115454224187430) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 1080953531236483100) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 1157532866306408468) (lf 185823237144659) (lf 185823237144659)) (node (lf 135805995245751) (lf 81366410772500) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525703317) (lf 981883685752750132) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 7896125290236420390952) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 141300800766002) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 90162772344854) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 1144050655733727352) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564861) (lf 9371900848231422787630) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 738665108498317320) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 945840589646413850) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128457) (lf 7379409283991684235292) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 9372081009808703979598) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 9395650572) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 1071964470836232230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 6715425577628246376478) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158293) (lf 17247322134) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 738671705568083988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 900822190994817082) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 7896017206044386557996) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 17248632906) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 135247849373718) (lf 3375389) (lf 3375389))) (node (node (lf 34636696838159) (lf 9372062961325334003728) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 1056849) (lf 1107960283042988040) (lf 1056849) (lf 1056849)) (node (lf 3490125) (lf 909817289648685092) (lf 3490125) (lf 3490125))) (node (node (lf 1342130966965370923) (lf 8043537106642709839900) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 1319041) (lf 1695823) (lf 1695823)) (node (lf 139654017433774) (lf 9529638926) (lf 139654017433774) (lf 139654017433774)) (node (lf 734173610343907344) (lf 16375513126) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 319511) (lf 774708756306296856) (lf 1098993765584617522) (lf 319511)) (node (lf 61026049777679) (lf 6863008536317934354460) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 738678858970333196) (lf 16040714383) (lf 16040714383)) (node (lf 68727329169461) (lf 9529769998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 837764099630121004) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9372026940224896368670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 17248239642) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153060609204125884) (lf 9932455956) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 87421711769747) (lf 981896879892283468) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 9371927868729675431980) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 639585917232857096) (lf 8389369941) (lf 8389369941)) (node (lf 3506473) (lf 1071964470836232214) (lf 3506473) (lf 3506473))) (node (node (lf 1319065) (lf 7895963151853741735960) (lf 1319065) (lf 1319065)) (node (lf 12101532535098593320968) (lf 9371909859828724056118) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1982626) (lf 639588114377064460) (lf 1982626) (lf 1982626)) (node (lf 3514795) (lf 7748515306650433257508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 756694358065217564) (lf 115462277578826) (lf 900812294652559497)) (node (lf 3288702993) (lf 7896125283639350624284) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 1157540562485264398) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 107761669537806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 115459056894099) (lf 981880387217866798) (lf 115459056894099) (lf 115459056894099)) (node (lf 3825541145) (lf 7822230227550390878248) (lf 3825541145) (lf 3825541145)) (node (lf 16577650899) (lf 141303619682342) (lf 16577650899) (lf 16577650899)) (node (lf 2105599) (lf 134150351650836) (lf 2105599) (lf 2105599))) (node (node (lf 15944730714125) (lf 1080981569252753494) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 7600896323561772761134) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 74769341005832) (lf 1826911) (lf 1826911)) (node (lf 3326259) (lf 15972810774) (lf 3326259) (lf 3326259))) (node (node (lf 3691323431) (lf 8043618169236979400728) (lf 3691323431) (lf 3691323431)) (node (lf 50033081294923) (lf 9372080998813587701818) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960523) (lf 9002749775282748817420) (lf 7449960523) (lf 7449960523)) (node (lf 3539313) (lf 135247849406502) (lf 3539313) (lf 3539313)))) (node (node (node (lf 95118293049483) (lf 756694358199435294) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284441139) (lf 9372026939125384740892) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 1157540562887917588) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117028513516011702) (lf 909808493555531796) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 954848893111279762) (lf 1144013272338382900) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34638576115739) (lf 8043735271623384268840) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 141303753916466) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 1071946878649925654) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730837) (lf 7600743184681767469072) (lf 121508719730837) (lf 121508719730837)) (node (lf 2105535) (lf 8855419035764380090414) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 8781388844198808289288) (lf 17114587351) (lf 17114587351)) (node (lf 3408201) (lf 10335174682) (lf 3408201) (lf 3408201))) (node (node (lf 128104447385737) (lf 7895918118056491204636) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094493409292) (lf 9372026971011221946454) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574767) (lf 666610812726706190) (lf 69826572574767) (lf 69826572574767)) (node (lf 3441021) (lf 1071967769371164710) (lf 3441021) (lf 3441021)))) (node (node (node (lf 43433863553039) (lf 810740302842593320) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 6863008537417445982238) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 141302814277654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641238713) (lf 7748371182666264117268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054252200188107210772) (lf 963872585778118714) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 7527091331768779194412) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 14094180434) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 111055640805398) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798350) (lf 6346382606463792283672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521434181) (lf 9298113875234985246772) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 9127149576) (lf 1827033) (lf 1827033)) (node (lf 3162451) (lf 1098968476816818212) (lf 3162451) (lf 3162451))) (node (node (lf 26941055082509) (lf 7527046286976412385308) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 88519813021704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 84671925010446) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 810737552788455440) (lf 409642) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 22541666230281) (lf 837759151089598488) (lf 1108013059601662002) (lf 22541666230281)) (node (lf 104465417232526) (lf 9371765730346996776988) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 1098966829160628236) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 945833992576647182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849055752) (lf 963864889196724268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135252682408119) (lf 7527046293573482151976) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002018649834291348) (lf 1157536165915082788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 115457138711701987074490430) (lf 1044916484390141972) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120407060603027) (lf 981897979403911246) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 6862999539014284247086) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 9002650693891923230728) (lf 8389369885) (lf 8389369885)) (node (lf 3309867) (lf 945866977925742614) (lf 3309867) (lf 3309867))) (node (node (lf 29140078370853) (lf 7895981166252251250712) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 9372080996614564446262) (lf 15638012101) (lf 15638012101)) (node (lf 62129453998121) (lf 666609713215078412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3228003) (lf 9002956954059747770404) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10403045515) (lf 819744752848519196) (lf 134153975529546) (lf 10403045515)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 1157560353694859278) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537855774774) (lf 8781596013080202592270) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801155093) (lf 1144009973803499566) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 7527091329569755938856) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 141300398063658) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 84665750994966) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069837) (lf 1080983768276009050) (lf 51129237069837) (lf 51129237069837)) (node (lf 516157) (lf 9150422825756193669166) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 1044909887320145928) (lf 6376087583) (lf 6376087583)) (node (lf 3391803) (lf 90170288537626) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 9372062965723380514840) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 9298113888429124780108) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517037) (lf 1107962482066243596) (lf 16980517037) (lf 16980517037)) (node (lf 3375481) (lf 115454224252966) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112710479126669) (lf 819744752982736926) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 6862945487022662680606) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1157559254585868308) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528440393833) (lf 1107966880112623636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2080579607) (lf 927841589735833654) (lf 2080579607) (lf 2080579607)) (node (lf 104466222637210) (lf 9372026945722454507560) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368537) (lf 945863679390810145) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 2818883606) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615890572) (lf 9371648630159615164432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105533) (lf 9372026949020989390894) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 74769609572360) (lf 17114587295) (lf 17114587295)) (node (lf 3539273) (lf 9002956948562189631514) (lf 3539273) (lf 3539273))) (node (node (lf 1044931881915941000) (lf 9297870667660967264284) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14832738507) (lf 9372081016405773746266) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735759) (lf 693632409685639182) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359103) (lf 1098993765584617510) (lf 3359103) (lf 3359103)))) (node (node (node (lf 96217938927759) (lf 918826693899681832) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 7822257243650597011486) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 270358) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812360888) (lf 81367216209940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119307280490633) (lf 1135009371618508858) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107381) (lf 8043618180232095678508) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 17248878696) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473695) (lf 134148203560982) (lf 3473695) (lf 3473695))) (node (node (lf 122608365592731) (lf 7822122132363240767512) (lf 122608365592731) (lf 122608365592731)) (node (lf 13691846853) (lf 9372026952319524274228) (lf 13691846853) (lf 13691846853)) (node (lf 1810649) (lf 1071931485487251464) (lf 1810649) (lf 1810649)) (node (lf 3342675) (lf 945846087204552740) (lf 3342675) (lf 3342675))) (node (node (lf 11879686285) (lf 9297933718055750565916) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300559) (lf 141296371286024) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 8560027918612425900046) (lf 16175194321) (lf 16175194321)) (node (lf 918823943845543952) (lf 13153894442) (lf 918823943845543952) (lf 918823943845543952)))))) (node (node (node (node (node (lf 1335443) (lf 1080953530431176720) (lf 14093533226) (lf 1335443)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1098966828892192776) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 882783596853903374) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198697611) (lf 1080956280485314600) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499191) (lf 9297996769550045495326) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1157540563290570778) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711438235534524476) (lf 1098959680723795988) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 1269787) (lf 981894680869027912) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9371864818334892130348) (lf 12685058205) (lf 12685058205)) (node (lf 999919527894007962) (lf 630578717172793352) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260709) (lf 115454224252950) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 6641539518842936737816) (lf 1318945) (lf 1318945)) (node (lf 1687752) (lf 9371846809433940754486) (lf 1687752) (lf 1687752)) (node (lf 2105561) (lf 9003056017858387312648) (lf 2105561) (lf 2105561)) (node (lf 3539287) (lf 882795691481907236) (lf 3539287) (lf 3539287)))) (node (node (node (lf 110511187435657) (lf 963859940656201752) (lf 16509747250) (lf 110511187435657)) (node (lf 130854635823246) (lf 8043618171436002656284) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965261) (lf 141296773808142) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982863540) (lf 882783596854001678) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674566190327676371080) (lf 819750800632234030) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 7600842277067709333544) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 10804871206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061708313116862) (lf 9076680871163843870740) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6862900449933387776138) (lf 963886879429279828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 7600878309163263246382) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 666607514997129224) (lf 14832804045) (lf 14832804045)) (node (lf 3457327) (lf 1071972167417741334) (lf 3457327) (lf 3457327))) (node (node (lf 99517413531813) (lf 7527082313574408159256) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270217) (lf 9371873833230728282170) (lf 14564270217) (lf 14564270217)) (node (lf 132506789159081) (lf 1107962482066112524) (lf 132506789159081) (lf 132506789159081)) (node (lf 3285391) (lf 3355787302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740957921293) (lf 954852741669879836) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 9371900838335818137628) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 81372517810196) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 9076870019049658892302) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117108257235091) (lf 927840490224205876) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622837) (lf 9371765736944066543656) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 1318954) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 1107970178647539734) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 9371846805035894243374) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 8559982879317617229832) (lf 6375989279) (lf 6375989279)) (node (lf 3473729) (lf 1107970178647638042) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860459298954) (lf 9372081008709192351820) (lf 119860459298954) (lf 119860459298954)) (node (lf 16107798700) (lf 945832893065084940) (lf 16107798700) (lf 16107798700)) (node (lf 3506553) (lf 409638) (lf 3506553) (lf 3506553)))) (node (node (node (lf 918828891648401546) (lf 963859941058854942) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 8043555122140730982430) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369477) (lf 10804838422) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 9002704743684521541652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691241495) (lf 1116992774085738550) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1157560357318737988) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 127550328455190) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870927) (lf 9371765723749927010320) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 7896026217641687826484) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 1044909887320277000) (lf 761937) (lf 761937)) (node (lf 3391821) (lf 135250265948186) (lf 3391821) (lf 3391821))) (node (node (lf 58827026571307) (lf 7527028272577902870556) (lf 58827026571307) (lf 58827026571307)) (node (lf 13758931085) (lf 141296773898254) (lf 13758931085) (lf 13758931085)) (node (lf 139654084812974) (lf 945833992576483342) (lf 139654084812974) (lf 139654084812974)) (node (lf 3539327) (lf 1108016358136594470) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 319497) (lf 734172511369134104) (lf 1098989367538040882) (lf 319497)) (node (lf 25841409253391) (lf 7896017197248293535772) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 666609719321985036) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 1071934784022036494) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190414786698) (lf 783720904101576748) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 65424633258023) (lf 9150566932148176764958) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206549) (lf 10335035418) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549853) (lf 882786895388819476) (lf 16980549853) (lf 16980549853))) (node (node (lf 50031738740763) (lf 1144024267454660680) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 9371900847131911159852) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 5682236760618164142088) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 409622) (lf 3326247) (lf 3326247))) (node (node (lf 270353) (lf 6641584554839210524696) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 8855364996966898057270) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 130851011411976) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440993) (lf 1071946878650040356) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109961364504713) (lf 1134996726496591896) (lf 9003083072441500418116) (lf 109961364504713)) (node (lf 3288719377) (lf 9371783744745506291740) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 882794047180668942) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 1107963581577969678) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 927837191689322542) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 9371729708147047514152) (lf 3825639465) (lf 3825639465)) (node (lf 16577667287) (lf 141300800765990) (lf 16577667287) (lf 16577667287)) (node (lf 1056893) (lf 115458653700116) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 1135023665269669972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 9150404811357684154414) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 81372987424776) (lf 14832738461) (lf 14832738461)) (node (lf 3227955) (lf 1108013059601661974) (lf 3227955) (lf 3227955))) (node (node (lf 98967590576290) (lf 7822239225953552613400) (lf 98967590576290) (lf 98967590576290)) (node (lf 128107668906121) (lf 9298140900131284402234) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033337000) (lf 7748326142271943819276) (lf 131957033337000) (lf 131957033337000)) (node (lf 3457393) (lf 127550328487974) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1207006484530069517) (lf 1116982328255512604) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686377) (lf 9150566931048665137180) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 1157536164841340948) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310192311) (lf 81366679207956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136316053) (lf 1080962877555081268) (lf 117110136316053) (lf 117110136316053)) (node (lf 9150418326558640242840) (lf 8043699242826365239336) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 141302814277682) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 90163309215766) (lf 3375377) (lf 3375377))) (node (node (lf 103914386186381) (lf 1144052854756982908) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 8855401021365870575662) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 738665109035188232) (lf 17114587355) (lf 17114587355)) (node (lf 3178821) (lf 10335109146) (lf 3178821) (lf 3178821))) (node (node (lf 89462576903014139050622984) (lf 7526983236581629083676) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 51132458688525) (lf 9372026969911710318676) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574827) (lf 111060070252556) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375485) (lf 1098986069003108390) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2080514063) (lf 1144003926154002462) (lf 2080514063) (lf 2080514063)) (node (lf 64324987297813) (lf 6862999530218191224862) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 17247387670) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456441) (lf 738671706104954900) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 918836589504331834) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 9150395803058917769260) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 1157552661676752978) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 311318) (lf 3391773) (lf 3391773))) (node (node (lf 52228882882575) (lf 9372080975723843518480) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 7896125296833490157620) (lf 46734412161093) (lf 46734412161093)) (node (lf 663585) (lf 9127116808) (lf 663585) (lf 663585)) (node (lf 3359055) (lf 945846087204519972) (lf 3359055) (lf 3359055))) (node (node (lf 1417261) (lf 9371702679952213475356) (lf 1417261) (lf 1417261)) (node (lf 52232104534031) (lf 725156514947497992) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974385) (lf 693632410490978318) (lf 1974385) (lf 1974385)) (node (lf 756694357259911184) (lf 16509747238) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1122313) (lf 783715955561054232) (lf 14093533234) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 7527091322972686172188) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491791) (lf 1157515273583230988) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104933028083) (lf 78068681359374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 918828892922937388) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9372080983420424912926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 90168610832420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 882786895388885012) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 1080976071694614604) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 9372026947921477763116) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 7748272096877392019464) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 1098986069003108374) (lf 3522857) (lf 3522857))) (node (node (lf 1319057) (lf 9371702677753190219800) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 9150666024534118629430) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 639588116256112652) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 9002893903664964468772) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597722763) (lf 774708756574732316) (lf 127556905664586) (lf 9597722763)) (node (lf 7583703085) (lf 8043699236229295472668) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 1157552657113350158) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 8781559984283183562766) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 7896017203845363302440) (lf 8120639529) (lf 8120639529)) (node (lf 16577716439) (lf 141303753916454) (lf 16577716439) (lf 16577716439)) (node (lf 2105597) (lf 738675003700232214) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025429) (lf 1117010366271782998) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 7822257252446690033710) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 74769609441288) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 1108019656671526934) (lf 3391797) (lf 3391797))) (node (node (lf 3691372583) (lf 9371900836136794882072) (lf 3691372583) (lf 3691372583)) (node (lf 1486246156383649867) (lf 9372026963314640552008) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7449960491) (lf 76968632827916) (lf 7449960491) (lf 7449960491)) (node (lf 3162487) (lf 344102) (lf 3162487) (lf 3162487)))) (node (node (node (lf 112710479093899) (lf 774708756708950046) (lf 112710479093899) (lf 112710479093899)) (node (lf 168228903354419) (lf 9372062967922403770396) (lf 168228903354419) (lf 168228903354419)) (node (lf 118211795902611) (lf 1157552657516003348) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371592886) (lf 945837291111366676) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 954862087250813074) (lf 837769597188259894) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576050203) (lf 9371900844932887904296) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 409633) (lf 14564384921) (lf 14564384921)) (node (lf 3490065) (lf 1098968476816801814) (lf 3490065) (lf 3490065))) (node (node (lf 8117288054694580748428) (lf 5829873768000938803216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548473) (lf 9371927869829187059758) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 9002749773083725561864) (lf 14967038111) (lf 14967038111)) (node (lf 3424585) (lf 9002893898167406329882) (lf 3424585) (lf 3424585))) (node (node (lf 128104984289417) (lf 8043492070646436053020) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027432139) (lf 9372062999808240975958) (lf 14027432139) (lf 14027432139)) (node (lf 62129856700463) (lf 666610813532012558) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473789) (lf 1098989367538040870) (lf 3473789) (lf 3473789)))) (node (node (node (lf 43433863667727) (lf 819747502097350696) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 7379535385880762466334) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 141303216979990) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641107641) (lf 8560027921910960783380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107210760) (lf 981886984287633466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 7822239236948668891180) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 1157555961688080488) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 115454224187414) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614550765582) (lf 6641530511643681980440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521466949) (lf 9371900851529957670964) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 909801896485994504) (lf 1827025) (lf 1827025)) (node (lf 3227987) (lf 1107975676205776932) (lf 3227987) (lf 3227987))) (node (node (lf 11068316686594672508940) (lf 7822194192156302082076) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12322920488879407095822) (lf 141296371154952) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279995991730552880) (lf 738668406764765198) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 819744752043212816) (lf 945863679390810154) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 40133852274697) (lf 900809545872900120) (lf 15570108466) (lf 40133852274697)) (node (lf 130854635831471) (lf 7379535384781250838556) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465225) (lf 1157559254048997388) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 1071934784022069262) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79724190736521) (lf 981879287706239020) (lf 79724190736521) (lf 79724190736521)) (node (lf 16510288055) (lf 7822194198753371848744) (lf 16510288055) (lf 16510288055)) (node (lf 1761367) (lf 1157552658589745188) (lf 1761367) (lf 1761367)) (node (lf 140204310388959) (lf 1071938082557018132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102814874558603) (lf 1080977171206242382) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 8855247898978539700270) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 78074452492296) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 1071967769371164694) (lf 3326251) (lf 3326251))) (node (node (lf 1315079681447624741) (lf 8043555118842196099096) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490495625) (lf 8043681238323460374586) (lf 13490495625) (lf 13490495625)) (node (lf 66527500509225) (lf 666609714020384780) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260771) (lf 115459727441956) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13624270987) (lf 837759151358033948) (lf 130855977467986) (lf 13624270987)) (node (lf 11879702701) (lf 9371873816738053865500) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 10805690382) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672243) (lf 9076743918260092289038) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 7822239234749645635624) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 141300800765994) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 882790193923571734) (lf 3252619) (lf 3252619))) (node (node (lf 85835946946058649289785356) (lf 1117012565295038554) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516153) (lf 9297996778346138517550) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1071931485487022088) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 84665751093274) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 9372080980121890029592) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455051) (lf 9371900864724097204300) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174915757) (lf 9395552268) (lf 16174915757) (lf 16174915757)) (node (lf 3408249) (lf 127550328553510) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112711552868493) (lf 837759151492251678) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 7895963155152276619294) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771796639890) (lf 1107966880851607572) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 66528306077785) (lf 9932292116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30238650343447) (lf 954863187500105782) (lf 30238650343447) (lf 30238650343447)) (node (lf 12752224443) (lf 9372062974519473537064) (lf 12752224443) (lf 12752224443)) (node (lf 16711885001) (lf 1157552660737228868) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 3355754518) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 9372062977818008420398) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 74770146443272) (lf 778333) (lf 778333)) (node (lf 3162443) (lf 115459056353306) (lf 3162443) (lf 3162443))) (node (node (lf 1044936279962452104) (lf 9371657643955939688476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980237) (lf 9372063014101892137072) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735727) (lf 738668406630432782) (lf 140203907735727) (lf 140203907735727)) (node (lf 3383707) (lf 14093533222) (lf 3383707) (lf 3383707)))) (node (node (node (lf 113810124972175) (lf 927833893154439208) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925844) (lf 7896044219945569435678) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785941) (lf 1318934) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302812229816) (lf 882786895388786708) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972865490711117960) (lf 1144016570873266234) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 1157560360137310318) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490079) (lf 135247849406486) (lf 3490079) (lf 3490079))) (node (node (lf 999887088878043278) (lf 8043483061248158040088) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 14228717765) (lf 9372080995515052818484) (lf 14228717765) (lf 14228717765)) (node (lf 1810641) (lf 1098953083654127624) (lf 1810641) (lf 1810641)) (node (lf 3391829) (lf 1044925280483098660) (lf 3391829) (lf 3391829))) (node (node (lf 12684992677) (lf 6862972507520915324956) (lf 12684992677) (lf 12684992677)) (node (lf 16040730831) (lf 141296371384328) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074449) (lf 8781388847497343172622) (lf 132507192074449) (lf 132507192074449)) (node (lf 927831143100301328) (lf 1107996566926999594) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 10872832138) (lf 1116982327450206224) (lf 15972810794) (lf 10872832138)) (node (lf 26941189349415) (lf 6862999529118679597084) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197967) (lf 1157559253780561928) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 909805195020779534) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198828687) (lf 1116985077504344104) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796967) (lf 9371783745845017919518) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 1157552657918656538) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020102025498824769596) (lf 1107966880112754708) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 32437673631771) (lf 1080973872671359048) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 7896161321232462676012) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 130849266090006) (lf 3309861) (lf 3309861))) (node (node (lf 270367) (lf 6862900447727854010392) (lf 270367) (lf 270367)) (node (lf 1753288) (lf 7822338321638029361206) (lf 1753288) (lf 1753288)) (node (lf 1777825) (lf 9076842994153359736840) (lf 1777825) (lf 1777825)) (node (lf 3318163) (lf 909817289648783396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 981874339165716504) (lf 9002920942854914785348) (lf 110512261177481)) (node (lf 1450033) (lf 8855274910680699322396) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 1157509776159227918) (lf 5436448785) (lf 5436448785)) (node (lf 1117027414004367540) (lf 945833992576712718) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674638256168252850316) (lf 837765199141748782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 7895990182247599030312) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856315822102) (lf 17247322150) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9445881518900173848766) (lf 9002920916466635718676) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8043492070650799079562) (lf 981901277938794580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 7822239238048180518958) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 8559955857719852957704) (lf 16980353237) (lf 16980353237)) (node (lf 3522863) (lf 1098993765584617494) (lf 3522863) (lf 3522863))) (node (node (lf 810742502202319010) (lf 7896017195049270280216) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15638012041) (lf 8043735281518988918842) (lf 15638012041) (lf 15638012041)) (node (lf 136904835670185) (lf 9395421196) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375473) (lf 107756703268902) (lf 3375473) (lf 3375473)))) (node (node (node (lf 42333143965709) (lf 963859940924637212) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 8043744272225569259548) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 141297176690708) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 130851414065166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416524441) (lf 8043618178033072422952) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 2105386) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 10334978070) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1144046257687216240) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056825) (lf 8855364992568851546158) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 84671522357256) (lf 8523603999) (lf 8523603999)) (node (lf 3506497) (lf 10335076378) (lf 3506497) (lf 3506497))) (node (node (lf 57727649128485) (lf 6715326497336932417564) (lf 57727649128485) (lf 57727649128485)) (node (lf 119860593516682) (lf 9371927887421373104206) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554572898476) (lf 1044912086343630860) (lf 138554572898476) (lf 138554572898476)) (node (lf 3539321) (lf 909834881834975270) (lf 3539321) (lf 3539321)))) (node (node (node (lf 918828892453707914) (lf 981874339568369694) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 6862972508620426952734) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 8657354774) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554793) (lf 84672327663636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838725143) (lf 1135007172595253302) (lf 5838725143) (lf 5838725143)) (node (lf 4094124085) (lf 7527082324569524437036) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 17248583748) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244315) (lf 130849265991702) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915343) (lf 8043618164838932889616) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 9371765743541136310324) (lf 2105505) (lf 2105505)) (node (lf 1056861) (lf 1071931485487153160) (lf 1056861) (lf 1056861)) (node (lf 3440973) (lf 90163309232164) (lf 3440973) (lf 3440973))) (node (node (lf 1342130966160048171) (lf 7822176177757792567324) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14832738445) (lf 141302814277665) (lf 14832738445) (lf 14832738445)) (node (lf 131957436039342) (lf 1071934784021905422) (lf 131957436039342) (lf 131957436039342)) (node (lf 734170311808974864) (lf 15972810790) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 188431) (lf 734173610880778264) (lf 1107996566926999602) (lf 188431)) (node (lf 61026049810471) (lf 8043591149838238384156) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845519) (lf 1157506477490077708) (lf 16040845519) (lf 16040845519)) (node (lf 68727597867061) (lf 1098956382188912654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354310794) (lf 810742501865848876) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65424633258007) (lf 9298140884738121613342) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 10805788698) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664395965) (lf 945837291111530516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1270064576834273307) (lf 927853684363739212) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564735) (lf 8043744281021662281772) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 6051171642093026263048) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 909834881834975254) (lf 3424553) (lf 3424553))) (node (node (lf 1319071) (lf 6715371531134182948888) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321028) (lf 8855392018564662329398) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2900074) (lf 134149546344456) (lf 2900074) (lf 2900074)) (node (lf 3473761) (lf 1107975676205875236) (lf 3473761) (lf 3473761)))) (node (node (node (lf 109962438246537) (lf 1144003925751349272) (lf 130855037943876) (lf 109962438246537)) (node (lf 7583703087) (lf 8043681221830785957916) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 1157532865903755278) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 9529868302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14161191059) (lf 954858789453594670) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 6715425583125804515368) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 141302814277670) (lf 14967038163) (lf 14967038163)) (node (lf 1056889) (lf 9003056024455457079316) (lf 1056889) (lf 1056889))) (node (node (lf 8043618172539877081226) (lf 1144030864524427348) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 9297978763947629002798) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 693629111150755848) (lf 16980353181) (lf 16980353181)) (node (lf 3277107) (lf 1099009158747635734) (lf 3277107) (lf 3277107))) (node (node (lf 30239724216359) (lf 7896026202248525037592) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443753096) (lf 9371927876426256826426) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355079848104) (lf 84671790792716) (lf 136355079848104) (lf 136355079848104)) (node (lf 3482023) (lf 130849266024486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95117487743115) (lf 1134996726765027356) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 9298140883638609985564) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 945837291111456788) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371822294) (lf 81367216078868) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 117110136348821) (lf 1116991674574110772) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 9371864816135868874792) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 134148203626529) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 909817289648668694) (lf 3408145) (lf 3408145))) (node (node (lf 121506572230797) (lf 5829855753602429288464) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 9150548926545760272430) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 7453223270889304653832) (lf 14967070879) (lf 14967070879)) (node (lf 3293509) (lf 882790193923768346) (lf 3293509) (lf 3293509))) (node (node (lf 89464347826477860678582280) (lf 7600770212876601507868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344237589254090412032012) (lf 9372062998708729348180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856929871) (lf 8781596011980690964492) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391869) (lf 13153894438) (lf 3391869) (lf 3391869)))) (node (node (node (lf 25840603766799) (lf 774711505823563816) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 7896017198347805163550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 111061479538710) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 7231862348601457147924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13745439023113) (lf 927843788759089210) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 9297969755648862617644) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 1098993765584617505) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 3355787286) (lf 3440925) (lf 3440925))) (node (node (lf 86440483642843358226989070) (lf 5829873772398985314328) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1459212463857270853) (lf 9371864822732938641460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 74770146476040) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408207) (lf 1044925280483065892) (lf 3408207) (lf 3408207))) (node (node (lf 26941055131685) (lf 6641602571436743295004) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556239) (lf 1157502079175065608) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323209296) (lf 693632410759413774) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 774708755769425936) (lf 130849266090026) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1677860873) (lf 810737553325326360) (lf 1071984262045827122) (lf 1677860873)) (node (lf 131403519221903) (lf 7822239228152575868956) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 1157540562351046668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 882783596853936142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072140) (lf 927836092177694764) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12752191671) (lf 6641602578033813061672) (lf 12752191671) (lf 12752191671)) (node (lf 9002984002601856041108) (lf 141298250334244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093889002893308837950) (lf 909808493555761172) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120407194837147) (lf 1117004868713644108) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9298276000423524368428) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 8559928836122088685576) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 1107993268392067094) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 6641602569237720039448) (lf 1351843) (lf 1351843)) (node (lf 14027399365) (lf 9372026953419035902006) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 8781289767206029213708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162467) (lf 9002920925262728740900) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10403029131) (lf 783715955829489692) (lf 9076870052035007725642) (lf 10403029131)) (node (lf 3288670225) (lf 9298077833243826683932) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 1157555955648282638) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 9076707889463073259534) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 1116988376039227438) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 9371756729744811786280) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101266) (lf 311329) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105593) (lf 84664945688598) (lf 2105593) (lf 2105593))) (node (node (lf 51129237069845) (lf 1135024764781297750) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 8043618181331607306286) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 74770146312200) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 16375513110) (lf 3424565) (lf 3424565))) (node (node (lf 1324087980348211239) (lf 9371909843336049639448) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246157188956235) (lf 9372081006510169096264) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7181262891) (lf 76969169698828) (lf 7181262891) (lf 7181262891)) (node (lf 3211639) (lf 107756703334438) (lf 3211639) (lf 3211639)))) (node (node (node (lf 112711552835723) (lf 783715955963707422) (lf 112711552835723) (lf 112711552835723)) (node (lf 168229171789875) (lf 9372080982320913285148) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410819158163) (lf 1157555956050935828) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050111280234678) (lf 1071938082556788756) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 954862087519248530) (lf 900819991971561526) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 32439015923739) (lf 9371909852132142661672) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 1318962) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 1107975676205760534) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615939732) (lf 6862891436130552741904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548465) (lf 9150666020136072118318) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 9076536749378697986056) (lf 17114587343) (lf 17114587343)) (node (lf 3457353) (lf 107762474844186) (lf 3457353) (lf 3457353))) (node (node (lf 828759099802157192) (lf 8855148809891132719132) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13758980293) (lf 9372081014206750490710) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324303) (lf 8781316789903305113614) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506557) (lf 13556596774) (lf 3506557) (lf 3506557)))) (node (node (node (lf 87420906365067) (lf 837761900606865448) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 7527109338470707314718) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 141303619682326) (lf 134704738771155) (lf 134704738771155)) (node (lf 136904835801273) (lf 9002749779680795328532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84628054252200188107194376) (lf 1080966176089964602) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 7896026213243641315372) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 1157559260223012968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359007) (lf 127550328487958) (lf 3359007) (lf 3359007))) (node (node (lf 105014032031887) (lf 6862891440528599253016) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 9371909858729212428340) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 945830694041829384) (lf 2105567) (lf 2105567)) (node (lf 3277139) (lf 11006165028) (lf 3277139) (lf 3277139))) (node (node (lf 11068316686594672459788) (lf 7895981168451274506268) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448523) (lf 738665108095639560) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161131920359472) (lf 738668407033200654) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 837759150552727568) (lf 1071964470836232234) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 40134926016521) (lf 918823944382414872) (lf 1108016358136594482) (lf 40134926016521)) (node (lf 130853696299150) (lf 7527109337371195686940) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965263) (lf 10805673996) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 1098956382188945422) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059469) (lf 1116987276527599660) (lf 114908697059469) (lf 114908697059469)) (node (lf 135252682408119) (lf 7895981175048344272936) (lf 135252682408119) (lf 135252682408119)) (node (lf 65427317907539) (lf 1157555957124677668) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310388927) (lf 1098959680723894292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073885339) (lf 1117005968225271886) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 9371756733043346669614) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 666607513118081032) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 1098989367538040854) (lf 3391789) (lf 3391789))) (node (node (lf 160531650773029) (lf 7600842268271616311320) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638077641) (lf 8043699252721969889338) (lf 15638077641) (lf 15638077641)) (node (lf 1621361844068098120) (lf 693631310174011404) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309923) (lf 8781695104366632828964) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624369291) (lf 900809546141335580) (lf 135254024044626) (lf 13624369291)) (node (lf 11879702697) (lf 7896161312436369653788) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 17248141326) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 115458251046926) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039680132481045) (lf 837768497676632116) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622839) (lf 7896026211044618059816) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 141302814277674) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 909811792090447894) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 1135026963804553306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516145) (lf 9371783754641110941742) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1098953083653898248) (lf 8523604055) (lf 8523604055)) (node (lf 3375425) (lf 909811792090546202) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 6198817663272125448220) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 8043744298613848326220) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980222125) (lf 945832893065019404) (lf 16980222125) (lf 16980222125)) (node (lf 3424633) (lf 130849266090022) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112711552966797) (lf 900809546275553310) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661834773) (lf 6420241643651337650206) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970819895442) (lf 1157560354097512468) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528306077753) (lf 6051225691885624573972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 47830836387863) (lf 963870386754863158) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222637210) (lf 9372080988917983051816) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 1157555959272161348) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 107756703236118) (lf 3424537) (lf 3424537))) (node (node (lf 17044242358287) (lf 9371702673355143708688) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 9372080992216517935150) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 882780298319020040) (lf 778329) (lf 778329)) (node (lf 3244363) (lf 127553684439066) (lf 3244363) (lf 3244363))) (node (node (lf 1044936280432255112) (lf 6346436651858344083484) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027432077) (lf 9372081028500401651824) (lf 14027432077) (lf 14027432077)) (node (lf 132507191861423) (lf 78067875889166) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408255) (lf 1071984262045827110) (lf 3408255) (lf 3408255)))) (node (node (node (lf 113811198713999) (lf 954855490918711336) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098979476296204436) (lf 8043618172535514284062) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470319301) (lf 2105366) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302006923448) (lf 909808493555662868) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972878685320454292) (lf 918844286085726280) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107357) (lf 7822338316140471222316) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 17248927854) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522847) (lf 344086) (lf 3522847) (lf 3522847))) (node (node (lf 999903581619609754) (lf 9371648634557661675544) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14228750533) (lf 8043618185729653817398) (lf 14228750533) (lf 14228750533)) (node (lf 2105565) (lf 1107960283043086344) (lf 2105565) (lf 2105565)) (node (lf 3424597) (lf 1071946878649974820) (lf 3424597) (lf 3424597))) (node (node (lf 11611185293) (lf 8043564128240474112028) (lf 11611185293) (lf 11611185293)) (node (lf 14027448463) (lf 1157540562082611208) (lf 14027448463) (lf 14027448463)) (node (lf 16175145169) (lf 90169483231246) (lf 16175145169) (lf 16175145169)) (node (lf 954852740864573456) (lf 13556596778) (lf 954852740864573456) (lf 954852740864573456)))))))
set_option maxRecDepth 524288 in
private def p31546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c05a86b50d661adc5cc8b9b06c20d6c305860f04fa2d9a0d1c6b30d6e2e643be8ac5056a111435c86b50b82170c24f8b9b0d5216141b3836119e22e440d1911b223a19943078b670ada447c88c8965003626c40668102a23316241b383652231447e35c86b70b5630022b6c6b30d722e5c11c86b717320ad424f86a9002a074438787110d861b143d586e10bee15b4214842d01ee2e144b280251361447635486b50d662e6c35b8b99093e11143be8ac5056a33c45c888e9097e2e4c2298592a2371acc35c8b9704721adc5cc82b50d6a17042e1849f0d5216241b383650f7e1f0c36186c50f561c442fb81d1085a00544b2911980ba02aa678c60d098a144c332847121861ef20d1c77d0d721ad42e083c90b8607b424f86b30d6e2e645cd8b910f6a3154241848119ee337430781a306e91ed635b86b90b55068e3a8870903451d3e3c3874e8efb1ae435a85c30d661adc5cc8b9b11d20d843e4877c893f1acc474849f0f6a1f2630285928f6b1acc35b8b990d6a2e6c35c8b970b322b141b085c30efb42c45b3860f1a0118ee36486e4893f127c35986b9172e1adc5cc8597170a166456286b517361aa42bf836706c20d6c2e185c121622d9c30782f30c760dac1f2837717221314289868b0fa61b0c3bf8473016a02f43a6c15b143518ee35986b717321ad45cd8b670c1e33c435c8b970b2e2e142cc8ac50b2a16242c2857f0922338c1d78b9108d200a462d80d901aa017c884449f8d661ae447486b50b8617041e491190b261acc35b8b990d722e5c2cb8b850b322b142c485950b0a0ebc01489b1099a0adc0138965031a005430586b517361aa42bf849f0c32124c5b380b505e603dc36e86c10f9e1a1224fc6b30d6e2e6426682b70d722e5c216818d0c16166456285970d6a2e6c354836106b618ac5c881a50a2609e405a80f70dba1b7c37186c10d861b1c3be878d0f8a11cc238856f0cc20dc424f863b0e9a1f243da51198d721ad42e085c30d662e5c35b8b990b2e2e142cc8ac50b2a0d941b083770c56069488bc39d03c1445662f865b18a9444e1ad836104f944460858c92a21f0dc4886c58f0e9a442e3e48796a21315fc1b3835b02b602b40ac51078a360be4882c14122071bcc36387d70d1544060588006a1ff00ec09750fd816243ee01d8006a1f31ae435a85c0a1ef1acc2ab858ca1eb168c34049fba1ea0bb417489faa1eb27c417b8a2aa1e70d2433190f1a1961d0a877d0c9028904761a985770301046608e8119000d43162b790c508e543b62b7909f0fb61e22875c32d052d43a61ae90e7869a086a4c1c07300e2260a872c037000d04ae26b8494825304ac0008128a1b7152c86f90daa1c7135c1bf50e186ee14941f450df8a3a147c1bf499f815a03424c4c98900de267a86ec7410691411e2c7904703cd436e21883990b19116e280845aa17b42f41a450d9834a078286bc19703ad435630186508acf0a942b350d385163a1a868c03700c1433e35586af137543363648794a1971b0c3df50c98ade1bb43e8878a827b42a409e471f8fa21c7a137c31104dd431e0c8852d00be0562862c78b21871f443be47918d8e1e442b7476b85ee145c0fb83d30e421e4c3b550c1854a18d485fc349213e42f639f87db8fba1f6a85ccf9d09da3e62137c2e7054a094c1a490b904dd42ee3e88734a1731cd43e887408f73137433f46e78f721b9a60ac5a70d01304e1228303034a30546098368a16f091418181a50405159e1788566a16b064c852858506d142ce0a282730dde1cde3e08736a1630694857c30304f5159e12983110ace09ba856c43721570ddc1d750a98de60d243638746994b329465383688f4b0c9416d47198f4a1c6282dd05b03d1429e0c984df020142960c98100a1471d7c3ba509d85f2427234dc6ab0a7e1a6a1e7c3b3079d428635585430d35427e355869aa13b1ab428d8349028a1d0484dc7d10dd9426635885f5212f0d243d687af0e891db63ee876ca12b09dc0d647998f32163a2b3c7350e6e1b0436187410dde0d242b381449857083c1098c2a824315dc1b38353024205fa83cc58906ce0d9402e80a6a09b181c83c471d87d6413235fc6bf0e391c3635f870c972b1ae435b859b0b3a2e52849c6b90d66178a3afc7b90ebd1c5e83e8cd3052231b2381c717033e1af4381509188ce1dda384c6bf0e11423e35c86b52105423638b86bd0eea1132845d0570ee542260638006971b17642e98b8c8ef31e1c3bc479d8c261dde2c7844d0f3a1e943bb5049873616a235dd049089e1dcc35d874d06e2421e1c58384a10b0b5c832508387ae1702840c44f04b241fe3bc87870e6141f61469076a0f70a34832c58f20ca096283cc6b70d660d841a982970ca141de1458c78a0eb02bc00350738f3a163a394c1a30e5241c63e48700a0df41ac836d0650b1d41ae1328256a08b41143af50698d6e1ad42418622a0cf163c12b90658f3a418e3d2872ea0c300d404650598792416282fc63516b9413682683b8a0bb0d6c1a982daa0b71c6c3b0c7870ec1416682683b695b31ae435b86b315ba2b642e98aaaa09b41343af475d8eba415e3e4874ca0ab00d400350538e2e07a2828c58f208e07aa827c7b90e2d413635e904b8f36163a824c49d0711411e38b90458f721e6a385c7cb0e1531d663a820f18d5410e1b2836103b1) (ReplayFast.packedGroup 6 0x16141b3836106a603fc39c80cd18ee2f3426290690556068c14d86030c4541a61b383610b0a03fc39c8c7706a61acc35b86b917ba1aa4330862d0536068c897860520d145962479164a2cf1acc35b86b917ba1b748b189b90b0a0d9c1b080ff0d6a1acc35c8bdf0d6e2f74307825b00a6251c63b862b21f2123c0629165823a001a8b1c2b10312133405b80f2a2c3062c28d80b72255457e0838bb0a22b445462d515d8dc21c463d78710a283062c8a050d58d6e1acc86a512f8d661adc35c8bdd0b0a15dc63c84b7225d456635b86b508fe1814311513f869203d43a18cd18f821b7a63ac279224d2d6e056800694371d0c1a4474198ee301c0778c5a88ab0d9c01a913e822715fc1b3835b0226055a029c6b30d72014c4dc894706c20d6c5ad915922ba001c63a8cd104fa1ae435b86b50d6616142bb836106a61d0414b86230346038c5e98455143612da668c6b90d6e1ad43598b7b22be1ad435986b917be1adc5ee860f19a1457e31287418d721acc2c2857706c20d4c3018605053e12dc3a04c758d721acc2bb836706c20d4c056817f18e9457601a8c3ea2b32d6c35986b900a626e42bb836706c20d4c035818318eb2a4c06e8297034531ae35c86b30bc92d6e63486b90d6631ac8ac8c2522ba2d6c63a84130bd145766348c6b22b2309435986b906ca0d4c10e915b8826178a8acc6b90d660d941a9806b041a4562878d0f10691455e0c580f7013632c636f87c10da1033e5e680cf16f51d065e980e303451ce635a86b30d722f7c35b8bdd0c1a183c5e680cd16f503061088cb080ab1f7439c405386ca0d841ad8353216a1ae4359894700a6001c1b383610b0a03fc35a86b30d722f7c35b8bdd0afe15dc1a980ad015e031406180c102fe2f343158a5315261834645810909fe2f62029c36706c2161407f80b50d6a1acc35c857706a600d40c18a930e82294c02a80530b8d1d060c3803700861ad435986b917be1adc5ee86a906b6146c17c912b0dda1b043a0915b162a455c56d82b504620d2418d831503461e945d851578d661ae40148023176a25a41199156a2b7015c87c515984362d6a8abc6b90d6610ac0c486cf0b0a0d8404d8015003a42944dc50c98312042429d90c90285047635c86b30b1215fc1b3836506b60fa41df803d007e0ef45ec80a702b204745e4896914a62a4c0388109184d455615b866101ee454e3e291518f261b8a66fc22f0bed32ee65d8cdf041e32aa8a7c03d000d44d62cd9134a1f702b487d512b85f2051288fc60f223d33466688cb306c20d4c63b82972255453635c86b50b8543661b2836121b1414e2cc9052a29715bc04b86c50f1d45262b791478dbe1f043c646c58d8a1b4a8a2c7a722871f7437b514181ee2e5c0a2472b8e561ede3e587b6a0ff1adc35a86b30c06193c3288625093a0a1412d844b20fe095289fc037023944f61b08353052d44ee2d481d8a27302ac4b441ab832e06aa89bc6b70d6a032c064862aa26b007c6005133937618cc4db51318d6a1acc35b8be10d722f7c2c48585075e2edc2cb801d180144be3198bd2a25b1adc35a86b317c218cc5eb5077819e188a2d8c6b90d6e16c43598bdd13722b6c5da859d00423002669ccd320ee32d2895c28b034544a636486d6a0a7006c600479b82be30d235ec58f059e1e6c35e9052a24f1adc35a85850afe18943158605092544962c4836706ca01a40338035015142ce0c490b2a243133407b511d8b120d9c1b280270155446e14681a2a23344341ba47978f2e163a822c58f208a0ed2650c0b109292e661b0835b04f52e5e37687d10db92e4e36287ac809f013c0034b91899a1df25c2c6b90d6e16ac01485a8958b1ae435b8cf71942074c2d84a1b8d6e1acc32849b18cca0e543e187af0ead259605a849a8ea71b2438a46c78d721adc2d446c3834a0a0a24fc03f000d0e3e11d842d0135068e35986b717321ae435a85850afe15dc2e081a3071e12fc26284c9099a2e4c5c88b8513620ddc2488493019a189430184b6871f068c35c86b50b82127c35986b717322e6c35485850afe446c361860b0c1a183c5c88b670922033c1b5837714362e1428d82f9071e1b043e78688871f1acc35c8b9708521d4c1c746c3a23602d424f86b30d6e2e6435c8b970d6a2e6c354858906ce0d943618a1b0312146c17c877d0d160d1415a82b70f9e1f5c56289b10d821b1c3d486f30bee0514214842d00862e144b2802901551b0e88d80b50d721ad42e085c3093e1acc35b8b99172e1aa488e86650f7a1efc3e286c10d861b1c3e787ab0dc644844d8818b01ee005488c8965224708ec21685f6a2431ad43598b9b0d52032c0648b9116ce144c88fc2f30d15447615b82b1136203245b3511b83461ae435a85c10b861acc2bf836706b6446c88e8a1b00be056a88ec49f0d661adc5cc86b9172e1ad45cd86a90b0a0d9c1b0851b05f21a2c3be87cf068a0ad415b86c1158a26c43d481030bee00a42148b84a2371acc35b8b990d6a2e6c2c2857f0c16183424a8b908efb0be428d86650d161d363de856d8fa21f3a0d1c6b90d6a17042e1849f0d661adc5cc8b9717361aa42bf836706b61df456282b50472068c05a856d223619943de87bf0d821b0c3e787ab0bee1594216868b12ca0be402e874ca237068c05a86b30d6e2e642c2836706c2133407f89b08adb)) (q (ReplayFast.packedGroup 6 0x1ad435986a9136a26544de84c5056a12062cc877c823b014c359905315aa033e05c8c62812b014c35b86b314aa27b44ad905312fd01de35b86b50b1215fc1b2835b21f20fa424784810c55014e35c86b30b1215fc1b3836506b6251c029807714a6056c8848159019e025489b90f9000e00ec08e80a709470e740164095812a3402067c09500a6128c0678c1c894743e402986b30d7201dc529910906b615fc1b3815b128e1ad435b84a322ca18aa251c6b30d7201dc529835b00a615fc1b3815b06ca120613b82032299033e35986b90b120d941b38053015625a404a8c07012630e435986b906ce014c2bf835b00ee294c0ac803b221241a204ac35b00a615fc1b386b30d7201dc529815b0d6a2f7c35b8bdd0c1a183c0674077a1f21acc35b86b917ba0d941a9835b06c21ce485a89b9056e13342c4836700a602ac4b486ed0d6a2f7c17c851b012a01dc306860f179a2dec24090e1176a16c400e8bef0e6a011405a86c3162901de04a858900a61bb435986b70d722f741b2835306b60d8403b8739216a26e415b84cd06ce02ac4b481310d6a2f7c3548c070efa3074077801d003616540228c5b176a2b6c58a90e121b2036204ac58900a61bb42bf83e90d661adc35c8bdd06ca0d4c1ad836100ee1ce485a89b9056e13341b380ab12d21ad45ef82f90a36062435485850aee182c8ac868b0f9e1b043c587bd0cc218b425b8bd30942128c60b8bff012a15ba39cc6b30d721ad45ef851b05f200546088bcd0e7226e435b8bdd099a0adc549860b00ee1aa41b083530d161f3c36087bd0cc218b414d81a3051e0a446544a938d6a1acc35c8bdf0a360be400a8c11179a120439c89b90d6e2f7426682b70e6a02dc5bd80b522251cd60c487348e73120435a86b30d722f7c17c851b03121aa42c283670e71120637680530d721acc2c485850afe15dc1b3836106a604140bf8a9302122f6427e8c77137203fc24083e921f1304637686b30d7215fc2bb836706a63044082817f152604242808bd898231acc35b86b917ba1ad45ef860d05f2146c0c486a90b0a0d9c1b08bc9137203fc05a9104979313140c482b701721cd607b8b9702811bb639a86b90d661bb45ec803f00ee42ac35c86b3128e16141b3836106a602b409080ff152626e406e80df03462f4c608829a8ddb1ae435986ed0aee14dc5e4835306ce14ec8b38a928ddb139439a803f020a04c42bb836706a60f1c8af86ed015a049c8b3c40703051bb602986b90d6616141b3836101fe303c37689b8a2bf1ae435989470b0a0d9c1b0835b016a03fc4dc80b701722dec5e6827d227318642c947358d721acc2bb836706a605fc549873517b22ec60848c928ddb1acc35b86b917ba0adc26686b517be0be428d818900a61aa42c4836706ca050437686c10dba1e2c07b856f002a025489c473986c21ce239ac6b50d661ae45ef82f90a360624354858506ce0d845d8873513721ce607f80b50e72441239acbb10d661ae41a9857700ee0d9c0bf8a930d6a2f7c35b8bdd0afe037c06e8bd303461cd45e6845109fd1cd615b84cd05f2146c0c486a906c20d4c30680b902821bb439a829aa1571acc35c9069928e001a63bc6b30d720d4c2bb807706ce05fc54989470b0a037c06e8bd30346114425b8c118c96164a343c2f90a361a1c3a6866097631acc35c83530aee0d9c0bf8a93020e2ec41ad82de8e6b1b0431687bd0cc1031e35c86b50b8d01de35a86b30d722f7c28d8c770d8201dc35486b717ba1f3c88f8b7b05f21a2c3058b9880ef1ad435c85c10d721acc35a8bdf0d6e2f7417c8c770d821f3c28d86a90d1618345e6860b223e2dec03b8053128e16142bf8377023a422424d407798ee1b043e786b50d661ae45ef82f90a361adc5ee86a900ee459c5e640778d661ae403b80c716f602dc4dc836706c202d42c280fe818f01dc05a8c770d821f3c35a86b30d722f7c17c851b0d52444c305868a80ef30440cc8c770d821cd437686b50d661ae45ef82f90a36062402989470d6e2f742c4836706ca0d6c1a9912b028204148558b7b20d225a40538c41018e001c03b82db22be2a4a834c6b90d6602440229069162942ae30782b104e541a60d2802e982331dc36086ed0d6a1acc35c8bdf0a36062402986b717ba16241b38365015625a48b48bcd22da182c3078b7b20d244ac0228b15034a30445da85b1019a45aa608c6b30d72162463b86c121f245a45e68585182242aa834c6b90d6645a45e686ed0b0a15fc05a9069225e126a8b6c6b90d6631dc36087cf0d6a2f7c17c851b0d521a2a834c6b30d720d9c1b08585016a040c4dc80b716f616241b28053015625a45da85b120d206940228b14a2d71acc35c858906ca0d9c02980ab12d216141b0810317e200744dc51698d661ae43e786b517be0be428d86b717ba1aa48b3c60d0d1541a635986b90b120d941b38053015625a435a8bdf05f2146c0c4858506c205145f780b5003a040c4dc4c118d661ae42c4836506ce014c055896918ee1b043e786b517be146c35b8bdd0d5216ac6088045162a069488f8b7a98ef1acc35c818900a61adc5ee86a90b1216142bf836706ca1b743de8c771372133415b80f501e6005405a80b901562f344b4801d176a44bc1d79069093544be1bb90f8a0d3182c2ca866498ef1acc35c916716f61ef435b8bdd0d6a) (ReplayFast.packedGroup 6 0x115635b823500820f3c35c80270b5508d61e786b50d661adc5f0860b06ce0d8427e8585020626f415b80410b2a1aa426686650f7e1f043d5839b0f6a11541c08bcb00a6107c27e91270082165435a86b30d520d841ad8279034a2c6411a85f688ab1acc35a836706c213f42c28103137a1adc22a462b8d6e1acc327445588aa180c32744558d6a1acc1b0835301010f3e35b80410d7216a2020c4fd0d6a1acc35b8be100a60d9c2c283610c56040c4de84550d6a1acc35b8be106ce0d8427e85850c56040c4de84cd056e0d6c2bf804102b6010c0ab80370c16253402986a90b120ebc1b59159000e044c08d8a9517b61f3c31686030cc2188c32787bd06ee0e043e88bc517961d94212850b079d18ae1ad84fd0afe0d9c020815b02ae00dc30586b50d661adc5f0894d00a61aa42c28361002a001c0588113152a03fc3e789bd0c060adc311849306d626c41ce8bb688af25b4067d05315bd010635986b509fa1adc5f0805306ce16242c28361019e010408183af137a11565db85971405010635986b50c562df452b818909fa182c35b8be1129a014c354836106a6005452982b7099a115c2cb8599176e2b7c013804112da010c11d842d01361b5436987930f5e1f14370866101ea18b4516800708aa2a5406e829f853e2e6a516c36106b6000403081a504f1115e35a86b30d6e2f8452984cd056e00540678a57031213f4305894d0d520d9c2bb835318aa28b433280b90f8a2f443c986e301ea01043cd80070162115c0bf8c8717b6042454a479b8d6a1acc22a8037006a2a543cd8c8694a71ad435984fd147b0d9c2c28361147928b635a86b30b0a15fc24989bb17a1033e35986b509fa182c35b8be100a61aa41b3858506c20dac0678bb7145a00544d882b7147b03fc4de4a2d80a61ad435986b717c2165c62a83670b0a0d840818c0113db27b44de40cf8d661ad43158b7d14ae13f435b8be100a60d9c2c28361073a040c4de8041019e449486c8adf0b32280e62a8c0113db03bc63940cf89fa1ad43598377019e2f42315c6b50d66295c27e860b0d6e2f8402986a906ce16141b0825b0562449c315836b140626f4081801513da26c62148597099226c2501c6b70d6a096c27e91270c561acc5f08053016e31542cb89eda25e2eda040c29b0101277601b91009377315466e846919d913f627e914c937313ec27f83bf16b502060408b9a89fb010487c83dd0d661ad487c805f14ae015c4a68b5b0d6a1acc4a680070d6a1acc35b83670afe15dc1a980af09fa05fc5ed8a9502121f3c64289dd190526de89a8bb692b7062417c86c08f9f1ad435986b717c216142bb836106a612dc14d8bd7034618cc0748c788d83146c881912a812b06248834085873a0dea020c0412299020635a86b3225a02145eb40418102010430586b70d6a1acc35485850afe15dc1b3836506c20d6c101819712d6056c00380b1137203fc4ad897f137626f428d82f90d161f3c36087bd13da068c86a82ab096e26dc04a84bf0cc127b61b0835b06ca080c0cb83530e720a6a4dcc08100820d6c1b28203032e001c05886b70d6a0d841a98c6d18e227b4636828521aa41f4634495b81da0d6c1b28203008202044b58197000e02c44dc857f06ce056c30580530d6e1ad435986a90b0a15dc0778a030346435407184b717ae2f54524895b016e16645bb90b715ad280e35b86b50b0a15fc1b083530536180c3128623216e118c24985b117fe41fc5fe49b98d6e1ad41b08353188e310462989b913db068c14d89dd8c0641fc231862293730a1414790d518bd25ae0cb8b5a92d3062c15b84cd01e6454c332495f8fae1bce3c986f292b70adc5c847398c06164a2d8c39d0061025635b86b3226502160718c7881034174040408381062944516810d13b9020e2d88a8702122eba040c57f00821adc35a86b30aee020427f80770c0a23f43118457000d020603b857f06b60d9c0ac808119261acc5d7857706ce0d4c084817f150d02063598a2d00ef324c66382d719b1010630586b30afe0d9c1ad8353012a0564020803d00ee0b6c4b48083010a1204040896b06b60d4c16d896912b61ce2042c35b06a60b6c2bf836702b2014c35c86b3040a17a404289b9174a175460c895f191126e62bf835b06ce056404286b90d6608142f480531926042c5e385d51832257e0998c56810b1ae435982050bd2014c51e85d519fd020e1ad835305b600f44b4806b0d66020c042848112be25ae4ee8a51145a043464949698afe15dc280495f86b60d4c16d895b03121ad435986a917662ebc543851b05f21a2c29d831f02121bfe3ec81730d931b2437f495b8d6616c464947398d662ebc5d88a868ddb0d8407f802c8d87425c2fb45b18216041c548404186b60d9489e81a3012a0d4c16d80410d721ad42e083bf077a424c110857f06ce05642d884818d66120450145b1836a32e2240c6b316aa444459f4095a1f215fc1b3803f0b120d9401d80a7020a000c35b86b50b0a15dc1f49159012a438489c86250c0612dc1c3411d995e33e41468ccc812b15fc2c483e906b60d9c03b815b0c161adc35a86b30b0a0d84315914d06fa42dc1ce839b0206025408e8be1179e25ac56e89bb0a360be426380b900360acc39a411d86ce0d842c2810300a61ad435986a90b62133415b811d12da12044af45b180a6))) (q (q (ReplayFast.packedGroup 6 0x1f043c686a906ce15dc1a980cd0192060c6398bd114ae2a540b685150add031611080530d6a1acc35b8be1176e165c3638051046a02d45f3804119ee327421484c907261d5c3d786e10eb21e4c3a3894d0d520d9c2c4857706ca0d4c158861104d603dc5e889bd018a001c0c18c730f362a540b580a7069208ec4b64235808233dc64e86b50d660d841ad8a5284431ad43598bb706ce16242c2836506c20054054896d003a031e08089bc812730e461a865b1875014606386b30d6a16241b2836700a202a44b6818d012602d42c2857706c20d4c0808183137a2a5400e8bb704420e045e5807115b63092110c6b50d661adc5f084cd056e0d841a98bd701be150407986db0fba1e04253862d225a0a7a063c0510d6a1acc35b8be106ce16141b08101137a133415b80c68257181c31540cf8922119c5e840c780a61acc35a858906ca0d9c02880a912da08ec0c68093016a0d4c07680f70dc61e4c3d880c70b2a44c454985cb0442172c35986b50b120d941b380a912da15dc2f4908f082d031e02986b30d6a16241b2836700a202a422a4051812602d40cc86b50d661adc5f08053002a014451680c7004e009456f89bd0b320ad4095818b099a457407b40c780a20e744d88a2d002a024c05a80410d6a1acc35b8be100a61aa41b2835312da0634063859915be00a44de823519660adc26680f718721b8c3c987b1019e17ca11ac6b30d6a014435b8be100a6031c2cc8adf005226f44b6818d073a26c45168015012602d4354836506a6197c32e80f70dc61b7c3c987c10f621b4404c85f30b96088c5af82130422329a063c6b30d6a25b40c68051073a26c45168015012602d40cc86b717c2014c35480c70b9617d43d687b30f5e1d2c370871502562b7c01489bd056e4482095c2b503a1031e02883a719ea30d435a86b306ca0d4c0638cae80a300540cc80410d6a1acc35b8be100a61aa41b28353176e10a42cb84c907262b143ac87930f621b1c61a805112da08ec2fa8caf019f172c063c2130f7d014636386b50d662edc049894d06ce16241b280a7019e031c1be837b00a2017484481ac818f014c35a86b30d6e2f842cb80410b0a15fc66e8491018e2f42067c6c700a61ad435986b717c22edc2cb8093129a02bc003879b18e5031e02986b50d661adc5f08597129a0db42338bc519da014483a40938332010435a86b30d6e2f844a6805306ce16241b2836106b6024c4b680a9014e031c5db8597158a033c1bd805d04fa06b2063c0410d6a1acc35b8be100a60e741d38027019e2b7c2cc8cf68127010435a86b30d6e2f8402983670b0a15fc1ad8093018e056c52b812b073a0e9c24d80cf17a233dc62d8c1d017a16640228b7d15be069458c412b86ce024c04885850dd9031e00a8053085a08ec0c686b50d661adc5f0804301361b5c369874b0f5e1e543ad86e1018e2edc2cb84c90725031e00a80410d6a1acc35b8be100a61aa41b385850afe15dc1a9839d074e126c5e884c5018e033c61c8cf719c616642368adf0ade00a44de82b7046a03d2067c6b50d661adc5f080410b0a15fc24d8bd106c20d6c3e740c798b6312c88a8467209a314a049c0410d6a1acc35b8be10b0a15fc1b0835b0126010c0638bb7019e316c095839b09362f443e7c61104fa2df2095c04118b61ad435986b717c216142bf836106b6445413e8b7d0c222f448268494819f1ad43598043018e2edc1b383610b0a040c4de809100821adc5f080530afe04ac52b80b917a2126c1cd8ad7019d031e35986b506ce0d842c28103137a010435b8be100a600745bd8c070f9e2fc2049c6b30d6a0d9c1b08585020626f40cc804100a615fc1ad815b0126295c05c80b717a22df424d80c7008a011c58c8bc5034a0ddc56f87b5136d031e1b586b50d661adc5f0805306c20d4c5f78b7b00362edc56f83771826031a049cc0f17e2024c6104b7b899a10b411d818d0b2e007404d839516ab1b5c58ac74b0eb52b761b3857706a6060a56dc0dd052e2e6a095c0410d6a1acc4a683670b0a15fc1b0835b016a040c0ab89bd006e001c058812b04fa2f4405d8b7c95af02d402086b50d660d841ad8a57017202dc5e88b7d06ee0a0c0d280689527014c21686b50d661adc5f089bd099a0adc0c586a901ee1b8c3c987b10be52a4606a910901b12a1e02086b50d660d841ad8c5b0506310c5be8265188d295605c8515228126c600a80410d6a1acc35b8be100a60d9c2c485850afe0d942b48565085a10944b68bc5014e009c012805d00b6010c56f89bd1632295c15a82f5228202e44d84a5398aa0a0c1368b7c945b014c35a86b3047208ec56f802712d91f3e02086b50d6616142bf836b08de1f3a501c0410d6a1acc35b8be10b0a15fc1b0835b0506126c5be861117a11b5636a87930f62448a4d8c0b50f9f126c5e847bf84462d7a2f4c6b50d662f2c0298b5f0baa1ad43598bcb0d722d7c2f48073186d13f63d883cf8f261b521c7c23b085a025a11ac18302da2a52020c0410b2a182c35a86b30d6e2f8435c86a9079e0e3c11a89bd056e133433287bf0f821eac27e911d0b5513f62ca80530d6a1acc22ac6a9224625b211ac041170a08d21c7c041046a1ad4359838f170a26f21c7c043046a005402085950c161ad435986b717c2014c354818b056e133433287bf0f821b4422a838f12d9) (ReplayFast.packedGroup 6 0x19f233dc6b70cf519e635b86788353065c0d441a7832e069a0d6c197035905f60c7817c8303063c0c046a58d661a92351c6b30d451a8635986a08d271ad43494457832a115a3dfc309218d1eb60e7874386921d0c387c7c10e1d1d261a4856f219a1d2239fc73f06911e861a4874b0e911cbe12c81eb0e331c64397479b88260e22112c1e70362067a10fc21f069e08922ebc701033d173e2eb85cf00a50676132819c8f032c943a0c74119711d6e27c83c68eaf18345a547158d721adc5528b490b322d1a372c0770dc91bfe35b86ff0e2a2aac2cb8aa2818303041068213198103060608ca68e03163c88587008dff1ae435b86fe8e8333641458c7e8e2f1c5c6348cd3051e32a237bc6b90d6e1bda38ac5990b362d0a37fcb57155216745a046f7969e2a9c2cc8b4c8ddb197c35c86b31746174c5d246e58d721adc3598b33167e2cec59c8b210c62174467e46e38d721adc3718b95170216645c146e38d721adc5608ac30b2e2ae2236c6b70d6611b437186310c5e2ca2371c6b30d6e11b40d1863316a11b7e0098c78823b0d841a98299023a068a36bc7a10b1d1b562db90448da717444b1807114d11b1e2e88b528d530f24822465d8cba197e2ec85d500a5197635c84810ba22ce48888a008c57062405c82b301ed185e07b8393162a1b922fac6170b2517a635882390b3617da2e3c247014d11b6596905f169d115e220824f0151115621b851f0b190efe35885f486cf10fc053429f8c42149c349426b8d6a0b1430e867c82b706440ad423585f21a22110d1430db505b628686ad0a76061c176810d062a1bfc344416b89a21544218858c82570db421183d2823704341298f5282330624175810b0281044e26080df01e504060c680470a320512067c18905ea01140a240c78d5a144c309868a81031814057848308bd014615b84cd0ade451c079404189aa03fa01ac0c70082014401a86b50d6625341ad835316b604aa020c051006a01ac35a86b3129a014c1b3857f06b6010400a809d000e25b4080818d047610b404c8a570d9a055c08c811302361f740828bb3152a2f6c37b83150a7605ca020c04106c20d6c35986b50b0a02042bf849b17a21adc5f087cf0d661ad41b383610b0a040c4de80410e81031e2bf8589010243e41f48051007a031c00a86b50d6625341ad8353000e442452b80cf02570b6c03b8bb28203020402086b50d6616142bf849b17a2040405c8a3c82031ad435980410b0a02042bf849b17a21adc5f0836106b61f3c62d40cf8102010435a86b30d6e2f841b385850afe0d841ad8105015a03fc24d827d137a2f445be851505e22f22063c6b50d7217042c4836506ce02ac04080510afe0d4c1f4803d080e0234849821c810303140404093852e1952040c0530d6a1acc35b8be101022edc2cb8041129a16142bf826b019e0df4003809312d63282049c0530d6a1acc35b8be1176e165c82e8c87199a1ad4359809281031ad435986b717c2014c1ce80810b322b7c1b0836503bd02061ce808106c2040435a86b306ce16142bb8353019e25ac0bf8c73018e1ad43598a9506c20d4c56d40cf999a014435a86b306b60d4c01d80ce8203300435a86b306ce16141b08c55020627b2067c2db190e024e65f82d71765020635a86b30d6e2f84029836506c2078456f859904d5014635a86b30d6e2f84029836506c201440408093018a30d42cb8599176e445c56f40c58d721adc82440938102010435a86b30d6e2f841b3858906ca033c8268093018a25b405483a70d8d03160408be500a61aa42ca80c500861b541c740cf810230bc0208c390d6a1acc2c2857f019e30ca062c6b50d6601040408c3900a2280c56e8a95129a1ae435b83670b0a15fc1b085a9074e031400380af173204042488a90818b020460580510d6a1acc1b385890afe0d6c0628159184e295c084804717b62f141df83e8818b1ae435a85890afe0d941ad816c81030d9c2c28361018a05ac1d38101018a05ac1cd8051008216142bf836106b60204248827b0441020635a86b3137a1acc35a858906ca0d9c062816b074e02a44b6857706c20d4c0c18a9500e22f2c1c0812b0101088635986b516fa26f402880c502d60e9c1cd8221016a0d9c2ca80410d6e2f84354857706a62f44308896903062a5406a815f015a322a110c0410d6a1acc1b385850afe0d841ad82830206280c24d8b7d137a088462d416b818a014402086b50d661adc5f080530b0a15fc1b2836106b605ac141823516fa166456f81e1073a00a4543849b137a088605d8bd082d7014435a86b30d6e2f84029816b0b32410c56f416b816a031435a86b306ce16141b0816b137a0884080416b8d6a1acc35b8be1099a05aa135c04119ee327435a86b306c20d6c13d8ccd04ca2df2110c0c500a21ad4359894d0d720d9c2c4857f0aee0d941ad8353073a060c6398a9502be321c05680070f3605b601f820307d2171a0b5c16d002a0e744d8816a82db014435a86b30d6e2f8402983670b120d941b080a903c2115a0b5c6b50d661adc5f082b717ce014c3548c0101ee28b437187930f6217da062c0510d6a1acc35b8be100a62edc2148597099208841c987570f5e1b843638be7046a02d406289bd056e03da062c6b30d6a03145be805100a61adc5f08bb70b2e0884363823517ce10a426483930eaa)) (q (ReplayFast.packedGroup 6 0xf740608bdf0b2231ac1b087b50126182414c81ab04fa02bc003803f077a1b92049c0930dfe33ea049d04d0b221adc359857706c20d6c1a981ab04fa26e404982858afe0d6c3258381078e1e0401f81590509120635a86b90b82015c1ee84810b850dd601e8407011a44741c2412180ae2f7c2c88375007a101c04783c70242001a240c36506b6080a1c6c1d7074e16a21bac36506c20d6c1a98c2b17b63292142c6b90cbe1974363848080af31ac1b586b50d7217042c4857f07d2170c02e80570b9a017c0ff8bdf03da0f242bb835b06a6277427d82dd050a105c0c183890252192c03b86ed0f0212042e88b38850b16442e6836b0d721adc2c2857706ca0d841a9906101120fac0bf878f01fe0a1432583810b5200b40ec8bd317aa067c383874f06ea0dc44dd838d0dc62ff45fd828b17e90a1635b86b30caa0a1450185b32089280e6658c9b152231324eec36b18d61ad435c85c10b1215fc1f485c300ba015c2e681ff0b2216142bb836506c20d4c25b8389070e2f7420b81d9075e0224015817f0f1e03fa2e6c591000e16242bb835313ba116459940c186d61ae435a85c30b8231ac2c485850afe15dc1ad83530c0a180c06083e909f601740ff805705ba173450184b7166705fc1c48089082d17361b0835b18e9030635a86b90c062f7c2e181ed18d61c5c06041a3877a001a060c6b9227a068c0608b2b0b9a1b5c5998cc68183068c35c80c1171a101c61f4bdf98d633fa5eec6b90d6a170c2e085890afe0d941b087b5018a0e9c1f481ff03ad2f6e108820f18512f663068d0097af083c8234b578cbe1ae435b86b316ae17445ae45d783e2175a5e9cbd5005e2f4a5eacc97193a327c64c820f0dfd2f4e5e98c0103822fea5e9c1bf039232ba5e8c2bf0cfd2f3e28e8500979b0ccc0c04bcb80520b1c0814bc9811e022c5e3c24101552f166af800b1dbd2c5616b8b14976f15b486e4bb58522378a5d9c28f04b12ec60bf808e975f004c69c4ba5870a134425b471983721c625d1c28d036d2e6e146825497330e740ef4b9588ce3a1238cc1ab0352096c0f682550e32079a5c8c4db01fd2e162198384877313b4825858f0ebe1de41dc4b83801a34625c0c5e7049e02325bec1d3074e16b25bdc44b16bf0e2c24e838696b70eac1be4b5387fa0e5a5a8c2bf0cf92d3e1fe8b4d873e0e125a5c71904ad0a861ce8386853b0a841a6829c96930a3c8324b47851e42125a1c0131da92d06057847d08bd167e32d859e94a70e2c5294b3f851a34da543c0b701ed0ed62d685a9059219f21b7c44b0eea1dcc3af9057076a2a1c1b74ac587362b5c1c283eb208a12741e48ac506f11b2e1738748809b0dc402686cb0ea12cce35f81e696530e741be4397872e0e1258cc39b07092c56146872e95bf1bf41a44adb8ee21e2a56bc39b070d2b162318a3c95870df41bd84cf0a4a1632560c4d30cf92ae63bc876109da1f3c22683c908c60dfa51eca3d0b1d2aae8259073209e418c5344aa789c20352552c7bd154715b434543e387c60dfa529ca5307090ee622783b914ab127452a4a9589da0e141c383eb093a0ee4851844e9527104c1c24a9184c61ca2543c38b07d60e12394c72904a929a616b825703d2096c0f681ac94af196c31bc7990f6e18e22cfc6370b3e1a542f685e294ab0fac1c44a5387d60ed251ec779089528b685183b6940700dc056814702591d761da875d06dd1d8e27682d7077209643998762889f13b42274a018be627b65c9878a937b123c1bf49b98a3e26e24dbc31d2181185e26586168cbb139432e49b1831243ba09ec18902791b4e2ec86d28d0f1ab4343405183160142360c1890d81262617890b28efb1ab43be49838d5e45524b6c50f219125a615d90ea8acf06242b347d1898e29523e5c6ad19e11f064c189888f5f062484e475b807e1d6a315c4c70c551e8e35789688227062c089412b8a2204aa11ac6ad04691e7e357911e8f2b1ac466f4793831244aa3c7c03716b51e1e35b90f48eb30aec14b474b8d6e3052332c6af0cc9198e3578662828706240a141418312050209fc189027d05160c481448d2f1aac34b46998d561a62330c6af0cc11a1635686848137063404d4097831a025a2f8c6b10be117be35885ee8bef1ac42fb40f7831603da079c18b01e503c60c580f081eb062c07a468b8d5a1a2a341c6ad0d051a2635686888be71ac42f947278e961c9a391c74b0e451bd63a586f48e7b1e4c3ac46fd8f261bf2399c73d0e651b6639e86d88d971cf436546e98f0e1ba23b8c7af0ee11da63d787688e4b1ebc39247838f821e0a3bfc7c10efd1d563e087548ecb1f443b2473b8fa21cea3c6c7cb0f45163e3cf858e8adf1e542b7478b8f1e15ba3c4c78d0add1d1e3c5856e8e8b1e242b743498e8e0d222f4c745069105c60c3817082e7061c0b9416f830e05ba04cc18d013105d60c38174885310a42f4429f8d6a0a7a3dcc6b70f71171e0ca85c686cf06541b3404183260102063c2f3018d0e3e0c6838e8233143c08c49638d62448a4a6c43721c11f7616090b08157065405540a5832a0292054c1950151055e0c88156814f06540534155832205520acc19102b1060e0c7818282ff063c0bf46018d7218023e7c5b7076d040e0c9810281fb064c07e40ff832603fa340c6b70d011a9e35986a68cff1adc33f467d8d6e) (ReplayFast.packedGroup 6 0x323a600c7390d452ffe30384b308c12ff611d85f2940308ec2168a008353074c0d44be585662f925f3c2b7099a43ca552c63b22522f9a546c18f0702101453a859719d119762a3865c826f2a943324133826610b411d8749069204dc09d83cf22a20e3c0af80f2826708ec09940518476133415b82f900a204ce0b4816702c60d241e791511519014617c851b085a08ec26682b70e9215bc0b2816122520e3c099805097f7063c53f819106460c6c0418bf116fd2fb68a883cf09962fb25fac08317e315e41a886450d452fbe2bc83510d492fb600e842b17cf03dc099809a97cb006c11b8b4501ed2f86021809a97bf187c52042938e7e01541494bdd832a063c4ae823b15012f6e0c7819115060424514465f831e064432f4b15832a063c4ae842d08422a042ed8a7892ef063c0c8819312ee04244c34a8d871e04cc0794a4d949a041c5464adf8e7e015414a4a8581ba0aa456f81748cbf197c5424aa9841e2c521bac3d915520dd25ecc1fd05c5112e1c28389071612742254bd597aa39dc2348f9497ab119c2358e6e833f07c40cf4bd38a4e0c34065815a97a315540bf4bcd806202a2244c2c50c3e1a02242c48509120b8a5ccc3d707892e5e1c3843107112e3e1818278971b0c2c11e8202970b0f1421783c696bf10cc3004b5d8ab61a8a5acc6e50a960f125abc195031e101c04547cf8f9e16dc82d4b55828205c48a186ea968b334450d4b3d86760cf459dc6d302892ce62a3832302e52cd617c868a966706540c981b9003600cc5f641ff83fe06b2598c52302b52cbe1d38384809b0f2c0264b2d806200ac268843f05c52cae11d842d077d2c9e15b84cd01ea32c404c4b25856e1982591c55b030507f626b84cf070d07e60fe81f905c12c86233844b88962c7e8458372853f0c1c14f4b1d807a101c1e14b1b949e2e143004add881a0f0a56cc3370ab60602561c2430b852ab619886a295530dfc1e2837b09ae152c28e843105c52a461c2838908ab152422a4a8f87960dc2544c2bd052d29962aa8bcc94c30f941d74a4f887a1802515c5570d49280e2a5855108c11d0e2a686a2839b1d0c0e6445589a211523a0c74117a127f61978555030527761948182938315642ad85ea9377091417e82e093730b7409247b5832a064c015479d8b861714183852b0d251e0621985df048618023adc55502f91d5e2a882e28e972d443a0c6410b251cbe3238b508e3b134c33f4717899e114425b471585921d2a383c311054a4372381c56d0d111bfe0a1895f0d111bde158860f0cc11bb62a983310c9a1a8a372c3d707851b8e12780aa8dbf138407f46d3972e03ca363c4e10d011ae64c68ab30172278235bc3e506f51ad62fc86a90d670cd42f146a98bf2179a343c51f0a4a117a2c6c5f90b8900d601a8ac288ab00d422a416b806a05aa1b4c03521b50b8e01a858c85c300d41b4428185c20d2c171427f85020d5413f445988b22a3a32fc1091455197619186988cab151c19187488c97099c02945cf946a2a240838b9e8b9b2704532810b14c1162604e802c8b0b050c1c786c50de115fe15b84cd0cc60efc5c987c28aef127438e838889030efc27e809888db0a2c12a4459975a041c527445396aa0e4a226c4ed089911268318254877b00dc0a380668777051c05680d6871b0844828437580720f641e14365851e18da1b0c6bf03d50d6e316869686a7099402942858d8a1bea0d1c5b70e5d00d601a86b90d660d941a9821d22b6086a090c7790e9e119c1b98b5f0891047645d85d1116900d608e86b90d6e0d941b08035071a1ed201ac11d1946331c5ef80350d721adc359836506c233ec65c81d9041e070437f8aa915b22ab42e887150702193c37b862f1a05047601a80c5832e164a049c70303d101de2b6874680af44341b94053a0da095201ac03500ae31ac65d86b50d7217041eb8bdf006a197c1e4807700a6411465640778b6633aa029cbdf006a083c35a86b90b820f5c65e86b50d7217045ef80350cbe1aa201ac0570d6e1acc2c2857f00ee00d45ae8093209a180c09080c519f6031435b86b316ba014c1b283610345024e35b86b300ee2d74029805706ca0d840498ce5018a068c67c40938d6e1acc03b8b5d00a6015c1b283610126031408e81a38b32165c5568b991689048667184910ead024e655836106a60a6488d8cc880ef0d841a9829700ae2f7c35b86b300ee19543a0809281830eec27d40938d721adc5968b2b0ba22c941c085a91646165c67d40778d721adc35a85850aee1c5c5968b2f012611b467384b708a645645ec807681271b7c65a4077971e174c593405782421ad435c85c100ae0f74060836b17be170c2c88c6b0d6616142bf857706b60d4c16e80930fba0dd483c81a30c5a4134248845900ee0e2432581830f020a145ab84e51a020ef401a860f163d0ef62e786b90d6a1b4c2e88c3316b21e7458e407786b60d4c16e86b70d6a0eec1de800722122b74094807716362cd459e8b3b13fa0ac430884c50d0d11661ad835305ba164435c86b70d6a15dc1c383850c960eec1de8183000e4424094807716622c6c59a8b39167a2cec4fe8b21054a184426185970ef9068e2c8860909020e1c1c28459034512061a98361053212041c0846d1a0512061ad835305ba1d6c372409386b60d4c24082dd02421ad435c85c100ae)))) (q (q (q (ReplayFast.packedGroup 6 0x64c4be819512b206145428a1917e2293415b85e906921b1437e809902ea007406f8a2f0702291a0b4c19100a2116409d85131482063c09485170b9e157451282ed0d5a04e44ea8315032625f40ca8959030a01c45428a1917e2293415b85e90d8a1dc404c8097003a010c517894d07620fc209dc4590322014451282ed0d5a04e40c789d5062a064c4be81290b0e0d7c0c286890f9a1f5c3ec87db0f420aa415b82af143229345078bf10106151c34b87910c5a131c5ef867c827306440288a25031e275418a819312fa06544ac88490252161c0c2856b0aca109c21685cf149616f42dc845913f61a243ec87a105660aa415b89eb143229342d18740826b172c10e40518252014466282d719ad04ce1ac85810c3a1a4a034c5cb0d490146094835f032a063c0c2819106a2064c47a8a7f1366259c09a8169068e122452686af099a01445d580830646151c0998ba90ac616540348ba10f022cdc39c822d00de2a1414c8a1280d30614094818f14fe06544b381931366122452686af099a0d1c09a819100a223d45d58083064604cc5d4854702d21084038806904662bec2dd84590a361e443eb868a80d317a43a486c50276025a028c1931366122452686af032a259c0c78a7f025206141ac858100d22ea4028834080d3063c53f81290af206441a8806906460c7c0418b3700ef17743524069832626cc2448a4d099a1abc1a38169026a06544b381850322162c1b185630b2a180403b87a104fa1f6457d8045183601a42dc84590a361a2a03bc1931366122452684cd0d5e05a409a819512ce063c53f8129030a0644119822d15f62cdc09c85bd0bba11645cf80830a361a2c213854700ed158e357877d0cca2eb43e385bb0f4208cc57d4489868e05a409a819512ce064c4d981290b0e0d7c0c28bfb09122fa434085950d862ea43c385a1158e00cc00d8c04891304a45fd834702d204d40ca8967032626cc0c78a7f11ea06140c88bab01061aac2448ba9047604cc3d08563098e1f645d3868b0c362eb2244c8f518150d1e0b48135032a259c0c989b3031e29fc094818503220d1c15482b7055e284c5268b6917e2020c2a384890c3a187c22c8ba70a36131c05c868b0d821f5c02280470f222bec2e7842d0b7a2ea2244c19313660adc52682a9142623d42c3874a82d30d642c0860b02d20d063498bac82d306544b3848915f6011411981931366063c53f81290a360d0452684cd056e05a405a87af02c22cf20b4c341149a18345d3860f16d2064c4d982b702d206544b3848915f60114119860b026a04a42c3835f06b21604141849b03320ddc0fb8b9d17da1c821a0c60b032a259c2448afb04660d045d486ad026a064c4d981290b0e0d7c0c2868117f61e1c2d08ac7173a0acc5f6834882d3182c0ca896709122bec1198341175201140c989b30b0e0d7c0c88b9f00d205a452686810f0e16845998ac682d306544b3842709122bec02282330c1604d40c989b3031e29fc094858706be0d642c0860f0c1a133415b8b69174e05a405a8283093606641b5876a82d3146c35687af02d226c2244c60b026a06544b381931366063c53f81290b0e0d7c1ac813908b21ab428d827d068a08dc11d8ac717521e1c2de8a4d173e183c2668427008e2da40d28283016a05144d886ef02c63344079427d8272116428d819512ce063c53f85790b160d045d485bd173e109c023827d0d8a1da404b83d100d601bc03883b1166e2e842ef841684fb06544b3813908b20d045d485bd173e011c09a819313660d7c1ac86f10202458405a827d16d10d0628d86ad026a06544b381931366063c53f81290b0e0d7c0c2819100a210b4526868117f616544b187b10f662e4c1e787a1181e0aa45638a130e2a2fc45ce80830996151c3c54139826a06544b38193136616ec2df8ba9173e011c28c81390de2051405a8341016e2da21a0c35f06b209f209cc19512ce10b411d85790b161b143b48b93071e0f442f9806b07de0ec42e58417174104d6094834106860bd409c82f1026a0be457d8b69175a16ec5d48c17032a259c21681931366161c04d9157079e131c26687b1174e29342fb85950911305e0ca89670326005c4d94c158d16109c03b46c3847610b43614c13832206544ac8a25025208cc11d89f90b76292a341c50d0d0527b621689ed12c51d1e21380470e8e1d941e84c01831e06440948c11151604244bb81930c36187406c8a7b01723182545c129182225dc305818f0322064c41e8bab0106300430d861d01b2288c5458a069803063c0c889c9064614ec0ca895712ee161c1af81930cbe143434187cd0faa1f6c5c986970c5a19fc2ca8963144e168c2d08c0113c5304630581290b0e0d7c0ca818f0322064c085810d12aa20c44b78bab010614e418b8c1113b60bb434287cd0faa1f6c5c986970c5a19fc2ca896313ae168c2d08c01137d30460c78193032225bc30d861d01b227444e28a8b81763182525c18f0322292c0838a8a98171ce46054c0f80360acc04d81390f41302e2c3835f0cfe06544b381931366168c2d08ac7180300cc00d8c08975715e41a88c00949b04a45268baa96ff17a438881d088b304a40c7819108b129ce0838a0e949b063c0c88a4c942704a40c7819116fe29cc0848a12980f0a3446a4bef8bc22fba5ebc5b517ad04a60c781910252) (ReplayFast.packedGroup 6 0x4cc34481610fa6334407a422383221434285865f0b72287a0ccc01b046e05a60b1856f22520262099c1950322255c0c28565084e287c2de85b913f6197c3d087d90d110316019812900a225dc15b84cd0b0e06540c781910b0225744e4850f018a296c00d813304d2109c2168a77150216f42e682f5008a307c3e8914107ca259453d4133831e031452d803300a204a42bc835102662c54352413392ee063c0ca895d003608dc0c889c90a1e0adc26683590b022a943ec8132818b063c0ca895d025206442c58363018a2f74119822d0b9a299c2de8a77084e09a40b485dd0c010316028818f03222724287819512ba00cc0948977056e13343578185018a020c29c822314ea06641348427085a108453b8a8114f216f42dc87810b9a197c53382f50d120c845db4269825201440c78191010614e44e4850f006625dc26686af030a0d642c087910fae04ca0ccc18f032a25740c285950b4a0662111c01d0856059e552856e818b01440c781911392143c0ca895d006604a44bb84cd0d5e061406281670b2a05a40ccc9ed150105a62bc83510bf21a920b3c18f032a25740c2858b06c6059c540860102ca172c58a85dd14f21d14533876d00e60fd20b3c579030a0d4409dc069140103160c7812900a200cc2bc835f06c60d4427585370a6a29e453e813b02ca2a0454686a70c9203140ec41658b160d8c2ed86008277063c29a8a7d0ac221742bc83510b2a04ec2fb8a810bf21a9c32485928277063c0c889c90a1e0d642c087a90ada04ce11a86930cbd00ce02881290b0e0d7c0ca818f030a06440c980330212143c085895d130e2a0c09d81650e2a1a043c38a750b2a04cc5408bdd09961ac44b187b117da1e44154853917ea284a0b2c13b00a204a40198109031e042c541885d0a1e06442c583630c162eac60080830cbe14e417c868b0f9a1f6c0b2833f17ba1a642d185cb0c0105963058033025201440858109031e2a0c600865f05f2143c34587d517261f343ed819110ba2eac0418539027606544ae858706be059419e86970c5a19fc2ca85a3026617dc54041658c1600cc0948051021604240c78a831802197c17c850f0d161f643eb819110ba2eac04186ab027606143d08165063a284a0b2c18f0326261c42e819512ba161c5f68a750b4e1d0209dc051025200cc084818f0216064c4c3819512ba296c00d87b5181104ce216842b1502168453a403380a204a42c3835f032a064409d8a8b0d0204cc0b3897712ae00cc0b2842d0856289c2d08a1c82cb06540c8895713c6006c11b8169013100ce0ca819112ae278c00d82370566063c4e4835f0b0e1a042ca818506b2057c0b28033144e1ac44b186c30f621ecc8a8875301e2074405a819904d20a0c5034033832a064c2d0803317e505a60ca819112ae278c00d82370566063c4e4853b06be161c3408595030a16040c986d1079e44a466887550f6217dc51385a1006628745f184cb072a15bc07b836b0a1202d424d8a2282cf0d7c2c3805115161a042ca8129032a063c0c88359032604344aa896f137e0acc11b801b02d2275c2d085f90066272c6018c05099610ac0b3871303a2073c0cc822301321b4466880f7016a09b414189c48447063c0c8836306a201ac10982231385059e0c88195031e2554215819312de132c0b34169831e064c0c8812900a204344b7819512aa006c11b82b3085a258c3d887b3079e1d4c04c8011039d04ce094805102760d7c2c38a8b0d021654099871502d206540c7819112ee255c4e48a27143a08ec2168963003a1ec41e7806d013105a61af858700a22a2c3408595025206540c78191032604344aa896f13ae272c2168963099600743d881678e7a0e4a09dc18f03222f6c08689d8826701442c3835f032204cc5148a8b0f0d04ce02881290b0e0d7c0c78191021a2764608878680a304a42c3835f032a06440288849144a25640998237047627ac525813b149a1e1c2d187390cfd04ee028813302520644512819512b208ec525813b046e27ac1a2818f13aa064c4be8351099a059c07a80dd0eb228620b3c0510266304c22c8191032a256411989f90252289411d8a4b0b7a28d428b83430e061b720b1c15f02ce452407a413b832206544ac823713d6064c4be835f06c6005400e8a2f0b4a077a09cc4cd056e44fa099c191032a01444ac818f13aa01b40c88051032625f40ca8959002e04ec09c819100a228940c789d5062a06544ac8587030a02641e7813302c629340b4826b141e2fac173834882c706440ca805112b204e40c789d5032625f41af8351164e037414d8a18826706440ca805112b204e404c86cd0fb60f3c512818f13aa0c540c9897d025218b40998a4d164e037406f81631432291c34b864d010504ce09d819100a228940c789d5062a06140b48beb06920b9c099416983260644028897d055e04ce0998a0e827704e40c88051144a04a40c789d5062a06544ac813b0aba05a4041827d068e026436683410fb60d6a1a3c193032225f40ca801712b10d060c88051144a116417686ad031e275418a819312fa161c1af81850d9e0f3c2b683490d0a0adc305867d149909f60c78191025201444ea815f18f905a60c8818f00a227540ca895902d228ec13e806f17de27fa13ec051032205a451d84590276063c2ae8a2505da1ab409c89d5062a)) (q (ReplayFast.packedGroup 6 0xede27683b68c2f083c70d45638ac60e1a2fac51d0a4a0f122e7c0131bd1173620283888b172a441e3456b89ba0e1a2b1c49d147915761d3838688db0994236449980263b1a24bc4990af6125a286c4ff002d14160098de48a0710141c28389078611541e3438389aa0e0a24dc777223213941e483c489131aac32a445983162a121f8c6ab136d036e26380da872b0634361439383162f9a1bac18d17c90d7e2db876286b7062c30b4051854e014201cc03906e90d1e17387068687062c4c1413b847604ea036c22f00d90d061eb8b58812b1ab404a41338c3a04ca019c4cd00650cf628d8b3483bb123c1be41db83ba0d740ed433b899a2c92159c2bd01fd0a6e2a48716846b146c11a42958a361e4a141c2c90f0d09f61978bd084d700f45ab4269866e2d72111c337164507d616586c683c3134c39741a588821b8a0ccc2cb0dbd0616195874282d3137c5e54167832e42520b2c435014d02161eb808482c717e42d54161869e0d7414b413b885a025c27e8bfc827314142b88502826b13242cb866282670c1c16281298d2615ec34040c58a421a4a041c23d043501de0c582af21b901b62ea83be80d30cb410d405586ba0d5c13c4051864213040718635035e03d414a80550db500ce15b8662802f15e40c7819106a204a40288017021604340628083006615742b08537139e01a44ed82ed0d121f545c986a5032206540c789550b96176c5fe89d680d3063c0c88129018a020c0288017021a042c41883590b022eac3494033831e064409480c5010600cc02880170216064c086896f099a06544aa86af0af206141a8806906760c4c4e1813900da276c34487d70f2210b403b89d680db00cc357812900a2005c085810d031e064c0c8896f099a01a419d8313138604e409d872305aa0cfc0ca8955030a0d8c1a8806d0f162e4c09989cd02c217342dd89d7026a28020b0c04903e904ce036818f032216e409989d68273063c0c8883106b21604286850913b627442fa869282670d8c1a881350be501a60c7819102520314041803300a2005c0858193021a25bc266819512aa1abc2bc835102661ecc09c85cd05d208cc09d85650a1a142c4ed89cd0b72275c03485f282771f640c78185032215bc344806d13b504e60c88195031e25540c281390ade109c21689cd0b7a275a09cc18f032204ea099c0330252014400b810b031e064c0c8810d12de0adc0ca89550d5e061409c85cd026604ee286850b13b616fc4e64133825206440c78051002e04340c280330d5e042c0ca8955032625bc15b81390b9a031404184cd0af20d4409989db0b7604ec4eb413985d208cc3d04133806604a402880170216063c0c98191021a25bc15b84cd032a2554357818505da1a243d087d7047608cc3c889d70b9a109c2de89cc818b00cc0948051002e042c0c78193032204344b782b7099a06544aa86af030a14e418b80c513b6143417686890fae1f643c887a1084e10b411989cd13ae16f42e640c5802e0c5c0288539006604a4085818f03260644086896f056e06544aa86af030a031428589cd0b7216fc4eb85cd04760ba436187a10b2e1f944e586990d2e174431789cf0702274a062c12900a2005c085810d00da0c5c29c8033031e064c0c8896f099a1abc1af818506a21d143ed86970c5a18c414d89c680db06440ca818f12aa109c21689cd0b72275a00bc051031e0644094806d018a042442e8bab010614e40ca895d0a1e00cc4bb84cd0d5e061400b874709da1f24679401780a204a40628109031e0644036885d1756020c29c819512ba143c0198977056e13343578a77002e04cc2de85cd05ea01148a080b714da1f442c9861914f504ce0c7819512ba06145408bdd085a059a06dc0b901ee11cc86186dc802f063c0ca801712b90316094805112ee06540c88957002e063c0c8812900da20f45d5808300a2272429d819512ae182c0198977056e13343578185018a036c5138133068608cc4f885bd0b76287c60a865e826706440c28977032a255c0c789c90a76036c5138323026605a206dc23b085a05a2062c18f03222724094806d107a2eac041832300a206544ab897700661abc0c2850d0a161424111865f143e288c51385bf0c4208ec4f88a0705de036c09c406d80a204a4062810912ee0664094805102c6031408481910a16287c2848a23032a255c0b08a27006625dc0368164833306440ca801712ad05960ca819112ae10b411d82b7099a161c2c080990da20f3c66887b101ee258c05a859709360ddc50e4163832a06440288129018a04244ab8161144e10b411d853b006625dc15b84cd0d5e06142b79129002e058c04c41618322014409480c5021214ec0198977099a1abc0c2822302c2278c0b2856f0f161e44894863b0ed21f5c0d289f104d2066450f41a5844606540c8895712ee0adc266835f06b20d8c2dd865f0f3e281c0d28283016a03dc00a801d03c2169450e4269832a06444ab85870b1608cc024809b07a6005400e836b143a16941d74199844606442de85b913f61a2432f416580a204a40628109032205844f1819512ae00cc4bb82b70d5e063c21384210856287c5108a1d0b7a16944f881650466020c191813282c304a4028803312ee0adc26686af021206440ca8957030a25dc29d82230332109c50f85b90cbe16f44fd801b046e) (ReplayFast.packedGroup 6 0x113676d83b7035a16d42c38ee6876f0edc0098563076e06b422684a1168e259c52544a1835a259c36c444d876e06b40908a5312ce2aac53743b78ac60edc0d6864912ce2aac51243b78ac63b6c555896e835b06b43a48f23150606b20ffc5b71db506b60ff8013035907fe7eb8563035a048453581050166113414784a106be113c3bc87750e621d7c12a83b704b60f2c0ff8db4889b13b47d982d7089a2a447f4444d84ee059c0ff81ed151a36ea0d6c56303590d7e27682d706be295484041ad8242163c3bc89630aee11344db86d70e661afc0008a5b12de25dc5cd801104b6299c0d681ab03da2f5c0f38a1f040a104c3ae808c936f2904510496392c62aac77945778aee00345234577801a25ba226c44f09da15da090c12112b226dc22681211446289c4b3840513b52a162028a26936f26dc0908749144528d62db8fb49447158c2264a13a00a16d481e49fba00a16dc819444d889a26de090895980263f72226c9b7089a0004090810512b2288c4b389db938a003c71149c58b6a27ea4acc44d02421d263a4875180263ed23a4c5b70937004c7eb444d889a048424d8967000a164c3018750889b11344db812113b6119c548874912b227124edc0050b26180c0098fb092b31ccc2368fd68de30f1400b83db05c511364db82d7000a164c3018121089a259c3788a850ea11bc63a884670e921afc399800f14d237fa226c9b713b600142c98603020a0a0416b8121016604e400b844d0de22a144ac46f185ae004c2768a950f9e0e8400786f0889b004c4e28a95071611347f549db800a164c301812113b628d45094a8588ce41ac3998748946b126c0058d8e9427284c09049db80262a54005838b089a35a24e2c013146a3daa378c6f11c2636f44e489c493a70b1c85249b7824226dc05689d2936f26dc09049d380263d1a3e7c3cb03e21f3a4dbc0131d111ea613189d30e121ccc3d481b304a9112e0088df282433cac7768005150a164c3018a8b1e463cdc27684670242424422589b70b6e00444ed4a91889a0e2c54a4a8d87961f3a542ceed150a2a2e4b38a728c93259c3244a859d8e3c8c0568e5d0ac62a0e2db8efe950300246b6444d88ce2c7c226450d86a216041ac82df0a1929fe2768fd694fb16d47994a7b8b6a16dc78e4a79a1e21982500ca0100263c9a53bc2111c2527c614789f0889311243d4449b88ce126a1a9c28f06a529d6203838894e700446f54a719c26003c7764a6f801e3882536cec7015a39724c3c9870c9d29ae7a380ad1d11299e6ed80ad1ba1126e000849a8c7718ec3f24a5b9d8a02b472d4a539e8a02b47434a4d8016003c6884a4b801e3802523caab1db5161e00280010b0d29065558d34947b38340078ee68db325bc51e80ad0db128f60078dd2947739ec0568f3c946b39fc7d480ad1e7e2aac7dc4a2f801e37ca516c5a70f7128a60ba86c98d921f92513c469089528960088de08c93192405680111bb519260088dd08b0f101428183890b260d441b185790b0e09ac10d84b70c9217aa511c4051431288668f80ad1a5d287e72b80ad1d8528663a083888ccf199c32740c383a60e9c0618a190e79030e0e981ab01861cf250ec00f186128660cc85ae9427002c0098d60930b194c32789850711260e0098982940f1414500ce09001e3b8a282c0110a0927fe0098f1a93f7003c72349f19d8a0a2c7a249ed85ae3e0a4f1c3350bc228aa4edcef9082637824ecc5b707710d8616b90650dae06d41b049d78022379a4eac0111bb9274e234874893a30a44750476187be1d824e7c46f1d1d27366228348939710441ff82e2939312d42088388938f1d5c2c746d9801e37b205fc74904c61b6439980be938b0b8c000809d02a20f9c03149c384ce39a24dfc4b5081e0e224dbc5b30b1d257e4af8234936716d42b140bf817e038412a49a780263e924b3c0010b151d76013838486df0dbc24e838707120e2c1f5875c8de312b4378477b802638322c5c26b0b151d46009800f1c1d1d263bd87510e91158e23489670716158a4d0c55b02fd261e3298985866228aa2c5cb1d080e162a4c1cf0501623aea4becf05015e393a4bbce4d015a3ae24b7ce4b015a3ada4b3c46900ad2596019915301e9258e72980ad1d7d2576865803292b3004c7ea44718efe11c24abc4ed145a1136233844c92ab15640bf419f8382067a3c9c2d70f251ed623487b48f8f09941318e908f6b119c74847a984c606823c9c71b03d1018604e80608f170b5c0f4478785d61f423becf8b038a3d9a3b5c0e521011d8e199817e8ec30f9c17147598a962f3a3abc74f0ec2294c1b8474b8e9e1de43a4cb7b06e51d1e0a380d28e8b092412780648e830f1c1e185490a3e13fa39ec3a700611cbe13d830501a51c8e26a90a48e2f0bec13d47158586034a244c18709111c4e0a880d28e0f0f9c0a880668e0b16d436b46e3823e1b8a32dc3a100590d9632d83648e071c0c38289c5021629c2382c10d14e51c0e5038b69021229b2378c3a5070d1b8e17f81568dbf0f1c5c287568da32d9453580df13411b1e2a7817c8d831b0453780dd134d1b0e6f18de105ae376a360c0e901c62612342c0630612019233ec15101ad197e71482651c85195612080a88c3318646ec82631c5519360d0844988921c12310c3350d4907ee10081fb05c11866132826d1ba9))) (q (q (ReplayFast.packedGroup 6 0x2d04535827e97bb15f42b88197090a121c13f4bdb89da257c0a04bd98a4e2f3e29285c880ab065c02a4ba19cb23a141458e9e96bb1d1c13c4ae18b220a7414b83310c9d298e6b28d87051a35e252fc0a914c601f403f8a5e94c7298c03d8ae0965b08ec04c4add8dda17aa552c389172e152c1714a67824e0bfc16e4a4b947635346aa82671a4128ee51d8d7d04da349251dc26504c634a2513cd851aa209946bc4a1d8aa20dec21780348eb311743ac846083531a34314404f832e06a40e980c3009e26de1d3802e8f4726dc5ac87a311f126de4db8b5d03c61e8c44f49b7902a1e8c45b465b8742289c32d401788ba005c4db4487802e121a50dc0171741272e00b8a669377005c52546df802e1b7a4dcc01715491d8600b8a3a8b03005c5ec4579802e1d82286c0171395140e00b850283f7005c0fd4485802e121201cc017007107e600b81f88947005c5964455802e11521b4c017137500d600b803482d7005c0b54363802e0da21acc01721ed0b8e00b82e285c3005c170435187ae0dfa135c4070dc90656355831d1435064e01e8340802f064c00b819509462f3a0c8c7f5035e1fc20c7c03d15b9005e0c8850d17c600040ca818f06c60d4400b80890116103410e4017802e09ac0078c2c84d7005c2b18a1c832306444dc8017001e30f20c8cbdd002e003c1358c3c802f2f7c5f4835906a2064416e801683230ec45ee85790b0213ec0588bdb03222f7e5ef8c2297d309ac6374191831e064401d8124844308840b74bcf979e2fa40058c6497d300345e74be793de25cc05d89f4937300ec4dc444984c611225f2c3d706f51436286818f03220d641a88be305ba00fc092450d8af214320f3c5b703cd2f8e2bc83590b020d4416e84fb002d26e60c7819106b20d4405889b897bb15e42c0850117b92f7e008800f18c92f7600b8bdb86b20d4416e4bcf97f2004c5f94487890e122c1714bcb8a5e056a020c2c700812a9e26c8aa6975b2ea407f4bab89b211725d4c4d509b611725d3c24b01552d160c380dd05522d140784ba1899e149c1714b9f869a0d2c13c4b9d8a861aac11d85d1217d2e6e32986a2972b0b0c06480fe854b0a94129827096f7032c02044538992007c2ce845301312da62ac838896cb2d645aec0071026078c40a4b599036001a5abccb7002631ea5a5c30904052d261228202968f0c9414b4b3d848e080a59bc863000d2cd642f8006966721540034b2790ba001a592c24104352c8e02c85c68e9b1d343324b1f8876171258ac36d1529093e220824e95f72bec66d8c4f08de33ba57dcafb189211ac6704afb88ce11a462c4ac789be0e1a554c19b152129ae23d8a6a8e470af439146d185ae2d2c3c546c18d821b42552c51d0a9a0b8a54acf57205613b48144a91a1723cea53fcfdd14fe3d1a525c5f514952a367a0815f1dcd2a2e5428fc91f9a11ac73e4a85950a2e547404a8588de11a47ed4955811225540464a77855a1cfa537c0c902ad29b62ac807d02f91c9e39387e4849f093c0534a6b8c0a117a533c32d04860b8252dc4dd0cf129562e285c10616294e29386929497133c36f4a47885e10cc2e04a4180060f541e14a3b8a3a133c2a482e2944f10d41c24a238c460c1c13c49b7936e0df2510c43d0b81287e19482dc93b7054429849d98b5e16a412690d685330cbc14c496392c6194a4ebc28105ba0ca409349d59c02003c76d49cf800a000c0a38126938b0c1c34949b786fe115422f49b387c20dfa4bbc5f90bc525be16082c50b5d256e092854f02591dd67fb82131f4d1dae10682111fb11cb623389ce8dcf08341098fee835709dc0d54459863611621f8c53f07e1036e28a80da872b1ac41ca45878d5a256a036c41f00d913de1068dfc8707137c1c1449b828e049212cc29d1149044627b83c681cf161c24d80e705ae1d42075c51f0b91039e27680e702221b9c396877504b203ac22740e781ce1daa3aec0030b25161e22280130b0e04143ae496782be216a0d1c2d70345258e15c82968f53002c6b647798aa2195a3afc0111c711d7601e84070e8229d23a4cf77002237fa2c5c03d0b151cce2fc85a88e5716dc555463983da172212ac6290c46096c32c82550e5618e2398c4cf0ca51b662768ffe8ac711142b14577801635722b1c0bf0aee158c8088967017e003c71745638aee02fc4d38577017e16dc1dc85b70ac6004c51d46bb94fa3bfa324c0111c2915de05f8f0c894310fc1d7435f8bf216b205fc35f002602fc795435f817e3f720d6c2d70b6a2d22090c5b30b6e400205fc121017e06b400987a91d960d7c4d98ed286bf289c20989d4824302fc00980bf024229b41af84a10aee0d84779896714490d862da83608aef3c744b389d6894315dc791435f851a29b41af8efe824302fc0908efd14b60d8425085b71e41161e0078e12889b00c401681eb8496076205fc1ad03d6113423480bf1eed11367da81eb14d61134147835f001e3f5c4b38e12889b04847f641ffa0c616d483941eb83fe07ac77385630b6a3b6a0ffc1eb150a07ac77081ff0ac507ae226857712de3b9c76d85b505ae412c4b3904f14ee07aa2bbc001080a0f1c1e184e507921aea226cee112de276476d43b78b6a2aa20d6c44d002606b41db8967089a161c4e28a4a889b11340d683b712ce2894250c9670b6a275c0008c7d0a05) (ReplayFast.packedGroup 6 0x11408487f7164e2b6412a807d03e20f1c54840eb8a0e1c1c3ee82f701d6182c34587d9000600140bf861f0a3e1e540968061067a1ab412d81970fd23ed46618ff31f060b4c0f982a683d7000c002812d10a2250447e810b0679015638387dd05ee1ab40308003000a05fc30f851f0f2a04b42c886870d060a540758623058a182c02a8507032e1a2c3e687d90fb60cf40f588f5107a011408487f7164e09540f883db15210956001900509da29b41e38ffe83d716443118197062e1fa47da8cc31fe63e0c80281f304aa1e8442481bd0b86011444188030b4607aa12ac3170b2214e40858697108a0a3422382548fd3065c0f882d71f210cf60cb833c8fbb0184001800502fe187c28f8795025a1c1c3418197109e23ec49f810b067b3d340f88f3a80c305fc30f851f0f2a1a0c030884f11f60cf449f406182fe187c28f8795052a1f7403088f1124e0cf6085833c8fbb000c002817f0c3e147c3ca812d0af615c441e85790fd11b6636c9004867b000c002817f0c3e147c3ca812d0af615c42bc8dae80c31c1c17b8003000a05fc30f851f0f2a04b42c88683052a03ac31182c50c1601542bd85710a0e065c19e87d70de6050c0a280b5017209e41a587dd11ea209c083810310ce060403087e988e23702030c00300c11f760028003021606645ac47078c3e147c0bf80550e0d1e5600280030f291c1e00280030e0e224c3cac2fb13ad1c1e44e8835000a000c167810b025a193624c8f4688e3372c16b8dae854f1e840de82870c9905fe341805502fd03ae341805501d605fe29685c881d70a544d980eb08e2065c14a827f000a034c161827b05f60b941ab834b0d0601542bd85710b22000c30f86870a3e24fc096889d124e23d42bc86ad016a15c428382a71006011406786f30fae1a2c383810702fe219a383cdab08ce36b2153c189016a15f42b885070156008c14b817f11062384433823106220a9c08386f186921bcc0a0461f80aa1a0c2e440eb88e21a0c02a80eb109111c60cb829504fe001406982c304f60bec1a5868300aa15f42bd85710b22000c272845f0a6204b438386f107c22a4454a861f106a211441e84710f29187e2c88295000a139422f8197058609ec17d86830afa15ec00185710de22a4402a827f0e0e0d2c05a87670efe224c30f87959ec6119c7a581f11b591dfe085871308ce3d723b3c92d11e2257c08c471591f623e430688f08e27042c7b1461f800a000c084810b0c3d1a0e14a8005032e0c1c297868d04fe1c5413d4473908a0db44204471821a05fc41844298052435a181c89900962442113c045008e225202ac2270d1a0152113c303052a00140cb827f215e0d7416187130405015618182950b22065c31182c504f211cc272805513b612da02ac3030af615c40cb80550af2080a02ac29500aa065c18185910c460b1413c80b508e616f411384290ae215ec2bc4429848a08f412381890c16141c2c3892d128a202444486b1085a11c449b84290702242c01785ad003e166c6834429917220244a280030bce248404680730baa365a113c5bd0a5a11cc272860b060615ec2b881970af20f841ed90b7167a080c113823d085111ce34184730a5a147c4244473832e0c0c2c882950c460b1413c80b50c160154283800500060dfc25b815100c6034c42288410b821e54239883e8d07065c1818591052a188c1628279016a182c02a8507000a000c09880d30d0624fc496851f21be246425b80630b821e54485847389860db409584730efe1d9a3cac57d0af600942d083ae896f065c25b46838b0e015618185710a0e065c02190b7167a080c1a7822706ba08f4124827b0c161a342e0852d0a3e0f841ed842900aa24ec49f880311660be4216868b0faa2e4c2f985cb0ba61a944a040558606010c85b8197167a080c1a78227047a09241ae827b0c161a342e0852d0a3e0f841ed842900aa001405a80030d06025444488b902c2239c0d7879505ba04b2238c535088e12ec23887888f2b1644002868714fd1a0e002857100060414085810905b6187e0bf8b26885315f42bd85711092213c41987e9106e212c21686830faa1b145c985f308521e542e585d5107e165442183af082e00540358098852b065c2928527052a010c5ec8303096f17041248202852b14745a085290a4e149400185f50af615c40cb82950b92182c246861f171e0c0c1a682a305820b0c15c87dd1092213c406884d10761a0c3e990cb067618b431984b7108d2f7600a80f48fbb182c28382ed17ba252435782dd11ce222449f81890a0e00140018197025a23ec3ee8a9114fe0bac1888143037642a25eec60b0ae2141c17c868b0fa61f5c86586f30286041416d87dd11c224f419d862d0c621a8c4a047dd820a042c53f88d5036621da176c0050006209c41682f90d161f5c3798143020a042c16d8b58852b065c13f80cd016a14745a08bdd0a52149c29280030bea172418190af0fba0d3415182c505720bb45f48be3052a20b25f5c2dd16b12fa614a894897c7141c2668295111224fc0028003032e0b7409688fb152229fc17581bf22810a564af829485db141c427880d1066213441d8be90fa61a241768be297d313342be857b0ae2432c66880f701e6005401080e3107e211c1d784b70b2a18b43314be385ba20f25efc5df04392d062c88005032e)) (q (ReplayFast.packedGroup 6 0x149408cc3290b9103ae002800313ad006607c851d003201540028003025a0464439883310ee220c0858f5304c6099407541198a4a17240de81bb0a3a01542838199027a234441c88bf05f207841688118827b0664292851d037606f409e81c1000600140968571052a23ec41e88f511da0bcc10582651ea620f4002800302122c9c0c082a70362229a153c8ed107a000c100807b00c61fdc02385c10bf2371a105c1890d5a15f4283800500061a2c2c380950fb2010c02381090f421fdc593820b0b8e01ec45342958006001428e812d0a0e0b9c08c826505ae3d8c2468e668233000c002812d03fe0464356868919aa2eda0f0c6ad0312078208cc84f127e06240858119190242a20ccc5250a3a06ec0de813d0006001409680550332234442788fb127e098c144c10b1ea506660de81bb0006001428e812d0a4a015428386ad0332062417c8289117e232c08582351ea61f6416887a085131ab40e081bd0376098c136868b0f9a1f543ec876d17261e8410581ff11ea23b44538201010608f42e5806b0be223dc5ef88ef0a6e095e20d83b307e507fe16a8f528333000c002851d025a17d402a88391092098c13690111ea6408c276847b202904f602a8507061e0d2c25b8043027a066435681ff10720bcc131826d19aa2edc34541ff8d5a062417c81e1a1ba15b411a41998006001409680550a0e234442788fb127e0bc41318189021632048548142827b000c002812d00aa0664468884f11f624fc178810b192204f20ccc003000a04b402a85070d5a1ebc41c883d05e61a243ec87a119aa0b5c64640f980320154283800501ae03e40cc81e1125a211443f88c7037606f40e0819b04ca3a6c44c81ff0ece249c28f85c10bf209565eb8e9c83ff062417c86ad05fa07cc08281410de60d2418782dc83e71e9416d88dd064e06bc45741e18332015400280d71d46066407c80550b2218a400c857b0a0e0994468883910e60be430688cf036622f40f08b510c8a232431688d3097614fc13280130e5207c425381450dea1e120ccc0f900aa001406b826d11a2066441c40f98032015407c81f310e620cc05e887e83e7015400280d7037606f40e081f303fe234405e892c83ff062402a857b0a0e1ab417c868b0faa1f645c987a1061e082c12a81ff04c60a2446388bd01720acc40b41ff8b2218a480c81ff043a08045614255914602f44574201847a08720ffc5cb0bf217c446680bd125107ce0e081bf037a06ec02a800501ae16443148839109e21140cd82f304c628ec35680c7106a333c80c87d916b61e84805830f041611a441b9013047a087434385f90b8103e602a800501ae006402a85910c52004c72c40eb832e222441980eb0b0e041416b804303e221dc43782fd05b60d3c101401980aa00644398889106603e443f80bd0c26095a07cc055003221cc44482f3106615f42b88507000617d4292851d10f6220c07c868b0fae1bcc0f982631f823ee4242847b1f6e3eec1e584ed028507ce2838055003221cc44482f301f21a2c3eb86f30a3a220c41980eb04aa04640ff8e7a81f314742928005000609b40f4826501f23cf40f982008033015400c82a704da234441c83730a3a0a54465810502160b4a1b9c0b500aa0666463860d0172233c0cc8816852b001400185250a3a172414a833d8a3a0ca6002800305fa275a153c019000a000c15383290a4a147419e82631e7a04b409385c905fa287a19ec0550a0e001400188d110720be434587d70de6050c02181f1111e12dc17e8294865302d402a8591000a18a47a18fc104c6231c194868707c22a2a194c0550b2218a41bf853109e22a2a153c01900aa0414153826305ae0b4e14088be854f02d402a859100063f04314862508f617d428e8fbb1f7213b442488cb016e0664413401980aa00640f4825704aa3f042468e7a84af1644002862901ae3a1212ac2d703d2000c23185f50a4a17240f681ff1d0a39fc23d85b71d021e2c276908c83ff147400185f503d215f42b8848d090e11f47e68fdb1faa13b4424893f0f9e161a0f4c055000a09542e481eb1cf6035c73d80550afa15c428380030bea14747dc848708fa16dc7db8fbb12ae13b41e58849127e232c17881e883d7015416b826503fe22fc02181ea80330014001801901f2080412a84b705fa095c28e8295825a3d1a12bc60b00aa001406b837f0a62398473d8e7d09e2099454288c684ab182c02a8591000a149434383e101ae2a2c73d8265118d080602a820103e2223c4508613179e2262100c055000a366c2e4852501ad03e602180550af615c400280030af2019c2e08201049207fc79e8e7b0776034428e8127025a0ca417080f90aee3b720ffc0550a0e0994468883905f207a64af8144803315ec2b8800303fe15e403381ed040200643a285c0803301542c88005000600647428e610c5217d428e8e7f025a16dc35e401980aa15f42b880050006034406b848d090e118c2fa851d1f9a3d0c7ea8127025a16dc19482cf03d20b8438d80f90e9e35a400c837283ff01542c88005000609547428e610c52149428e81fe84ab0154002800301ae1234292851d1e8607fe2e481f3825a07ae17e84b682ff07fc12b40eb9112025441940618b6e41b202ac17f0c3e147c383879500c201540f58003000a04b42c88687032e0cf407588f5107a) (ReplayFast.packedGroup 6 0x5e02a8093118e164400280f9002e3fec2378e9281f3015404988c71366033e3968ff508d63a32049c0550a4a149c294851d0232232c41c8005000622fc096810b1e99009e3da8ff8803301542838591000a000c0cb8019026214a429685230a5e18a41bf845f078a17042e4824903da2d2c021815100b2053c01388c71196024c06780f908d23a9c2768e6481f3409c2768f54819f404c8188f5b0b6e1b42049c0190a5a015428381310a52148c29785910c5217240f681970b8209245a5804302a201640a7802711861fcc213837f000a117c4638a8b11a215ec30688cf050621cc0dd81bf0382026c367876502560f4c460846708de1684754402780060f142c8800508be0dfc013826d04ca3a6474a8e971cc613b42338926804f000c1e28591000a117c04980cf004e404c1318eaa804f13b401340cf9cca098c7a840939d4e098c8064027927e249c489880305e61a2c21387d50ed20f441e985b708d23a7c732878b05ae1c6c374810e8033009c07c801900aa16440cb80cf0a4a14742e085c9049a0ca404986250592168c0ec409380aa024c01380f9019e149400c85c903da147446580030bea06e400288bf025a042c3898f591ea616dc380819c819f009c07c80550126234400c857b0b22065c31489b3118e040c1228101040605a41a5835503b2033c2e088c3050616942fc88cf11820874306836d11463f34107902c819f01542c880050d0e147c1ed80ce8203015446385910c5223442bd8571008615e42e0810105060602081c0550126231c2c8802701f218a446880190af6170c4478103050607c40c0c817119e02e4306858682d3065c1228180820701540498019000a035c0b488c10af60b1c08180230fe610ac00a88c70b22009c07c862911a20be428385c3111e0a0c0f881ef119e026c3068aa30d9d06660cb818185fa080a067c8cb000a000c45f812d0efe2a52049c02701f201542c880930b8214943148181019d0406163800300ce018c122802321ad033e02a80050b82149406b81988127009c07c801900aa16440018197049a024c0de82c70852435c0ec890b004616542d188091292189421584c9019e098c13680bd125a149448c8063008e3722067c2b110120bc428381e10cca1ef484d8101019e24642de88a083c31abc40482f10a0e000c1328611125a17d4292851d1232018c49f80471b3a370c4d8847d09d237120dec02701f2024c00c824d05e201542838005032e034441682af016e06f486b81d9002a16542d18949099a1cd407b91410bf245440f887c5114219942de81eb04aa07a20dec027012603e441680b7055e001402a80d1003216441aa82bb0592239c4a48625099a06f474f8e8505160a348b191530cc106f626680b7055e0bc4283819704ca184473d892d0a4a17240f684b717ae010c74e91410bf200540ed40938032093401380f900aa16440028197012616540ec834d06aa0b24163862501a207840ff860f0c2624ac29285c9037a2fa20ffc1970b0e025474f804303e2041416b820305b6224a0f0c50704da02dc05e88230a4a14742e482ed037b010c25b40938032093401380f900aa164400281970126076416482c70c4a0344063c0c704c609b480c40c79d5e099474d40938d5a0064126802705e203e402a85070b22168c2d28625018e242404982350fa61f543eb8cd10ed21bcc0de89170a4a24ac2de80bd113e07c40a241bd8de60bc40c4857d0a0e108c3c881bd07a2050c09584eb1256147449e41bd8086011c4038ba7002a008c41582af150d024e01382f1003206e42be85070ad212f426184cb126a24ac41587610a4a0b1c49e891721ae00540118807046a011c3ea87d70d8a1da4379809b07a2050c11985b70216024a063c2f10a0e000c3cf860f037a1f5c26484cd098a1bcc40e8903058e149486b88ff0046018c3fc80470202098c6e44027803201542838839004e07fc42780c70b2a168c2d2884d107e13240de40c78032009c0ff80c70a4a015441c884f05e6078412685070b220014001819703b2076c1a682a305760b2416380150b9220ec426862501a2203425b86890c1e1334031809d0fa6086c30c90cb19a220dc37b80f5041a0a3c7e040c7909e093402a88390af6141c2c881970c52211414180c7109a1f4c15884c519a206f42ca81d903b60b1c00a880d017603da0ffc019004e078400280030a4214ac2dd8067106a07c4075812d08e220f20f0c24d00aa20e4283819706aa07642ca85a30b4a213441f84c9037a1a4442741bd85621e7c307874c804f015441c80190af615c42c880050006065c013884f0b82170c292851f0af2091431488450406184c17e812d107a3d8c16b9022804f0064293852b06fe211402a800501ae14844248003078a164422f8839032e1a4434685c501d62a2c122812d04062a540318473107e009c0068a4a803301542c880050006006429085270a56117c1e280d706fe03e441c884510662104424819b055a20d418580eb025a20f453f82e7037607040de85bb10961ac40f08b930bd21a3457d41e1884a17da0dec2d103fd03e607c8055000a149c06b868d0302066675182651d650606131826d204503e6293852b06fe015400280030a420f142c8845f118e232c07c812d117e2a54346877e81f3148418080ea8033006407c813d8a3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc28c8145188a426c03b404d8ce60b2c1648031005610fc33a82bf058a09bc00280d5002e0b8c0d485910c520054305819705460d541ae834d06ce080c0ad8b1d082208d41c4804700f6152416d80db04aa0134463889910fe03ac4934255906a20e4419884901d7066c075404d802a145414a804d102e1c0c26380b90e69013614a8031071600ac0488015000a000c0a582a704aa0a2402688911666204c06e8e52854f1454408887710a6220c263810d0e690a260a58197033639247398e6d01ce397a06dc37f01b62a54470889d1196244c47a8927109208c40cd804b0296159a137c031005610fc1ae826f06ce0e7400b858b07d109be2c886290056005430582a306aa0d34021805d00b6027487485b905ba09bc43f881110e621bc41982ef0fa109be1448255106e20ec41a88391096203441e822f0336052c13742558a2a0a543e88254852b0bac17a82f115c90a2645788dd118e22644948823108a23c411780b7033609be358818b04dd095640b88130296066c4c440db90fe204406d8832846b0e242aa82350eba023a11ac6150c7e296a105c2d10a8e0b5c0b886c90d2d081e30882b10cc107fe0cb80c904f107ce0f985510026067c1c341f38026067c1c241bd800a000c140832714cd068e1c485490aaa154c0f98205043e178c121821b064e3ce40028003025e40940de828b03463d920f9c3890aa606f42f581ff1c5a39141c2820f03e507fe1c485530bd606f410688ad07de407c1c281f3833e0a740f7c28b114907b61d9877683d7164400284d709a211720f4c017070e0e142a881e187fa0b8a0decfb500263bf20ddc437070906a62c8800508ba152422f41a58b22001425783890a9611820cfcefd0b6e069477581971dae005c0018011001a37a46a0850d07420e9c1c482e31e5a15540458797013a41c40cf8da4834b3bac1d2800d1a8106760cb8015003a006c46088730b4e076a0c0c1970b4a076a0a9c20d041e04ea0a7c197002a06fc0ed8872829702f405d880c827b2524496861111a104ae2c8819704fe0b0c5114119800a000c47a8109164d040621b84390b51024e44288870b2e21e202ac24521ad011e002800302f2023c092832700330c0416e4017808e149429380170126172200bc005008e147402a8a6b08fa005c00c81971f2239e41338fa281f323f42ec88a68127011c294833c80ab000c02385f50a52147400c8005025a04ac0a888f4808f006402a8591000a000c0cb80470a561484297837f078a117c06b810102d2249c0498899061603ae0028003032e03aa049c0470a56065c00c837f00aa001429780d70b22148422f810102d22444422800303da012c0338152808f065c02a85910c5200640238b431ee5011e08c80f90126011c1f385308127015400280f901ae065c00c81190b2218a402383e302d2024c4788151002e065c00c811900aa001407c80d70b2218a402383e302d224b41798507108a010c08286fe8127000c08c804701f2147c0338055000a035c09e81970032164431483e302d2005c496860f125621140c482f30d5a010c049857b0a0e0bf42e0828310fe0ab40f9810502860b74379830f064e0d2410388ae827b005c00c819713863d9a08cc01700321644002845f09e20a040a888fb0c2623c2023c055000a03e406b814b0b2218a400b80190af6065c08c851f21be05a4496884512220c0c35682f30c1e062402384b70b8224ac3ff834b06aa0bf414181a50d0223c443f80150b2a17e41568201115e0c4c1158b7e8233024c02a800501f2035c2c88629002e006428381970a620f2408c813d125a211417983db07c2053c7398bdb1ce1053e00b8019032e099c7c48f871f0a16dc1b7413d8032065c0ce4119927e184c49340f98b22015431480170032065c296837f02323e147ca826701f239ba08cc591000a148c22f852d06fe01543148019032e04f408c81691222249c1e5814f02a7052c6d9414f8006148c29683c50032065c0a78a908297005c00c81971b32099c6d841198a5a03e608c815301f104f600185230a5a0f142c880550c52005c00c81971f0e3e5c13385c10b9239c412481191695024e2c880550c52005c00c8005032e3de47c082671cd6046406b81530a5a03e200bc13d0126005a09ec01900aa16440028003032e14ac29085270a5e0dfc1e288cb08be231c06b81690d1e03ae54880eb0259024e00c80550b2200140018197012618a4463813d0a5a148c1bf83c51196117c0b4814b152104f6049813d00aa001406b88c70b2218a400c81970502060422f8531033b0f840b441818032065c86f84f102d104f602a80050126035c46385910c5200640cb88bf027a437c0b484f102a105a65ea8f931f3611bc7394151832e3e444f68f3a827b015445f8839003200140018197119604b40858f3a8127006402a80050006065c28e8529027a22fc049812d05ae3cea09ec529027904ae0028003032e04b4548411980aa001433e410f8bb628aa081c0111c49024e45f8839000a000c465812d0511006600c80170126040c246900904ca3fca081c019002e040c1318e92820700647f940938032005c04981010f8e3fc41368e8a820301542c881a8812701540028100802f01540028093002e040606b815102a614b429780f9896e172200bc0550126164400b81a92011) (ReplayFast.packedGroup 6 0xf7c06883af05a609c600f881c808b0b2c11980db10421f9c2108065103e0b1402686730cea16440228629215a0e12022c2c9059608cc40882c5102e066c06d88210fce1084032881f057e2064026866b0ce619d400283550c360354411804504e20b4e17682ae84e3007c40e843704e1059673481c51ce9011600b819702b620340a580451b31019616587e7059220441628817057e206402686730c16005c0028003032e0a8c1aa835d069a0f24169861b01aa208c0b282f9102601940cd815b0296366217cc0050006065c2dd882905ba2d64129831105ce0abc1ca81c90ef90b4e3f38237031a065c151835506ba20b435682f30a2e0b4c409820300861a2c3ea87d90d8a1e8404b831900d643a440a42d3879218e2119c0db009a19cc33a860b032e0b2416282cb05460d541ae838505a621cc43e87ed08420c0c101886f05de08cc194887b00920cf430d82f8867b21cc00b800501aa21fc0ad84c7017614444198c0d13610ca600b843705c60ebc1bb838910fe11542aa8553098e220c429888b0a121222181c2c905a621f406d87ed08420e1402686730cea0ca4181887a8653010c16487ed058a21cc15f88750316013433986750c16000c1518355069a0f2403282f90c3616ec43f82dd110a131c28888770d6208ec19442f9879217041b3888885a70b4c1c280db009a19cc33a860b00060b1415f82a306aa0d741a6801b0fea1fcc3fe82f900860c0c3fd806508360cf430d88090b820d9e1798517087a1a2c1d787d506d61da41e9433d8fe6062c2c886290ffe16ec263851105ba20143fb86b104720ca618886ca860710dc53042f98fe6065c10187ef03361df412982dd0fed0b4e1c280db009a19ac3398675000a0b14165807701aa120c24783af0aea2e945cb41ed91c2232c12988f480ef013433586730cea0b2416282bf05460d541a680770c3607b443a887310fe0bb405d8d2483db065c15781ed05da0c0c46e80bb1a4e070469041ed855e005c45e87f3118a0be44638421046e35ac69184c7051e02e407a88390dc2056c3628be080ef164431481ed08fe01dc21b8a2083db118c00b800309260ddc1e182d310ea21cc43e887b05da35bc6bb8d750b6e07b2176c19706060a341768d568607065c6a482631a450b4e00b8493055e005c002800307120e5c3b082e30aaa0b7409782d31a86235406e885c855f065c15742fd803a1fb217cc197117a21cc531828d0382355a176c263051a34aa16ac1c11a450abe1578d4c85a735b416882ad03823512168c2d71ae50ace00d80210ff1036e02686730cea001416282cb01b6035424784a107090abe6ae81c11af10ab60cb8d58854f069417142a590e2066c44640db809a19cc33a835d01b610ec13880aa852b0a2c1468e5a851321d401088d684e329841c240db81b60e1211ac87501c622020f2c1e511be037443241e581be038c42d416d817602dc42240db809a19cc33a860b002e001400182c5057e0b2c1aa835d069a10fc17180ab01520ebc021806b07120dac1bf85490aaa186c04782dd043a04bc2e5815701b608d40f28827101e05b45ac4235919621640b688be83cb0bcc0f2876f046a1a2c3ea87d70ed21bcc8b088411086106c1e942358aca145c1fa890e83cb0bcc2b6909b0d16458428b884081b7239c468882d127e21ac47d884f0a1e0c6c06e82eb020e02dc5aa404d8cea0b2416282bf0596013430d80db03c9059600b81970086080c0ad881300962032075c07f21d1036e00b8031005610fc1718015000a0d541ae834d034a16c406d8493016a0344098823510e2229440a88b90d5a0bcc13883890ab210440b2885701d60c6c1188b4484e3000c2a88555011e029c12acb2300b6172211ac131034a001400182350aa215242aa83c7011e0b740538b23025e09bc13881af04a909c67da8a7f113a078c47a426f832e09ba11ac131034a065c1c4854b0ab2155c208816508062c8c02d83bd05ba08d4137c875039a2aa44704235846a09564418853023621da11ac1af14fe250441380511261079600b8031005610fc1718015117a205c43980db114606bc0f283891192155c02888d283cb228c2a885530bd6231446985d91fcd036e0cb835506ba43a404e858b040625342e44077802e0b8c0d28492809b19d400b82cb059200c4015843f05c60054335860b000a0b1415f82a306aa0d340d480d504de0dfc026809d21d201dc12a823501b622f44518873107206bc02c8fb51f6e223c0f281e320cd036e015801504e2206406d887484e309c413980bb1d4a0a3474a4273902206bc40a4271832e3da473e82631f6d0956021860b000a000c28a82dd04aa02f417881450fa21bbc40c8b590e6e0a9212ac8170f0e22fa11ac02b0c1608d445e88a310e620e40d780591f6a223c0f182dd117d08d60158015046a21d440888711066062c26380bb0632016407b886f0dba4544177822921760d241388c45051a317211ac19701b620644068815035e0164409819b1cd211a47b640db832e062c26380bb01ee1b748a890bb01b60bbc07581cd035e39ec12e8e6881b709cc0cd80eb0456036c0e6c89100b220ea075c88d00b220da06dc1af0632273203bc043000a03540158015032e2374463887f10462444457818b045606bc18c8077108a016444c819b05de32540e6407785e2)) (q (ReplayFast.packedGroup 6 0xb2c151835d069a08d451382af052607040e18bf71aaa352c1308377065217ec2f143778b9608741078815114a0a2c0ca8cd101e10a4e6b482651a9108d63558045032e01dc15f82cb05460d741a68595023608741948235115a236c4108319045606bc0c58d5d1ad209843d642358bb217442ff88b4823717f42f14077808a005c0cb82c9058a0afc165835d069a21cc149811b079a19e403b887d046a15d41bb8b4f09460874353887111161764194cd53077a35ea11ac2c900ee21f408d8045079a19e414982cb1022062c1628873057e21d400b8003032e0a8c1ae82e30a660ca42d088850d62107c1d78881046a130402680f50c6a1b6c668888b22861e242a6855b078e220c42983d309ce0c6c0b843af910a21f44088875032e154c2aa888b0bc6214c2e880dd1e0e3b9c146804c865314cc4088875032e00c443c8a4b0652132c05a85530aaa03dc4458853072a1b6c18e80dd179a450c035817480ef0f3408d82c5059221cc02282bf05960ebc03b43cd85260b141648873008a0afc16584d309ba00c419443af8b0610c421985ad0cf1046e14982c5059221cc1658811008a065c15f82a306aa0d74337811b00ee10d42188433085e106401587ed10f222142e28a4b099608ec10180b50086455a08dc66f058a0b2443982bf10ea005c002800305960d541a683af079a00c421f82e307be15342ad82dd1106214c43b812f02350f7e3378017075e0b2c16483cd006210fc17182bf0b2212d432b43d39e3e3b3c1328f02879b0ebc3378293058a0b244398045002e0afc1658329079a0f4625a82e2879b10fc1c243bd84ca362a1d7c2c90cde0a4c1628873008a005c15f82cb06ba0d3401583290c860ebc1ca855505c60eee21e8384872b1fb4015887d102221d40018853011603741b9c0711a150ca64088197046a0bf66988d3704ca34fa149c2c9059620440c582c510e60afc43a804505460d541ae834d06e60ca417e862d072a10fc21e87ed110a08ec35883af0c8608d416e887704a60c441738292875f22143f6887d0006065c44585e30ba20874438808d00e6197c6fe439590220ca41c242fd85920b2c408837306ce011433c839f0b5a21e422082fc86ef165443e8575083220440c58875032e0d3444082350a7a1304026863511161a9c2e585fd0bce22141da90e90d6210fc21b806b0fda21ec11d8b2b0f4e1ec43b683cf0f220fcc1e6809686e70d9c16282c910e60b2c15f804500ee0e241b3804506e619e416482cb057e0b14439807710fa005c1718533102221d41ae834d0aaa154c429888b01ba0c6c1bb88790b4222142f185d11e623c1c1468ee686ef214c00a8003071600742d687ed08ae01ac0478175043a1bf42e587e30cb90dce16582bf05920114162887306ce01dc00b82e306df12d41c44077802e0b8c2c883590ef201da1b3c4d30ad501de4088875002e065c17183590ab2154444581e51102019631a804d9e163b5c1328f34808b005c16482bf05960d541a686750cd6011403b806510ea2044026832905c615642a8885303ca220431a8efd1e16082c16e8876865310d421882f98fda036e00e8878809b0b241658065102201dc022804d0cd619d400b82bf05f20b8c20c843501b610c4265887885f3204443a85590aa2079444086351a81036e03282c90fda0b1443982cb102201140cb82a306aa0d74219842f110a08ec2e282030b82010c30d9157017621fa032c077008a013433586730cea0b1415f82cb05460d7406d82f9083210d4218843300ca0acc19482ec867b0acc15781970fea235c47182370996166c6a8819b04c622448ab804304050ca615781970606235c471859b06b6098c6a84303851e0a2c6b542f9802e0b8c2ac855105f22064407882501d20b4a17cc01705c615442ac81e505a60bb400d87f5082202a2176c19705da34ea169c19705a6298c176cd31038234ca169c1970466053c764818583923b920a7c1bf05d9036e00b8197117a205c06d82e30ab2154436088c90c6a3bac76b814f1a81036e21a843108660acc46080db119901de022804d0cd619d416482bf05960d3403b8185002e0b8c1ac882f11d21564436835d069a103c208821d015222ec40581af00de006c6884185869a0afc16486750ce619ac026804500ee15d421a84310866019415981e90d4e24344a388e901b7166c5314065808a10bc21a84190596019440f4077802e222c1ac855707fa1a9a022c66b05920d34022853300ee21f42a186a3111501de02285330cd60b141a68077118a150c35188d280ef0d3416582bf058a0b24339866b009a011406d8675002e14cc1718355030a0b4c2a1807685a70abc00288db04a60b4c47780d105b6047c08a891b0a76218203bc673009a0afc164866b008a19d400b853305c60d3415182cb01b6061415785610abe000c0cb835506ba14dc1c2843f086e0c0c03b83c3046e02d48ab80f700861b8410186c5013201ac1f6807321d20a946a74185832e008400d823305f2150c29b8303087e0a24486890504a6061447543038fea202c4018253030a1fda17cc901087e1ff2176c1c5051a3e82119c77d037e07247de40db8a6620842a186a3105d0116026866b0ce619d4002819705920b1415f82cb06aa0d7406d82331032205c40887e710421084032881f008a204c101805f07ca) (ReplayFast.packedGroup 6 0x3dc40c8c2651f7d01b616582bf1032062c46d82c5117a034400f81c300ee011400b819705920a8c1aa835d069a0644015803109ba296c17181cf11c6074410e88a500da07041da85d509ee3dfa1dac35d069a074410e859100060f8c047855b0cad074634e85e2839f18b446d819705460d541ae86010b961a742f588e921d201ec355809d10b6080c1918891039b4284177823121790646068801f00ee004c17640d1803e070c03b8045000a065c16482c5057e0b2c151835d0b2a19b40c881cf076a168401880ab04de206445e88d71496132c05a80d101ee04c437081cd0e22066c11881d0876b073c33b866d003e01141da83bf04df09bc59f8d40877f0d740e1819105960afc162804500ee007c33b866d076a02a4055801705c616541518355103222f446d88e300da01ec1f343b5874e0ed2036c197117a238c452823900da1ec43d986f30ea607440cd88910406017402181cd11b20bc405b85190289073e2ca801f00ee01140cb82c9058a0afc16582a306ba0d341f688bd11b60a4c01885a111c608e420f81cf0e1e1eac1df806d0b96087445243ed8cda007c16482cb0e7a0dca1efc8ad123a174c49143cd800a000c5b24051802e001424880d51516208c49788af00a224921b9c3291ab90646336801f008a065c16482c5057e0b2c01581911aba0a4c45e8329860634ca0c8c1c3002e19dc17180030322022c16dc555071109be18182911afd064603b82bf21d2064415f807721d209cc16582c9033a00ac0e180170cee0b8c2ca801f008a065c16282a306aa0d74210826f0b420b6c45e88a500e6346c68782651a250b6e11b819707be06bc52588a9016a132c07b91570dc2010c3888203054a0742137c2730bce09bc45a81af11c509ce46d81af115909be0cb826f117a22942ea832884df065c1ef81af0652174445d85530ab607941b98856833b09cc40c401f838601dc022801705920afc165826f05c6067416d881910421f9c00f881d055a168441483ed21d209cc1e643ed80060d741a6808d011608742ad85e2879b43a42f383cd0baa01cc70642db8386005c13782e3033a01dc02282bf0596006c15987f50ffa0ab42d088050712154c2aa83e30bc6202c3f590e90ba203741e681af1dcd0ab61b7867884df134c1c4414f832e08cc40c8823029e2a2a0cec35d03860054054819d00ee0014001819705920afc16582a306aa0d34156826f1032208420f8411011e203c10e81870b962fac11c825306220b9c1198595213109be1ae81c3002a02a415685ed07c601dc11c80ab033a011400b8591000a000c0cb82c9057e0a8c1aa834d03160f9c2ad81790a9e01ec16d83c708c21a4c1e9826f07da246c49888b3128217541f843ed94fe06fc548426f808623a445288e704de0c8405b87ae87cf17b41f1807704721ac42b9853300d6010c02280170b22001400182c9057e0a8c1aa835d069a023c10e85cb0bc6153434e869305ba0f1c2308679025e16541e983e711b6237c42d88e104de107c260896c87cf062c3588005000611644308b27083e0c4484c43d385ce0bcc47d42ad8ae60d740e18015015201ac0ce8077008a0014001819705920afc1658355069a0f9c33c8233055a18b41e9842700420a2448382530c020fb447585eb0b96243416d807b063a428408284251669109e035800500060d541ae834d103220a4129860107da2d642e5882f08220b6c18e90a1101e0414212c7e30dfa2ce2208c591000a000c2aa81790a9e01ec1e38461104e09cc53f43e786ba070c00a80a907ce16841c243ed80060d741a6855b011e177410e43e787c60e220cec015038601dc0228017058a0afc165835d102e067401087f3118202a426e82e3055a16541f385a111990f9e29988c5102e22f41ae834d0bda08e420f83e31192038c1f388a30bce06bc2ea8ee687cf01ac10e807b0b9621641df831b228a05d21f1c00306ba0d342a985550bc6087404742ad89ba272433c41c380ee0b1416581c3055a205c0ce80210fe610fc46041c3870a0b2c16282c906ee070c40b82bf117a160c20c8077008a0d741a6843f087a1fcc466823707be08741de85e30b2a19e432188c901c60bb21efc7f3118a000c451808d035e01cc68843bd86ba0d34874821d00d6172c2404377805610fc01842ad855a0ef45a7843f05960afc164807706ee0014001819706aa0d34119825305ba1fdc00d8b58877b0ab416582bf059201dc1bb819706aa0d341ef823304a60ef21efc5fd0b590ef61de802105ba23aa1dec00500062faa156c2cb057e0b2403b8377008a065c1ae834d043a0ab45a6823304a60ebc1de83d307be205440e85d5003e20a422087e687bf008415988a90882175448343d39042008448043bd9f6a065c1d785b50466000c21f808d077a0f3640a801b0fe10ef61088df520de383a1d7cfdf03923dc21bbc8190512006c21f87f4855b09cc0d78021003622a421f87f0838715d403b8045032e0afc1ae834d05260ab410e832906ee19b435383af035e070a1bbc1970526289c15782ed03820a2c6a5820f11490ab60cb8045052601dc1bb8a2703820ab21bbc575069a19b4351811a838701dc02282bf06ba0d340e183771176046c10e43af857e070c4744293852635721bbc8e9046b065c157829305160bb20e1c045032e292c05a8077057e))) (q (q (ReplayFast.packedGroup 6 0x12c0c480bd028a1bac37787db19a201dc4c78993132a071e18e869a80ef131c07980770f36060a0c4c18915a62af45688ad5132214e418e80e309821aac05b837721d9050e2dc85bb018a1a4c28385270a5e065415181a701b2172c11881c70d56050c177819b0692062402581f70e421c7c37990dd028a0c7405e80b713590d260cd82ef0462172c1bf8169142e25ec23f8a3e828718b40a18a0f141a282c4ba8a050a7212ec223831d01c6427c1fa84a482871aac151834d0c5a062417a804b0692050c0a2810505be120424487a101721f945b88539213d12264d4810b13450d2635582a3069a1bcc1a480190901071e06c81c716f22dd45bb8a1113562d9c25d84470a6a0bd402580b901c631441f8c3771361071e118819b038e29445228a4912fe111c05d8e72838f0bbc02581f70e421bcc0a280bd016e26d20cac1a701b206545e08acf14722dbc5828bc3177a066c24841958546069c2e581c7032a10141e041c781b22b9c4f98aff16062a6c0e68b0115e60624178844707e239cc0e38ea8832b0364244848d032a28245198979142a0bbc23f419583120bd42508b6d16c62dac4d28195097602e4668845889430bd40c486ab033612845c48bb9177e0c7405e90b90de112860c483f117162e1c248c0bd088e39ca246cacb15622aec4f282ef03120fc2244c0d904622b2c5588acd1592279405e84471d5904a61ab835d02511216242867b0c2a164a242c3550b26185433c857b0d25120618b831d16c111fe0c583f0858b0b1430e827a88fb1344269873288f7152c2a7808e88f30fdc1cb4193832600f424283fb0dc911ce257847905c5103e218843f0115078620781e0884310d4210447189520b8a1a3c5490a010b6668a8d0b1a26039c686428588c211741c48b970a9614742c0420785ce094c1a3873b05b1025e04b8285040d116615480e301e50426084814088af152c21782e288ab154401a442789b21cc2212c34b06ae086a1f6cad716320e6c2a883ec86fb07f41be442180fe195220ec23f21ce075a208c1f103cd077e16381de87eb1e0c3f043ed86f60df4217848687cf1cbc06a43e3824e277409643bf8bce0afc2f143bd89aa034a1dac0a101150e361c48b9706b10dde2b4856516750cf619b89a0862b044c18a854101be1b6c8a18170860702e428a86d30281019620e8064846f184411b42fd80fa088a169d09f0e4e0852164c31b0a8a05d2036c29500da392a15fc3350d450ace2e08b8d0b890ac626882e2855b0c0417042a58a9a13ea149cb2b09fa0142139c4c306da4312138c5a10f7108de1588664846b005452f4207862a05ca0e8c025214d073e0e6899701722ba20e6c0bd016e266207ac0dd055203d2075c4c5040d034616584e1214901de03b80d1132603a44c740d181ba037c55f407794ba26040718a5880cb14f41fa4051885a2cb2022c6070962118200fce090ed63eaa00dc2c5057e0b2c0228077003e03442ba85730ab2155c2a88051039a164432b801b03ca203c07488248037065c07581cf0036205c41780651049073e0cb880b100201943f940eb802a005c1ae80ea839b005400b835d1032006c3fa80eb8a1a02a2028c0d10ae6011415f801f0aae16442a886570cf200142a584610596156403b801705920b140a7802b00620eac07585a109221794028881911c223a446f88a511c623740f285d3088e3c92028c5910cae065c02881af033a228c45d88b103ca01920a7c197029e09bc14986c11a65053e0cb8819117a079417e40d1803e005c16482bf0596034440c81c30512053a0e1c4dd08620b8a0a7c2c5057e034445e82cb1032007c03b8045002e00140cb82c905460d541ae803114962a9c1718419086a10cc2d6833c81a3007c03b8045002e0b2416282cb01a20b8c20c8435086210cc1bb85ad01e208d43f988cd029e166c460414f846e35941de81af114503c615982710fcd034603b80450b2200140cb82c9058a0afc165866f09a6137426c8677154e00c41be845d05a60174119814f01de01b614790d280bb0c0c157401f80ee005c0e1801f01a201b402e82af01e20b8c337830305d903c606880450ae60ab202ec06d01a2007c0e18077008a005c2c8819705920b1415f82cb06aa0d74015803109ba296c171862d0a6601742f686010b961a742f5865721d201ec258806b013a080c0e780f11042248c44b88610d560bbc118845881e30a8c07881d1031603740e641d1905e204c40786ab063a42841778231030e42f2078c06b002e0b8c2998197054603c4409842703363b32078c18b01e2073643688550d560c740e640f1802e0c6c0ba86f90dfa33443f180f1214202d405d8495125d073e40b88c511a6216418e90a101ba28a202ec35506ba0d340e883b5043a029c02e8817118a233445185d5035e3b9c06e80e310b21554464405d83a208740cb81cf04e601740d78fb50422380c1328e0e80bb005c152805d0d261702139c19704e63ed47b38df50b6a094c1c642738b2200140018197035e09cc45a85d11176154c2a6855b05ba0f1c4598461025e2a420e7c1cf1ee23e341458ed2839f06440e0904104ca405a0c8c1911fc501b6068801f038601dc0228017032e0b2416282bf05960d741a68819117a236c0c5806d052600ac01884dd14b60b8c0e788e303a2087445285d51fc6) (ReplayFast.packedGroup 6 0x224185856b10e222142ea887c806b00d41f4456b8a420be2274c4e910c21ff403788ac8607390c7188b211c750b7e0018089032e131c16f83031bf90b7e27482df10c2037446d456990ba1fdc03788a6861713a429588ac86070c0c68c4077832e01da17cc4851a2d03162d6802f032e0be429080c51f3d0be62d680030112214c3f6887101260be211bc30b0b8104fe36e915121361f1409f8839109a08dc422456785c6135405380a50496128a2b2c1971cd6009c3e388c68617065c1858b3c8ac3110458f455f92de27622a1c591000a065c069862304fd14fe0f88d508a6f0a2c14689648a6b23942ce88d684af133429b8256847b08bc11d87f0838f08f42e2416d82da071c41c40fd819603f2298c333043903c60c280f100263412297c19721ae076c12685a88a5b236c45285d911d1091e0c6818b0fcd08f60018247047a023210bc003042e2e02295c21304223ed20e3c16d038e205a0a5c6270295068e7f281a3206d036e07887ed01b620420b4cfb5151623c444c81e3115d031e2d5819702d221fc49588af125216640638f6f1efa08346fd4169832e05a40138a8b018e18640e0820d10e1025640b8823101a0254416414b8b22194c0a5852b1056205c41188190c2205b45d0452b8a56239445e88dd0c2202ec758452b832e038c7758145009a071c41c414b926a237c49288c90c22052c5d04529926a1664499416d829605b441141c58c9e0a7203bc0c500ee3dc40e28f9e8a4f10dc2e24525810e087a1f8c1d9048a17121efc3f107be24d21f8c3f1127218c446f45218a42250c2cd89088a4316642ce890680ef065c6a980771acd14762cc857e8a37001400187a2816f20d444780b71025089e11385848a33065c125802303ad145e04682228a2b010c09d4049809204ea188c1970565081e18882068a2316747f04509886a2c942f3425784ae142c56d45078802000c04684410bcd028e2008003042e028c04644fd832e0a2c7c781c1203513de45280e910ad0ed60018197047e075c1da821a89d737846ef820f1bcd13a6274885700e61faa274c07500e21fc2263c1971dce3b4c0df8d3c834f069c40844c58036065c2d181948983110421e802e83933dd40e48fe0897b21d4074885289773bf4775820d1bd112de21d837a894f000c0448435011d1296287850b1081128604f82b281f7189c07d812a891b07cc71b419f833e3c82120c003043a087c120808a889b065c22642ed802e0e941c6418585da0614246415d82ba07944074185837e0612248c85701be2052246c19705da3b240e28ed0819f033c6a581c51ef912262d7843d0b5512160cb8485038a07246fa4485832e37ec0df8e0a88ff121423f8e02890b08341088fbe89033ed43738e1488ff083c714446b9f6a0a3477e44678b22065c182827920ee09ea22cceb7051a3b1220dc8fd0c5e23e21fac8f903c622da1f8c62f0c6623a21efc94b0c6a23921e8cbb51c0504661608118875f11042f1439583e63c821bbc0e9051623cc16b8fb486930e1c26f834886eb0a7446a436785f609e21a4c017154904a6094855d01a10d0628a851110810c0e0df8e0c823b0f7c08e85d90baa251a08cc1970e2d042e20082e2820f0464085810710cd0bc635886af128508c61788e0882cb344468b81c11a1d050e0a1823102c90be60378e4082bb057424e81e501d2206217bc783094d0926124860085eb1aac099c54702650bce28f854905c50bc66f68e0301ce377a16fc7c112a6253c03a895085ab0fdc17142cb87ae438c5f2427387ae1b941a08272858b070c1c34283807a140a139c37f06f610c4243426d828e434211ac08b0ec60232118c1bf03923a0a0fac1f51cb23c542348f2683eb07d472a846f1e2107de76a8ecd04ce39220fac46b08ce3942060c0c116160bbc5b940c185ee0bcc57440bd8ae615ec06040958c2602f404a41cf839e07d42898515146d07d60e78a310a362eea0e7c5110a2e146452141cd84c609b47844189860e0b12025c04b0312006c00b83670cfe0d6432183888313012c0e6856b0b2206240e6865702c2005c17189bf0c0107360c4801709a60f420e3c0b70172231a0d3c0ed05f20e520cac24d03b1062600d871d04e20e1a0a2c2951c9d050e69382d51a4104ce211851104e504a627082cb0cfd033e0df81c11ae1031603b83af1acd01de0df81c11b05009e06780272005012e24285930c06181c31f863d0c82012c1aa856b0d01012e09486010b9616ec2dc81f5026618b434980c50a0e15ec293852f05061a0406c81a7069a0a8c0ca804b031201dc4b98997133626644ce81cf028901de0c58077162227dc5758b07161e2bdc355831d05e2073c2638539213e43b41ba87df0fc21f9420d8961213633443d081090c5608ac11a40778982050c57889ef15c6071c0e78076828703640a189f513f22f9c0a2c4470289050e26082f1039e05140e68af502862c320e6c1cd088e2be20e6c4c101c6116418186db020a1f6c16f81c71626042c57e4189952e2a8454c8a9f13be262c54e81cd0976050e0e380778c761162025c5b90b76031434985070a4e14bc0ca82a3069a069c06c85710c5a050c03b8ab713c22ad45578ab30d72263435582f5009614fc25d80e307e101de03b89eb13d2279c4b88447017605167398eab04ca3a6203bc2ef0b96)) (q (ReplayFast.packedGroup 6 0x1354066855305c601c44538075076a1a843528643069a0d3c10883b311da040421c843b086e07640624211842238d21dac01709aa0b8c084c3bb0bcd01c62a9800500062c9c477821f21d2177415f83350b9623dc3218b25076a23e424480710fed03360f6829309aa0a0447a88ef000a000c30e8b270a8a005c2c888fd09320c8c10f842521d2172c34c87df213604e407f845f016a020406680cb0d2622fc41e83d302110a4e002861d0b22118409c407190ee01c424285990525139600b854f0a0113362c6900705ae3d8224cc28111de229c2f580f900ea391a0f6c4cd0502005c0028003093207b45ac84e50b3e23d2272c00500060a043398b2711de19e445380751c460a0400280030ce62c9c33c859109ca118447788a700ea37ac70980dd041e235456e8e468cf3001400182810ce62c9c03488d501ba090e5398eec83db126433984cd0b1a07b410d824300d20a9c7da828b10b604347a642a7800a1644272846108be133c2c6801705ae3d646f98f470516236c42d83b300e223643fa843b054d090e10d84e50ce61634002867905ae37cc7a3828b048519e610d858d1f6a0a2c2728673000a388c121c6790af1086e2c68ec705ae3bfa0f6c4990ce6133433d86c307120d1c48d886700e2200c0f68075116507b610f81ed0d662c920f6d0e9084a163414081970486272c10d81ed173e020413d4347802e0d1a33dc499099a005c2cf867a89231244458406982c201a233dc4990ce60014413886701ba238433ccbff053919ce2c880050d8e1d6c2304499899a187409cc13905020014001867302bf23d459384990cf213b471f815f1e5519e671c815f1e45126624c866c8cef004c75f46758db23d32339c1390cde19cc7ff90051dfe388c276815f10cd19ce7a6866f8cda163416b84988cdb04e42c6828114fe3ed447a85cf85ae3d1a266c003099a2862279c1e5051605744d742318b9e08c2266c003078e0f0c27984cd0cd707ac1c2447b800611ea333c5f7040a078c1e6865f91e202ec45f465d97560b8a32ac5a90b5e177c2d185a5005919062dc85a88c7f18c4785463d915622bc1b688a88c2f005c2a585008b3f0694280458d8c723f12205c32b0d490fee21e8be484270fec20542118b1a084c1088fa88b1b381c1078e18803f172c00f82130c2d1366220808c86c7125c1b185ea896b1dac71d445b85c6134c26c845a87b701f401643d5832e076a1e0c4b50ad90efe11a80ab178e0d3c5d842f387b60f5417986de87030d441eb84790ec20f041c08be483f3163435485f90d6a07e415942cb972e0b2c1c34283850600fc2814283877e0a0c259c4b3145e376a259c00f00223ada1dfc3bf0506167c2598dea8b3f003c277c0111dd912ce0738e2e87470e8c3cc43bf877e0a0c503440592b23caa1dfc405070a173426884b3095e13341e084ef077e0b8a266c3db07aa0b8a1dfc43d077d0e8e3db878d0b3d0b2e1d182e2832700f41eb82cb17320dfc86f81930929072e6338ade806713348658cd10066072c07b4141899a050439a86ef0396257207ec4db01f9184e26a82f2855b0c9c156452390e2001a011c2c70046429224dc54502e50f7601d808e831f0f740c74037806e126a152c269024a04bc29182a48817102c171409181222552306c60d0c7a2c243098b168c7b18443078b0a8c1b2bbc576860d15d118ee0088fc48c73004c786462f8c5e004c526462f8c5e377c0068d0a8c5f0044540462b9f76004c782461d8eb62da40be4603815a3af22ecc5b7205111260dc84488b63004c778456580263c3a290c0131e01036606a80d9015a1efa27ec4fd0a42381227ec775041a08447e5449789ae26e2025c43d0b42012a169c32105a511fe0c68b9c88b3125c2b2445388fe1202148c29109f90e664f8845886fb0e641be442b8856114a287c4630bb10426287810888af0c8c2d840bd817a115a28fc6030ccd09ae01e826a88af147c22b44b78ca6154c32840018002023c045861d096e2f1a30fc4d305c51876000840f179118661318dfc8beb00b422685a50bbe16a2099c5f5101e207441190cf105e04cc40f461585520adc472405d853a203c02e88188bff017442f45fd8bce1104274459d8a56065c2ce45f7911e204c05d88988beb061c0c5880e8be3016c2e245d98bb204f430688ce8803006c56043af88020ebc08543bd899e0ef22b2c19704fe159474545e988be2e92288c6ad0d5e252202ec197030a017406e823310562074147828b0a211766309813c8b8f15442a985e28b87028428441e98b7607a22dec8c50bb2228a2ddc4ad053916c62a3817485df2264457886311ba208c495892f05de08a418d86310d5e0e4a2d3c859117a231c40b80dd03e9169603f821e8b47065c11f81d7069a08722cecf7f041a3dc22cdc5510ad914862908e308b2f065c6fa8df9090207bc6ee447f8616099423f4481832e12046fe447f88fe390a2c3c30514dd1616268843f05c515f645188c500ea21622bdc28d051e3b9a2bcc85b11b601d44524055832e076c02a801b0b5114861078e16812714840494577802606122b5c19708fa076a240cdf7041e37d223fce1f041e383a185c47f0901042e045841502150be6001808b043e065c03b830b090a0be468781c11a2103162b580c48ae310bc2b6c4ad05c515ae01785ab0006) (ReplayFast.packedGroup 6 0x229c31088fd0d56002403580050006084c0b58435086610bc292850111d61fdc47b88ed164e23d40c6823b0a160c8c2a38051103603348a5838f09921b3447c9143003605cc083883d09862dec47840cd832e0332028c18d099600742b7912900a1037e140801f114e16340028003032e12e426a84d309a22d6447c88eb056e16ec46a80df0b4a149432a87f7005a2c9c3c0801d03b6037404985371a65037e140801f114e18842dd859109a619443358ba4803f007c004820504fa16ec07c401f840a00241408017003e206c26a80ed01f215545e882e3066e037a07cc0170006023c253855105c503b614081b511a903867fe820f206d007e14088d501c2007a06fc28111fa08147f380f90ba623bc21988f6803f0c642c681b51f6a3b9c104817f032e3b24154818b01da1634002800304b60994131825d1dd2392c0e5801f01aa18b4336829b1375007e0cb8ec9000a096c1318e4b09060352004c281000a000c00f810d0eb604e45ac8b270012235406e80df043e229c275852b02b22a3206fc0df0006140a004c01f0502000c002813916b2002400b810d02d623ac265875b164e154406f86ed00d20a7432388fd114e18b447c83210a8e0adc0ab85cb07f2427c17187e1099e432c478866101d6182c38a89c5117d055e09c828100d2229c14e8009002e04340b588eb0aa2037c0018571078a0dec47684ff08a213f41b688f08273043406f80090b1a005c001821b02ae0b5c09c8f470516140c1fb83c1043e0962086c00901be100c0864159841a3be20abc751043504e62c682d7027105560028003034a2d620a9c1e502ba2092086c005003e05f406f80090502005c2c880030b9a0fdc1c3821f0b02070c22e89850d420a741ef8231021a2d6445381e50975043610f801f04361334295849081bf002406f821f07fa037c10f80090bbe278c874801f002e0554336810d14ca05ac2a882e302be01a426985f50b5214bc21080db0126054c13782d912ce3512086c1550cda002406f89e3003e16341408591021a156403484f30cae086c6038394821b0554336800901be278c00f858d002e057c0be8387053a070c27983df033d037e086815501be19b20aac009002e1644002807108e21d6206fc155021a002430b801f0b1a0a0400b81590516078406f816b0aa20b8c20b84a903d2055a06fc2810012007c086815502b2163414581e10c2e164400287590cde19d441388e112620a7406f815f0ab2219a0f0c00500062d6446a829d02be15442ac81a591e6037c593415f802e16441e082c50c9d0566140821b114e3bfc1068dea82ab043400486170502005c2c8800500060d6456c81fd08be055410d815e82ab16440048617000a005c086835903fa117c3368557082e176c1be858d05020a2c0aa86ed11aa055e470866f0ce905562c8800508be007c004855715b216341408017032e0e1c27982cb03860bb40ed8ae106aa0a8c15c80d50c4e055c063870302da205c45f88c9062a2162086c009002e160c0f0810c82a700b414080050006086c6a18b5911d600743fb410d821a15d40048617000a054c5ff86a0821b05540048431085e0dec21984350c2e163400285e502a62ffc14e81a5021a0e64452813982723d1a0a9c155003e002421a8431005a185c2c6828102b219d40a988f5104e2414401801d05a105660aa8009086210bc1bd8433086a12cc086c58d05020b5c47b810d11d905562ba817c803f007c25941538012185c6f7867510ce22cc0378802827308346f940cd80860aca00fc0090b1a0a0400b8591000a069416b801f019a185c09c88f5086a10c421788eb06f623b40aa8107107a054c2b4842502ae032c22f8b1511e1054e14081a50b1a0b5c06680090c2e23d400f8139086a10cc47b8431085e0dec4768155021a172c0028003164e14ec083883d0a161fdc11d86b1031a106400b85910092224c184815702b2032c021845f11e2452c54a84651c7d04363fb821f114e15a427e82110796054c70940cd8012005c00f8591000a03345d482d4819b007c2c681a505ae0a0400b859109fe043447a82e309aa136c27088f311e223e42238155020e20f42c380cd0c4e1844500415582fa007e2c681a505ae00241408017000615cc2a8854b0ab201c447988f5020e20f40f68409078a087c453801f088e23c4065849307b2055200fc01f096907b600480710cda0a042c682d70a9623d40088e3909da38fa0d2cfb502a300447114139802e046e17184d5158d043600b80030aea13fc5c240cd917e216408688ca80e316440028a028013002406681a50712155409c400980e207b42c6801702360b5c711838507060b8c1d0800905a1046e08d8017019a01c40f68591000a05445d4867305c637cc7ac83ef099a0e141d085fd21d2429a0a8c0cd02a1046e00b80cd0a020a4c08d8151889619b208dc017019a1404149891b00e207b42c88005032e2ea417181511e9a37cc7a3820d115a087c87482a70236178c0ca8f5f038221f2153c017019a140433980050b22118403886ed054e086a149c91b019a01c42c682d7021a19d43398860819b000c1e383c303da2904309838880eb0014001889b112203a4599407183da01c400183c30712000c26a82f280e307b40388347069101c600280030502187459388ef03da005c0cb88f50526)))) (q (q (q (ReplayFast.packedGroup 6 0xda41728226806f15440048017000a000c0cb808700fe00b401784d5008208fc171810b043a10cc2178327006e0aca03dc3ff019a154400b82e309aa03942c584a900f613ec07688a9102a22941378021003a21c43f8824b21ae041e1a6835505b903b604381bc81cb005c1e040cd802e0a741ff83c08123154400b819709aa1c8c15e82e3014210cc89d802e81030b3c03dc5510012005c002858b0a1a0ffc25483c109f6135414e90ff010e01f41ed88a9102a22943f8801d04dd01461638428808b221444585d110f900ce18383050a85008e2de88d28013002410d8013001216342e78fb4803f000c21984d8801300241408003003e014403d802311ee176c19e808e80470a0401185910066005c00f80510d3a002403d850705c6109c47884b911aa229c18c862d00d6163400280030bda08bc2f3840d0c2e23d422f866d051606bc43b80810fee01f41258b270a7605d402286f900360b0486588f901d622fa040c01f001201ec01180510d3e000c048407b80f60a0400f80510bc223bc04088f30a7a008c34e859100661a7c5cd88d50b9600240358017000a000c593831b01d205d437d877100ca23ac26e840f05c50206140801f00a2178447785dd11ee107c35880230d3a00cc46a862d0b9600240358017000a000c32188f9055601ec593808b030e151418d858511d604d426487bb0f8a1db48a1879107e605cc1d884e70a0223d203dc33d00a30a040198023003e00242c888fd0cae01ec453821917a20a0447e807b114e00cc2c880230ca2195c26988d5063a18b400f85cb001201ac2c68017000a000c593810b075e151c03f82e3213e23bc25887e30e821bf4336828b059100ce011862d003e172c004858d0502001400180cd067e0d1402888f901021bb413e88fd164e01ec2a388a7213e08643f090cb052e25a415e82b910ee2d6445f803304ce0cea028c0230502191402888fc81030334011801f0502164432c864f0102278c2ed88a7045e23da040c023003e164432c864f0d3e033400482810006020414b808f0576177443b823911ed033614080cd11fa0cf41408023019a23f400f869f052e00140018281164e008c06688fd0c8a23e435786ed11e618b400f85cb001201ac2c682a3057a0ae415d8b5902aa22fc43b80e5063e229c2f085dd11de23dc20f851c81cb15040c381750df2450c668873f04be044a066c0230c5a007c2e580090b1a0a042c8800500061a54355807b114e086402888f90c9e09f459381870a8e0c8c84f87e10fb6432c14b82a3057a0ae439f8b59117e098419d4051803e0024140807b114e0864028407b8d2a007c10285eb003e104c0044023803e00242c68281002e16440028197004609a447e807b114e270428385eb06420b8c206807d0972185c3fb88f5031a08b407288d504fa0a6447987590546006c15c8a9111f2106c06688be81cb0a04011826911fa007c03d85eb0012103430b88f50a72229c03e87f7045a063400b89c10a0e0b8c25c83210bca1aac2e5858d032e03941468287035e427c43b87e10fca131412690cb0f4223e433186610b2a09840ec82c1117d0396140802304d223f400f807b0bd60024206861711ea14e4453807d0fee08b428389c10b9601ac00b800505a619b4318845b11f101ee0118009010e01ec00182350046007c00485550f35008e1408017004623f407282bf0ae6154c1c640e58502008c47e800500062c9c00f80090b1a005c453808f0112129c20684150bb60d6430b8aad0d4623dc25c88f511aa0d341a7822f0a7601144f880dd06ee135440d404585022354453831f003e172c004806b0b1a0014001819702ea1be437d8cd10e4a085414381af10ee14640eb8bdd16b1008e140802306ea00140018281164e0c8c2a3801f0b960024035858d051e115c37e87e30d31008e002800305022c9c1918547003e172c004806b213e1f8c37e8457053a039446a401f803e0e2400f80170b22011401189870cae155c16240238502007c479804511aa037c47e863500463ce206fc5570d410336357826504ba29e2022c01f0102007c2c88045053a01444c340458502007c479800500062c9c2a08023001201ac187834b069a0d3c198832d02ea229c8a186fd0fc60a7447e86ab11e615040c380170b22065c3168987213e174c47b8b5f098a147c43b827b0d2608ac45f83d314ed008e140801f0012163400b859100460a2c46a829d01020554022898709c21432040c29d0b220cf4197864f00a3006c14b40458006023c19682408047008c2c5800880470a0400f88f30012005c2c88005000619b43ac84610a02139423d8b27048203a419688d4803f00242c68281002e16440028003003e229c02885750ae615442a485550aa623bc36f8b270482022c47e834d069e0cb446a80cd0ba223dc30080df01ba0a2c40d866d004607445d680450b5e020420040df9dda0a04028855311fa002403580050006155459384570dfa1f8c2a8801f114e090419688d5064614cc2c6828d0d2d0336140801f114e01442a8855504820cb446a855311fa00140018b27064614cc004806b0b1a1a647f387e305161bf422b40518502007c4538009002e188447e80df05c6014447780cd088210fc05088f70b46174443b85ad00ed03360288009000608d2028c01701be0b8c20c8281003e) (ReplayFast.packedGroup 6 0x1542e24037804215440048017000a160c26984cf006e1d1c06a8567058200b42974037895a133c26984b90b0600dc0108a1d0aa2002408280170b220014001819700fe14bc00a844d005a17d42ca85a90ace010c072806713ba060c187834b04f2189c349805b07c605b406681cf027e03b404a405b8a2216443138009000a045c591805b08be05a404885f701de009c457892f1256208c46e80c1045218c41c940ef8cce0f3445780bb1145024622c80f5079a235c46c861508460d6a033c551095a134c03f852f089a16a407280170042160c0168567008607542ca85f5002a133c01b8a1d0b2200140cb809100ce0d2c13c86270d2603bc3718b2308be169c17781f500262a2a077c4cf09a612e40048105000a000c093816d019a073c09b813f01db185407b40678012001400182e106d20bfc0938067019b12a405e40918012001400181250672044a03fc4ad099e134c25c8583006e008450e8551069a0d7487481070582060c03f80a907aa16542d480ed026a03342fc84cf09a6164431380910952169a066c8a9102a00743f8409188a60c2c129856880ff005c1aa84cf09a6164416086270d26000c0028009020e04940978b310b0609540164037802e065c14e81610c8e0aec0ec85a908660f02010c009000a000c0cb8037040a008414e81610dda191c040862d012201fc15d81d7052e00545ab83db0b120d2c07c90ff024a12e426784ab017a2cc405a83e70c1604cc1a1894b10d2242449582f5122d01fe010829d0c8e05840488551002e15b42d78031086610d4020c09301dd00860108037040a005c020801f0b3501761e6834307ea227a020c041019a154400b83ff05c6134c26a85a90899010600b804109a61432020c021019a00dc10285910ca214bc2d7804100ba024c6b280131a75017600f85db0c020d3c0874041819a14bc03f8021002e036c21a83c08043033401b806b0aa2005c1ff82e30972134c26a84cf008214bc2d78119021a04e40a283190042017440840218a5e05142d78009020a065c30a802110fe214c06e816f0df2334407980b501760d9c4394021804217fa0a2c289103104e62d7813510ea14d46c44119819a005c2a883ff05c6134c020852f09aa00dc035807d01b604d443a822b023104d613783728233235c472887508561fd2086c0170aa20432089c14d05c1042e02c85f08083005c2a883ff05c6135426980cd006e081422683db0b52044c020833901cb176c35040418696005c17184d309aa11342d480310b2a162400a84cf097201ac00481050b22065c1958041023209e43058623016a16e4099861501ee1b6c8a891430f8a19944a58b3910d1010600b82e3099e135426984b900d600240828591000a000c06a862702b61a4c093816d01ca111427c8035026e185407b810b0db601048a18b3911d1044e00b855107fe0b8c26a8031019a11340ea85950b120f6c00a84cf09a612e40358009000a000c35182e105ca044c17d830105fe049c0b680e5088a13e401a81cf026a04de411850f026504d600481050c2a042c39a80411075044e00b855107fe0b8c26a83db021b002400290ff00f60392085c005000621a442c8b3710d602ec3e540e5802e162c27d40cd8aa2002400b800500060d5408380cd07fe0b8c26a84cf07b600c42c48125058203540ad40cd80360d342c880cd0ca2042c08785a907a9033600d807f019a20ac40c810710360d3401b82050aa2005c2c886a307fe20bc1718631099e208c07282c1102e189c1298611204103960cb85af033a20440e48d6a819b01fc00d835506ba15440048017000a065c07282cd0b5e042c06683ff05c6133c06f874704ea080c2098b1b0f39037e0cb814310ea03d406f40cd81ca042c03f85510199042e00d85af00fe041c1a68037040a154400480170b2200143288a2b021e141c206809305c612ac27d90ff00fa03be06d8d88819b033405a801b0b5e0d3435180ef021621d42bb80de821709bc19440ef803616bc08380db051203bc03e818508d6214c43b8887111618c410540cd816a006c2d7834d0b22065c066810d0ca2044c11982890216221a089c26f055e21d2086c34d082628aa085c0b5019a1a8c137888b01de18fa072c07f020e006c1a68037040a154400b8591000a0f5416085950b52007c08782e30ca212e426780d501be03b413780f501ca03bc777820f0ad63c1a07ac29513a20512076c01706aa006c2c886270d26041c15188e511aa22f446e88e705ce1844289813681cb197c07288bd05160a3479c40e584a602ec46e40df9ada3bb40778e88819b3b746ae80ef1cf502060838b4680830c6c06e822101e900de01b80410b16154400b84fb00f712a42864041810e002400280ed21fd00de01b85510012005c002807b019a229403f88150a1a0ffc20983c106fa07f426980df008222dc45d87470c623a1c77580ef1ad501fe00b807e80f7005c03d807f89aa143203dc0370aa20f6c2c484a701f21154020c4cf002e162c01a863d1f9d00de03d8015010201ac2a88009020a00dc45388a9008220541ed84cb01f2215c26984cf116e22bc15b8107089a165423e840b11762ce437c90cb19a21d5433280f708de0e42020c06b0aa20024082801709aa0b8c07c8433085e10d40bb8123022a22d401787f105ba22cc41b84a5058e)) (q (ReplayFast.packedGroup 6 0x11a048c055003602241d387b88113005c02a84dd05c600841b74087802e1374171802106de0332040c009000a000c19582a480fb18646eb407580420024001811080df0084004800302f2022a02fc05d0c36065c0c4801b0012005c0028003061a0c0406b8125025a153c17184dd09c219a4338816d053211341ea814301be204202ec009002e00140018693061a0c04092812d0a9e0b8c02cc4dd00ab00841c240278a1e009c463404d857614ba01bc34f06ae0b72014c2fb05b9009e287813d0c1e24aa010c0170b2200840b5843100520a74040862d006e070c171864f130e137c26b89e30662176c14b82f105460aec15c802710ee221c43f8885102221c4439822f03160c4c17390f101d5009e00b8029053a1644010816b010200dc0e1864f06620a5c1aa843105c6135c15c86270d26001426f80d5130e176c15d85ab13c601340b6815b004e00ac077805f0b8100ae0cb80cf1f69009e26b84df02da1644313800501aa07ac1d4802b00b2027407780c7004e231a026c04d002e00a414e8591004205ac04080370386193c198829706aa10c417184d70572189c349800509be03544c385db057616ac4f181eb097218b40048003032e050c00a83a90056116417e8125092205540ad81e300b2183402e404d802e00a414e8591004205ac04080370386193c198829706aa10c417184d70572189c349800509be03544c385db057616ac15181eb001204140cb804d030a0ea401581f505fa23c443188c7104607dc0e68315124901362c88627000a035443f881110e6143c05d8e588053005c010816b0b2200a432b86530aae070a014c0210862005c0b58009000a000c01481b9009a01542b984df03d613741ef86a301ca1a84134832b0b56054c092812f054a061405e840d00562c8c2e24055809a02540108431002e05ac1ac82e307be15640378017004210c41ac816b009a0f7c00d827105c600dc2ac854b037a17943dc8029012a015447188e9114a174c2ae84c680ab00dc2ac854b037a18d445d81af1dd901360148095004210c400b816b0716013400d81c304e21ee402a854b0ab2155c01b81bd0bca01bc0768efd1e52030453e88b30756111c02b8f1680df04a40ae404d8052005c010816b032e01bc026857300ea0b2c1d28291039204d203ac1971dd63b5c06081c1075a3cb2026c0210862005c0b582e30ab20134038c1531e71013600b802108620b8c01b80030ab20024002854b024e0bfc16e834f020e06f403780950b22065c07f8b95139e032c313819900e213dc02688a280e300a404a8017004205ac0cb80ed035e03a403a8f7503362162037c095004210c40048017000a000c03e80b905c6152c2ac8071006e021c4708127037a216c08380250262229404487f5012201bc2238e3c81730e94010407d8052239415a86af012a0084218801702d60024082807d1032062c04382e309ae07ac46e80c102ba09a447480e111aa0c5c07188e1017a045c1a0883b01720bac0a086f081c7111c81f40e1801216440028123022a1e54069814a8183065c7758ed7037e3502043c017004205ac2a58559006e054c0de80ed114901f60108431002e137c85382e3020e00da014c0210862005c0b580e110ea033407183df1e7201f41718559006e054c0838029214d01f600b802102d6038443a80cd01c60f7c79c88e9012a23942b984df018220640ae818300fa021c3fa88a5074a08b41ea81810b2a238c2e9842d0afd038e21880170aae0d6406086a281c302540108431002e05ac070855904d20b8c0868f3909be005c0cb80e310220b2c1d281da81c3025400b802102d603cc07c89e3021a3ce40a980e1097903e60048105000a000c29184f710ae03342a0831b02e222dc37c84bf0c660bda079c095002e00840b58009000a000c079854b0aae00dc09382ff05ba0d3c07c80ed021b0f7c31a80cd111503e60a98051097903ce04a80210862005c0b581c305c6137c0ae80ed07be18cc35180c1110d03b60108efd1dd612ec0cf820f081a3cc2060c197069a0d3c0764095804210c400b816b0b22065c46f80951272155c4f18359038622c426f8653173620940728269069a0d3c0f280c1110203b60eb83ad03b103060dc81af0a5216ac7724095802e00840b588df0b221a5432b809501da220406083df0036070c1388559006e24cc0de88b10bca06bc2e98ee7051e3efa060c017004205ac06040ed8b22005c010816b0d2a195c06683df0181038626f802913a5033600d8a2c8183164434a865711be40947f6828b1e7102562c88017004205ac34a865711be10c4002854b03860b8c1ef84df09ae2094492809501a6211c05c8ea1052a3a1a04ac5910d2a195c004811f022e23cc0a988651dfa082c785409191ba20ec0658b9080ff07cc80780e103dd019e1ef805b872a3baa00ec02d117a230440b87f3003a04d2010c021070d015600b8591000a01c432e403780120014001854b0ab204ba010c021006e005c2a8805505c61354018862e80ab00dc0108435005e18ba01bc0210aa2005c0cb803709aa0b1c1718433085e015402d85a907e1016e163842f086603fc004819700b605240a38b490b89016e002819701ae06245234055802e154426a82e3001200140018b7b07c611441fb84fa806f154400b803705c610cc2178435005a) (ReplayFast.packedGroup 6 0x9fc3118581001205ec014802a8063009400e8019002e16440028625006215cc2ad855508c20f7c015849501c100c62c8801705c600cc1e08652804b007400c80210012005c2c8800500060094093812f037a041c17f808f08ce0b74312832b064a19442f5803100b60b8c019c03300bd00c601085eb0006023c03f830b00fa0224146857d0b3a14ac0c8402580be005c01880548047164432881970c4609fc74480f511ca239c45e860f1d65007600c8009002e16440028197004600d408b801d004a188c06a83e705720d3401881530ca63ce43a183de806315241584025803a00240118035022e005c26b8761092e019c171401d8012008c01a8117028e00640108591000a000c00e8031004a022c06d8d1d09d243a423380d50c4a1d840348653029d00960108009014a2f1c1ee401d8012008c01a8117028e00640108591000a065c00e824b014e0f7401287610c46035416083e6804b16444b481530ca63ce41ef854d057d00760048023006a045c0128147029202d40108591000a000c0cb808b005a013420e852f03b613a41ae82c10b2a080c06a876102a6194c6f18ddd1bc2146c132801c806b00940048005000604bc020855b066e060c020800500120094001812f0ab60cdc352801705c609a401083c70046051c0a480190b22065c10b8203008e194c26880350b91011e0048023028e065c0a48021008200140128003025e156c19b86a5042e080c1708017078e006415c80d5090e0fa42e44041800a00240128003025e005c2c880410c9e15542b64041804a008400b802b05c60e24019c0210b22001426785e8805700140048003025e155402f40258012008c0a38149004216440018197022a047c16e81bd069e0cac192808f0bd6080c32880a709d2165c04380891c5a38441458de88047002400b899f00460b8c01280290f2a0cac0bd854900cd009600480050006256a011c005077a017a00cc009002e00140238023004a012c17186a300e201d400c899f053e034a00cc0470046005c012804b05c61a8c001800500320024038812500ea04b435285cb0c5a12e40108591032e00cc14f84271436135c0c18161052e01ac1aa82a305761a4c0b180310c1601b403284fb028600ac1e1818f0b7e16e405580f1016e024c06d853e8067011c0118017004a012c17186a30006001400c800900e2049403a812d0d4a00842c88183042e01bc1aa805d0d262e6c23e806d0c4e134427d80330786063c25185b901560102037c04b0d46164403740758b221354544865280e3005c011802500960b8c0fe807080cb008443e888710f2220433080650ee21f0a038c047002e008c012804b0d460c3434985910c4e0f042c8896280df0a5c2568b9a80db164400281eb09562ea423b84e28097156c2a6804a804b005c012805f0aaa01b41714033832e00cc160827880bb005c2c883550572189c3494025808e005c01282e300ba01b6268805480bb1644327829d07be2b1c0384025802e000c002800900460064092830d0d26012c02385910ae6152427a864f00ce0a741ef8b950c4e03f40658bd31722124c35b802500de43a41b1805a809700240028003024e04bc18682dc8047011c0108009002e16440028003032e0d2c1a6834f0096017404082e300ea01b4011820300ce152409782ad064a023c2f584b7014e13a42cb808701121234708408980fe0f4414784ea810f008429688911b2e07c470e40678b22193c14e806680db002400280030a9a0cac0974023869e0d341a580090b2200140018023064a04bc2a481c4804700840048591000a000c0cb84b700ce152409789cf055a09e404785eb00b601fc185807d00da0a341478ec91dce098c011407d8042000c0478197117a14b42bc807c80ff22ec45b86311149016e03a8021032e068c02d802300fe3f0c7ba82631d0d019e2c884b700ea054c033408183fa12e402e804b002e0d2c349834f069a011c01080090b2200140cb862704f21d1c04084e3010e029c01681d70abe036c04483350dda13a40b281a68113065c1a6834f005a075c06d802101120cb42f58601018902262c886510271021e0258009000a0d2c1a68197008e005c34985910c4e09e43a380b500ba182c1a7830f00420414001806b01160f74055832d066a005422685950c8204cc30a80f70db645448a187c50cca247c24d88688103134402f405d80be017400b800902f60b8c0bb804b06961a4c1a7834d008e1644002819709a2286c016862716ba029a02ec017066e00240bd82e3065e1644023865102ee012c1a7834d032e075c054805f09a2017202fc0210711017606d81388097005c004804b02f6046a025c01706961a4c1a68047009601741718081172202040108009000a000c065805e8103005c1a58693004200242c880050006189c09580c900bf049c2a4838880bb164426d80fa8097005c08d834d0ae64292023c005032e062402e861b0122011c06880d4808f005c02a84dd05c6008416d808900ba186c02f801700aa021c26e82e300ea06a4025801b004200240028003008e0b7417082a5024a178c5e5824103f6042c12840478122015400d80890f72005c26e82e300ea017430d81a9009600841a786b50102011c037821f09d2047404acb831c19011e048801700aa1374171804b0042002405480ab0216))) (q (q (ReplayFast.packedGroup 6 0x4c7f3409380fa1d4401b809280d316d40348f768127024c0098fec8127004c048c1ad1e8d01d62db8088802f0e6c56b801700ea0f841bc408f9e463b642088da6811b3cdc3258e5c808f02c4023807c8117162c03e40899ffe16d481c400f801e3b82043c0131e31020e2db8ffa810316dc2d9900680ff16dc7c1407d8486004c538407b8796271a014c0291b4501e62db8ff28033030c00c800680ef0f5c52a401b8036059a03ac47508e501ce5278be480e30f5c2e44069851e014c13180691d11011e3028071050a12a40234071816213c4535406f87fe0e5a036c0131d9d01ae0098d3080d302bc0034067838241ec3cc86d70e16016c0f18ba280cb00c46e7406389da00be017877680bf07042eb4047895e011a02ec0311b7d016e38486bf044901660098f0280a31b5c028805280ab07c42db86d70bae1afc0d881e680a31c240d981a0809f004c6c9404d815a001a025c0111b29012601e8273032500be231802e808f0b8c1cf8016804b004c0088024808b181c0164003800643ea021c003093d0106001914e806f000c87e403580064392019c0030f1d00c60019054800f000c003402fa0b20dfa016c0030b2500ae150839d143a0e12014c3cb0ead009e0068d468043000c01040258006376c82a8d9e8047000c3e44017802e0e1a010cdf120aa36a200fc1e3036d00760098eb88037123c06c837e8033074c597804f16fa26dc03c824e802f01ec1c240098cee3cfa002c7390007008400b81bb0012008401380030bce178c19a80050b86005a004c021004e00ac0024003804e001400b80210006002410f80a101160ccc0114009804e006c00280150032005c20c88b5003e1fc411e809b079e1ec42f98019116a08f43f88021115a006c00b857508320024082811d004a102c42b84e9114e151404b401b806e001400b85750042000c0cb8035003610dc21d802d005e0b1c0ec834f047e02342f381830d4a13a408e8e468037006c0218019032e0acc455401b8086001400b80210792006c00e802880370f242e24005802e00142fd80050b96005c2ba84190042002400181970bce178c15f862d00660f5420e823f0b2a00c403590d7003604042d4843f081e091c020804300c6045c02280470bde04ec3d587e712ba201a023c2f1002e10640108829123a250c12b893a808b245409d87fa8083005c08083108067008400285e30bce0cd400b8197006610ec2508508806700cc01880d1002e160c852810705860af402081850016011a020c2f10012041444287ed10ea21dc439818d0476081a019c021000a178c2f383350066020c00b852700a900ce01980210006005c00280a30bce178c19a804501b610dc020800b03090116019801700aa10dc0228185008f004c6b64045802e001405180210bce178c19a8003008316ac00d82e10d0a07e2019c017000a01ac01085e70b96106444287ed047600cc04c83cf0f6217ca019c7ed110a005c0cb80db086e1454159402384021712002c037002e00841dd819703b6006400b85830aea008400480050006007c01980770a461fb443e8885043e008c310806b011605dc43b888b0a62080418b835d02c221bc852887500920ba4408887b055210dc23f80db0af635ea019c19703b6006400b85750042001400180330a4618840224033803e005c01082f903760084012821f038e14c2012c0210006145c08e401f8066005a00cc0170042000c1028019003e023404f80248033006401bc01700422d32018c0170b06429406882c7091100661028021003200d42f38030806b005c0cb843d0882130401682c7032900c61858019040a005c2c18575004200240cb8031086e10ec016802f058e076407f834f02c209140c186a504da13a408e848109d6383414580868063005c0188033887e0152018c021003200ae00b80298742110a00cc205002e00840cb81db0052009c02a843f003213a417c84eb110a21f42ea877a8033005c02a843f040a009c01485830aea00840c18223069a04748528018804f009c00b4029802e00840844027887a0152012c561003b005c21d82368033087c01080050006065c00c81db00ee1fb443e852300e6025200cc65b002f00841c48021070a00740028009002e1354171855500061524097803700a20e2c083812705fe07fc0108553037a17ac24e8025003216445bd90a503a2117c31484e9165226dc58d811d0605009600e80210012005c002800300be135417185550a920f740de812e804700dc01083270a62090200ec197003a006c0138023006e075c01281d8804f00841c2801d0052009c2d0801709ba0b8c011802100120014001838906de15542a485530b8e0a740de8127023a023c17f82dd069e02a427482df1bce214c43a80dd1021009e00b84dd05c6006c01080268053005c00e84dd05c6006c0108025004f0dbc33f402580422cba011c0050012000c011812f0042005c01282db05c5009602c801c8047005c00e805f0a92187a00ec009002e009400e829d004605e417184ad00bd008e14e859113fa088c327401d804a007400c8009002e164401481170a9e0b8c01586250046109c013816d1d65008e01580250052002408b801d003209a402f876102da008a015c017004a00a42a782e30012045c00c81fd0a8500a6012801d0032005c2c881970062) (ReplayFast.packedGroup 6 0x5c00340038026005c0018042803301142b18a128007000c778400580c200ac002400781660102002c08700c20024025804300820a0c0098a7d00222aac6f94001802e001c002800120550016003800f016a001400780070096010428240078002001c00c8029003200042908019000e003c00080650082004c55586028033158c0078041002629ca003c007001e004c2b180411449003e0048060800f00042d84005802600444be80411c4d000e2b18ef48003005c00d80210002002401640018042003c00083ed000e00140128019000600ba00cc033003241cc831903b202211b47914019807602b40184005800e0fb40008035004e001401185b7003200e2013c007008e009a017cdcd00be40d2001c5b7005e13b402a80031b5d00e66e5805f203900d60238033004d001e3af80070c5d00b60068d728037006c010c3d7137a00d200dc3ed008e002400d862f0006008401280278f3600b45a983c10c1100862028009004100063a48001007e3e747cc8749005e000c5484021a09641cc2c7904f20c600840138a6907723ffa010cff320222ae47a94001880e01040158039004200042aa8a748043000c010401b82ce06ac00d824503bd003e00b800e804311e4010401b84ee006a025c017017d011e1f0848b06fd00d61418351070201dc56b8073006a0d5c5294045a05e16d47fd4035a1060fec01a403f80fe3e6201ec03f009900ee031864c806b01c4124908280670f944de400fa066003c80a402581020222010c407007a00ac01c83be803b008400e80078762001a010c7490b1601b47b5401d803a0034023401d80d6352200cc3b1003a008401a8019004a0e6c01083b1003a005c14680330b6600b430481dd001a3634696844906bd00ce0078019158a00960108033004900d60068d90806716dc00683b1003a35ca012c025004200341d8801d1b210096010800d00420ec400e8d8900ce35ca010c053076200746b64019803200840068011002e02fc1d8801d1a3a00c468480551ae5008600c800d076200746c0401980320ec400e800f146a0ee42c7864d0e9611a401080250eae002c1e58da0804b00cc74440219ab6348c02e80331a0900661d8801d1789003e010800f003100860068017076200745d740198762007400b8d62801f005c0058ee28013002402280078056003c0048019000e14842b18982800f003c0048019000e00940278021006a00ec02e804a8043003c004801900220174010404f800e3d3c01d8102804b00240078007004a00ec3244025801200647a4400f80560024007804f001200640128fb71e7a00d402e8db6809f158c7db402580123e92007c009002e3eea004c02b003a005c007802500320074004800f000e00ec3af4025817e1592007c01d0032002401280070076003a012c017017e3f1a00ec02b00de007402e806f00b200440128017017e001c01d8035009d009600b806f017e00640128058803b005c03780bf00b2007400380110076388a00ec019003a0162037c08700b101960088e3280b33f3c7da8059002e02fc01a8dbd00bb0f2c2db858f0daa1d3c1f59087151d016600c8f46801f003c703401980b20064022405980b200640738f2280b3006400b8fd1002e27fa00cc02b0032016403c83b880b3005c31580198032016400b805d15261e6c1c5849d089e1dcc82b8065017e00c41dc85b706e20f2c6e0406581060ee202ec01901020ee200cc059002e01d4032806f13f6005c549838b017e2aac00b801900b901be00b872b1fe9019602c806f002e02fc090807b00c901d602c8017205627ec00b80bf006201d403e8f7a80eb005c05f808b00ea4012045c031002e01f402e40658062005c02e806506c236e203ec2d720964144832904f036a1e2c7b681f11b7101d61e581f10eae1e4a037c017205501a600b8faa80b3016431d8e2e80b301640738deb00b2039c2774059802e281a022c0591f71005e022801680c3004c04e40578f523bb2029c00b1dd9011e0058ec8806f004c5418ef2805316d42ec8283205d008e0098f2280330f2c8874017802e3c340098fc5002f01f400b879b095e008c20986a9057e25da00bc01701263ce200bc0190046022c03e828d012600dc029803b008e005c7918a7b00ae083c7898f2f0c96163c72b80330051015e046803312d6412c827808e80a7006404980371e660edc763403781263bfa00ccfed1dda008c0458fb500ea006401b4017802e01f200cc7a9008e01f401d801900d23f8c1a98f70806f00dc7da401780de005a01bc0911fcd008e01b8f0d006e0254029801300fa1e6c24e8a9307160a0c2098fc31f7a3ee42db802307463f02029c9a7006f025404c8023006e018479c82831e4616dc146807d0f361274549863700a60e7404e40538716014c78c8f370c22015a030c013006f01f401b8023013201f404a879b093a2a4c1c5841301363fb42e78283176601847eb409d801a350a04dc2831dd63b947708ee90b6e0e8a04cc07d012a1e6c24e82830046026404d8ef31df63bf477b8a83051a295a04dc095050601f43cd849d0046004c04ccfa91f623b6c7d68fb3146a0d9204bc0131dfd025604a8f0d00263f1404ac0931e6601f401b8093012a3b1477583611df90256776828d1dfe16d41db820f1d821c14386806717461c6475a40938126)) (q (ReplayFast.packedGroup 3 0x3f72001c00300b5003e0018050801b000c828400b80064192003c0030dad00163a5858f0007000c0028eec8007002c0014005801a000e001800500260a0c35d4003800600dc0024003802e001400380030049001e00285b5000e0044141902f0092391a003c5b506d6004414180190082391a002c0070b6e00140048d60800b0a0c0024007800a0a0c51a8fa8800b00140038faf0b663ea400780851f4d003e0348faf0b663ea42b1804113a9001e00285b50b6e3f4c00b8fd9000e3f2c2b180410b6a28f2003c5b50b6e02147e940059ab616d46b340038506003a000c63900c200ac00280610012000c00081510012) (q (ReplayFast.packedGroup 2 0x1c3868003001e00340cd801f0015003600080050b1a002400781b504a60032001c0050002000c0044001803a00040024009812e0012001c003000d0016002800900ad001600b8fdd00263f3c00284691d1200f40084013802602146b64013802a09ac3174005802e0012008cf471f8a039c7764005800a) (ReplayFast.packedGroup 0 0x42c680050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31546 : (runProg 6 (evenMask 217) (s31546,get4 s31546 0) p31546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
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
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h61 h66 h75 h83 h85 h89 h99 h114 h115 h117 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31546 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R Z7669 u85 85),(R u65 Z28 65)⟩,⟨(R u118 Z1141 118),Z5111,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2013,Z6008,Z2013,Z2013⟩,⟨Z2891,(R (R Z7095 u83 83) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z340,Z4290,Z340,Z340⟩,⟨(R Z1358 u89 89),Z5264,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2171,(R Z6307 u89 89),Z2171,Z2171⟩,⟨Z3104,(R Z7220 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R Z616 u75 75),Z4558,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1549 96),Z5475,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2345 u125 125),(R (R Z6708 u61 61) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3488,(R (R Z7343 u75 75) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z774,Z4921,Z774,Z774⟩,⟨(R u99 Z1796 99),Z5668,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2480 112),(R (R Z6847 u61 61) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3716,(R Z7509 u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,Z4090,(R Z7730 u89 89),Z161⟩,⟨(R Z1198 u85 85),Z5140,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2039 48),Z6104,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R Z7116 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z386,Z4362,Z386,Z386⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5326,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2205,Z6392,Z2205,Z2205⟩,⟨(R Z3258 u125 125),(R Z7246 u89 89),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z657,Z4642,Z657,Z657⟩,⟨(R u32 Z1581 32),Z5521,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6750,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3533,(R Z7375 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4979,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1851 99),Z5727,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2671,(R (R Z6919 u75 75) u83 83),Z2671,Z2671⟩,⟨Z3774,Z7555,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4154,Z7837,(R Z244 u85 85)⟩,⟨(R u96 Z1235 96),Z5173,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R Z6172 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3029,Z7159,Z3029,Z3029⟩⟩,⟨⟨Z486,Z4430,Z486,Z486⟩,⟨(R u96 Z1450 96),Z5359,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R Z6480 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3331,(R Z7301 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z694,Z4706,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5547,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z6777 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3615,(R Z7419 u83 83),Z3615,Z3615⟩⟩,⟨⟨Z993,Z5058,Z993,Z993⟩,⟨(R (R Z1918 u97 97) u117 117),Z5806,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R (R Z6981 u61 61) u85 85) u125 125),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3861,(R (R Z7585 u83 83) u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4222,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1314,Z5211,Z1314,Z1314⟩,⟨(R Z2135 u97 97),(R (R Z6230 u61 61) u125 125),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3075,(R Z7189 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u3 Z520 3),Z4494,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5423,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2287 112),Z6557,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,(R (R Z7324 u75 75) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z736,Z4807,Z736,Z736⟩,⟨(R u96 Z1654 96),Z5587,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z6810 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3668,(R (R Z7485 u61 61) u125 125),Z3668,Z3668⟩⟩,⟨⟨Z1041,Z5075,Z1041,Z1041⟩,⟨(R u118 Z1967 118),Z5872,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2833,(R (R Z7056 u75 75) u85 85),Z2833,Z2833⟩,⟨Z3883,(R Z7621 u83 83),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4042,(R (R (R Z7686 u61 61) u85 85) u125 125),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1152,Z5118,Z1152,Z1152⟩,⟨Z2017,(R (R Z6026 u61 61) u125 125),Z2017,Z2017⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z7100 u83 83),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨(R Z347 u67 67),Z4306,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1371,Z5280,Z1371,Z1371⟩,⟨Z2179,Z6336,Z2179,Z2179⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R (R Z7226 u61 61) u83 83) u125 125),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z622,Z4578,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5491,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R (R Z6730 u61 61) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3496,(R (R Z7350 u75 75) u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5674,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z6873 u61 61) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3758,(R Z7515 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z187,Z4106,(R (R Z7747 u61 61) u125 125),Z187⟩,⟨(R u32 Z1203 32),Z5145,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R Z6120 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),(R Z7124 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z404,Z4382,Z404,Z404⟩,⟨(R u32 Z1419 32),Z5336,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 Z2217 99),(R (R Z6408 u83 83) u89 89),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3264,Z7272,Z3264,Z3264⟩⟩,⟨⟨Z667,Z4658,Z667,Z667⟩,⟨(R u96 Z1601 96),Z5526,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z6761,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3553,(R Z7381 u75 75),Z3553,Z3553⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4986,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1859,Z5743,Z1859,Z1859⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6935 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3827,(R (R Z7570 u83 83) u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z263,Z4170,Z263,Z263⟩,⟨(R u96 Z1242 96),Z5182,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6193,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3037,(R Z7174 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z497,Z4446,Z497,Z497⟩,⟨(R u96 Z1457 96),Z5383,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6496 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R (R Z7307 u75 75) u83 83),Z3339,Z3339⟩⟩,⟨⟨Z703,Z4722,Z703,Z703⟩,⟨(R u32 Z1642 32),Z5563,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z6793 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3619,(R (R Z7423 u85 85) u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1005,Z5062,Z1005,Z1005⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6989 u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3866,(R Z7590 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4242,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1324,Z5231,Z1324,Z1324⟩,⟨Z2145,(R (R Z6244 u75 75) u83 83),Z2145,Z2145⟩,⟨Z3081,(R Z7202 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z531,Z4510,Z531,Z531⟩,⟨(R u32 Z1521 32),Z5436,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,Z6606,Z2306,Z2306⟩,⟨Z3447,(R (R Z7329 u75 75) u83 83),Z3447,Z3447⟩⟩,⟨⟨Z740,Z4900,Z740,Z740⟩,⟨(R u96 Z1658 96),Z5603,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),(R Z6815 u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3675,(R Z7491 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5082,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1972,Z5943,Z1972,Z1972⟩,⟨(R Z2838 u115 115),(R Z7066 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3978,(R Z7630 u83 83),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4058,(R (R (R Z7711 u61 61) u89 89) u125 125),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1164,Z5126,Z1164,Z1164⟩,⟨(R u99 Z2021 99),(R Z6040 u75 75),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2962,(R Z7105 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z353,Z4322,Z353,Z353⟩,⟨Z1380,Z5306,Z1380,Z1380⟩,⟨Z2183,(R (R Z6347 u61 61) u125 125),Z2183,Z2183⟩,⟨(R u118 Z3204 118),(R Z7235 u85 85),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4594,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5498,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z6735 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3512,(R Z7355 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4945,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1842 u35 35),Z5692,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 Z2519 113),(R (R Z6883 u61 61) u125 125),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3762,(R (R (R Z7521 u61 61) u89 89) u125 125),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4122,Z7800,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5158,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2061 112),Z6142,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,Z7133,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z450 65),Z4398,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1426 32),Z5343,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,(R Z6436 u83 83),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7290,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4674,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5532,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,(R Z6765 u75 75),Z2399,Z2399⟩,⟨Z3560,(R Z7393 u75 75),Z3560,Z3560⟩⟩,⟨⟨(R u3 Z942 3),Z5001,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨(R Z2679 u115 115),(R Z6948 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3831,(R (R Z7575 u83 83) u85 85),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z277,Z4186,Z277,Z277⟩,⟨Z1250,Z5186,Z1250,Z1250⟩,⟨Z2110,Z6207,Z2110,Z2110⟩,⟨(R Z3047 u115 115),(R Z7178 u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z506 u66 66),Z4462,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1477,Z5397,Z1477,Z1477⟩,⟨(R u112 Z2273 112),(R Z6524 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R Z7314 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z715,Z4737,Z715,Z715⟩,⟨(R u96 Z1646 96),Z5576,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z6800,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3641,(R Z7441 u89 89),Z3641,Z3641⟩⟩,⟨⟨Z1015,Z5066,Z1015,Z1015⟩,⟨(R Z1948 u54 54),Z5852,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2795,(R Z7037 u75 75),Z2795,Z2795⟩,⟨Z3875,(R Z7605 u83 83),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z309,Z4258,Z309,Z309⟩,⟨Z1330,Z5242,Z1330,Z1330⟩,⟨Z2159,(R Z6268 u75 75),Z2159,Z2159⟩,⟨Z3092,Z7207,Z3092,Z3092⟩⟩,⟨⟨Z586,Z4526,Z586,Z586⟩,⟨(R u32 Z1531 32),Z5442,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6644,Z2328,Z2328⟩,⟨Z3455,(R (R Z7333 u75 75) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z747,Z4905,Z747,Z747⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5633,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z6823 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3684,(R Z7497 u83 83),Z3684,Z3684⟩⟩,⟨⟨Z1101,Z5091,Z1101,Z1101⟩,⟨(R Z1999 u35 35),Z5964,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R Z2862 u54 54),(R Z7071 u89 89),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3994,(R (R Z7640 u85 85) u89 89),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z4074,(R Z7720 u89 89),(R u3 Z151 3)⟩,⟨Z1194,Z5133,Z1194,Z1194⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨Z2982,(R Z7110 u85 85),Z2982,Z2982⟩⟩,⟨⟨Z378,Z4342,Z378,Z378⟩,⟨(R (R Z1408 u83 83) u89 89),Z5315,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2187,(R Z6356 u85 85),Z2187,Z2187⟩,⟨(R Z3235 u61 61),(R Z7241 u89 89),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z650,Z4614,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5508,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6744,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3522,(R (R (R Z7361 u61 61) u75 75) u125 125),Z3522,Z3522⟩⟩,⟨⟨Z883,Z4959,Z883,Z883⟩,⟨(R u99 Z1846 99),Z5706,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2646,Z6903,Z2646,Z2646⟩,⟨Z3767,(R (R Z7545 u61 61) u125 125),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4138,(R (R Z7814 u61 61) u125 125),(R u65 Z227 65)⟩,⟨(R u32 Z1219 32),Z5164,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z6160,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7151 u61 61) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4414,Z472,Z472⟩,⟨(R u96 Z1440 96),Z5353,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R (R (R Z6448 u61 61) u83 83) u125 125),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7295 u75 75) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z679,Z4690,Z679,Z679⟩,⟨Z1624,Z5538,Z1624,Z1624⟩,⟨(R u48 Z2404 48),(R Z6772 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,(R (R (R Z7397 u61 61) u75 75) u125 125),Z3572,Z3572⟩⟩,⟨⟨Z989,Z5053,Z989,Z989⟩,⟨(R (R Z1897 u5 5) u33 33),Z5796,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2774 118),(R Z6964 u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3854,(R (R Z7580 u83 83) u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z287,Z4202,Z287,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5196,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2125,Z6221,Z2125,Z2125⟩,⟨Z3052,(R Z7185 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u66 66),Z4478,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1489 u61 61),Z5412,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2280 112),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3420,(R (R (R Z7319 u61 61) u75 75) u125 125),Z3420,Z3420⟩⟩,⟨⟨Z721,Z4763,Z721,Z721⟩,⟨(R u96 Z1650 96),Z5582,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R Z6805 u61 61) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3658,(R (R Z7467 u61 61) u125 125),Z3658,Z3658⟩⟩,⟨⟨(R Z1037 u83 83),Z5070,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1957,Z5865,Z1957,Z1957⟩,⟨Z2807,Z7050,Z2807,Z2807⟩,⟨Z3879,(R Z7614 u83 83),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z330,Z4274,Z330,Z330⟩,⟨(R Z1354 u89 89),Z5260,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2167,(R Z6288 u75 75),Z2167,Z2167⟩,⟨Z3099,(R (R Z7214 u61 61) u125 125),Z3099,Z3099⟩⟩,⟨⟨Z605,Z4542,Z605,Z605⟩,⟨(R u32 Z1535 32),Z5449,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,Z6668,Z2339,Z2339⟩,⟨Z3463,(R (R Z7339 u75 75) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z765,Z4912,Z765,Z765⟩,⟨(R (R Z1759 u97 97) u114 114),Z5646,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6833 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3704,(R (R Z7501 u85 85) u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u118 Z1134 118),Z5097,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2006,(R Z5978 u83 83),Z2006,Z2006⟩,⟨(R u118 Z2867 118),(R Z7084 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z4010,(R Z7649 u85 85),Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R Z7670 u85 85),(R u65 Z29 65)⟩,⟨(R Z1142 u85 85),Z5114,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2014 99),Z6014,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 Z2921 113),(R (R Z7096 u83 83) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z341,Z4294,Z341,Z341⟩,⟨Z1359,Z5265,Z1359,Z1359⟩,⟨Z2172,(R Z6308 u89 89),Z2172,Z2172⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7221 u83 83),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z617,Z4562,Z617,Z617⟩,⟨(R u96 Z1556 96),Z5476,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u125 125),(R (R Z6712 u61 61) u125 125),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3491,(R (R Z7345 u75 75) u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z775 u75 75),Z4923,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5669,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2481 112),Z6870,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3719,(R (R (R Z7511 u61 61) u85 85) u125 125),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z184,Z4094,(R (R (R Z7731 u61 61) u89 89) u125 125),Z184⟩,⟨(R Z1199 u83 83),Z5141,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2041 48),(R Z6106 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2993 u114 114),(R (R (R Z7117 u61 61) u85 85) u125 125),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z389,Z4370,Z389,Z389⟩,⟨Z1413,Z5330,Z1413,Z1413⟩,⟨Z2208,(R (R Z6400 u61 61) u125 125),Z2208,Z2208⟩,⟨(R Z3260 u125 125),(R (R (R Z7247 u61 61) u89 89) u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z660,Z4646,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5522,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6751 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3534,(R (R (R Z7376 u61 61) u75 75) u125 125),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4980,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1852 99),Z5728,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2672,(R Z6928 u75 75),Z2672,Z2672⟩,⟨Z3794,(R (R Z7565 u61 61) u125 125),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5176,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,Z6180,Z2079,Z2079⟩,⟨Z3031,Z7167,Z3031,Z3031⟩⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨(R u96 Z1451 96),Z5360,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6489 u61 61) u85 85) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,(R Z7303 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5548,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6778 u61 61) u75 75) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3616,(R Z7420 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z996,Z5059,Z996,Z996⟩,⟨(R (R Z1920 u97 97) u117 117),Z5810,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6984 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3862,(R (R Z7586 u83 83) u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4226,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1315,Z5214,Z1315,Z1315⟩,⟨Z2136,(R (R Z6232 u61 61) u125 125),Z2136,Z2136⟩,⟨Z3077,(R Z7191 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z522,Z4498,Z522,Z522⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5431,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2292,Z6560,Z2292,Z2292⟩,⟨Z3437,(R (R Z7325 u75 75) u83 83),Z3437,Z3437⟩⟩,⟨⟨Z737,Z4822,Z737,Z737⟩,⟨(R u96 Z1655 96),Z5589,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z6811 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3670,(R (R Z7487 u61 61) u125 125),Z3670,Z3670⟩⟩,⟨⟨Z1044,Z5077,Z1044,Z1044⟩,⟨Z1968,Z5875,Z1968,Z1968⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7057 u75 75) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3885,(R Z7627 u83 83),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4046,(R Z7694 u89 89),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1159,Z5120,Z1159,Z1159⟩,⟨Z2018,Z6032,Z2018,Z2018⟩,⟨Z2946,(R Z7101 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R Z348 u67 67),Z4310,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1374,Z5303,Z1374,Z1374⟩,⟨Z2180,Z6340,Z2180,Z2180⟩,⟨(R Z3184 u54 54),(R (R Z7227 u85 85) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z628,Z4582,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5492,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z6732 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3500,(R (R Z7351 u75 75) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4937,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6878,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3759,(R Z7516 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4110,(R (R Z7753 u61 61) u125 125),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z5146,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R Z6124 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),(R Z7125 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z405,Z4386,Z405,Z405⟩,⟨(R u32 Z1420 32),Z5337,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R Z6412 u83 83),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7275,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z668,Z4662,Z668,Z668⟩,⟨(R u96 Z1602 96),Z5528,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6762,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3555,(R (R (R Z7382 u61 61) u75 75) u125 125),Z3555,Z3555⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4990,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1860,Z5744,Z1860,Z1860⟩,⟨(R (R Z2676 u114 114) u115 115),Z6936,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3828,(R (R Z7571 u83 83) u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,Z4174,Z267,Z267⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6196,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3041,(R (R Z7175 u75 75) u83 83),Z3041,Z3041⟩⟩,⟨⟨Z498,Z4450,Z498,Z498⟩,⟨(R u96 Z1458 96),Z5384,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6504 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3380,(R (R Z7308 u75 75) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z704,Z4726,Z704,Z704⟩,⟨(R u96 Z1643 96),Z5571,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z6794 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3620,(R Z7427 u85 85),Z3620,Z3620⟩⟩,⟨⟨Z1008,Z5063,Z1008,Z1008⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨Z2787,(R (R (R Z6991 u61 61) u89 89) u125 125),Z2787,Z2787⟩,⟨Z3868,(R Z7593 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z300,Z4246,Z300,Z300⟩,⟨Z1325,Z5235,Z1325,Z1325⟩,⟨Z2146,(R (R Z6248 u75 75) u85 85),Z2146,Z2146⟩,⟨Z3082,(R Z7203 u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u3 Z532 3),Z4514,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1522 32),Z5437,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,(R (R Z6628 u61 61) u125 125),Z2310,Z2310⟩,⟨Z3451,(R (R Z7330 u75 75) u83 83),Z3451,Z3451⟩⟩,⟨⟨Z741,Z4902,Z741,Z741⟩,⟨Z1712,Z5618,Z1712,Z1712⟩,⟨(R u48 Z2468 48),(R Z6816 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3677,(R Z7493 u83 83),Z3677,Z3677⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5083,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,(R (R Z5951 u61 61) u125 125),Z1977,Z1977⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7067 u61 61) u75 75) u125 125),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3982,(R (R (R Z7631 u61 61) u83 83) u125 125),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4062,(R Z7715 u89 89),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R u99 Z2022 99),Z6046,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2965,(R (R (R Z7106 u61 61) u83 83) u125 125),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4326,Z354,Z354⟩,⟨Z1383,Z5309,Z1383,Z1383⟩,⟨Z2184,(R (R Z6348 u61 61) u125 125),Z2184,Z2184⟩,⟨(R Z3207 u125 125),(R (R (R Z7237 u61 61) u85 85) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z645,Z4602,Z645,Z645⟩,⟨(R u32 Z1574 32),Z5502,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z6737 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3514,(R Z7358 u75 75),Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4946,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1843 u35 35),Z5697,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z6885 u75 75),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3763,Z7524,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4126,(R (R Z7802 u61 61) u125 125),(R Z192 u67 67)⟩,⟨(R u32 Z1215 32),Z5159,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z6144,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R (R Z7136 u61 61) u125 125),Z3009,Z3009⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4402,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1430 32),Z5345,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 Z2229 99),(R Z6440 u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7291 u61 61) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z676,Z4678,Z676,Z676⟩,⟨(R u96 Z1606 96),Z5534,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R (R Z6766 u75 75) u83 83),Z2401,Z2401⟩,⟨Z3561,(R (R (R Z7394 u61 61) u75 75) u125 125),Z3561,Z3561⟩⟩,⟨⟨(R u3 Z944 3),Z5007,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1873,Z5752,Z1873,Z1873⟩,⟨(R u49 Z2693 49),Z6956,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3832,(R (R Z7576 u83 83) u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z281,Z4190,Z281,Z281⟩,⟨Z1255,Z5189,Z1255,Z1255⟩,⟨Z2112,Z6208,Z2112,Z2112⟩,⟨(R Z3049 u115 115),(R Z7180 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z507 u66 66),Z4466,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1478,Z5398,Z1478,Z1478⟩,⟨(R u112 Z2274 112),(R Z6528 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R Z7316 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z716,Z4743,Z716,Z716⟩,⟨(R u96 Z1647 96),Z5577,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z6802,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3653,(R (R (R Z7443 u61 61) u89 89) u125 125),Z3653,Z3653⟩⟩,⟨⟨Z1031,Z5067,Z1031,Z1031⟩,⟨(R Z1950 u54 54),Z5859,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2796,(R Z7040 u83 83),Z2796,Z2796⟩,⟨Z3876,(R Z7608 u83 83),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z310,Z4262,Z310,Z310⟩,⟨Z1333,Z5247,Z1333,Z1333⟩,⟨Z2162,(R Z6272 u75 75),Z2162,Z2162⟩,⟨Z3093,Z7208,Z3093,Z3093⟩⟩,⟨⟨Z588,Z4530,Z588,Z588⟩,⟨(R u32 Z1532 32),Z5445,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,(R (R Z6650 u61 61) u125 125),Z2332,Z2332⟩,⟨Z3456,(R (R Z7335 u75 75) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z748,Z4906,Z748,Z748⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5636,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R (R Z6828 u61 61) u85 85) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3697,(R Z7498 u83 83),Z3697,Z3697⟩⟩,⟨⟨Z1107,Z5093,Z1107,Z1107⟩,⟨Z2001,(R Z5966 u75 75),Z2001,Z2001⟩,⟨(R Z2864 u54 54),(R (R Z7081 u61 61) u125 125),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3998,(R (R (R (R Z7642 u61 61) u85 85) u89 89) u125 125),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4078,(R Z7721 u89 89),Z158⟩,⟨(R (R Z1195 u83 83) u85 85),Z5137,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z6090,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R Z7111 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z379,Z4346,Z379,Z379⟩,⟨(R (R Z1409 u75 75) u89 89),Z5318,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2188,Z6372,Z2188,Z2188⟩,⟨Z3236,(R Z7242 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z651,Z4630,Z651,Z651⟩,⟨(R u32 Z1578 32),Z5510,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6745,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3524,(R Z7370 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z894,Z4960,Z894,Z894⟩,⟨(R u99 Z1847 99),Z5707,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2647,(R Z6904 u83 83),Z2647,Z2647⟩,⟨Z3769,Z7549,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R (R Z7816 u61 61) u125 125),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),Z5167,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z6164,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7154,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4418,Z475,Z475⟩,⟨(R u96 Z1444 96),Z5354,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z6456 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,(R (R Z7296 u75 75) u89 89),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4694,Z680,Z680⟩,⟨(R u32 Z1627 32),Z5539,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),(R Z6773 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3591,(R (R Z7410 u61 61) u125 125),Z3591,Z3591⟩⟩,⟨⟨Z990,Z5055,Z990,Z990⟩,⟨Z1899,Z5800,Z1899,Z1899⟩,⟨(R u118 Z2775 118),(R Z6969 u83 83),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3858,(R (R Z7581 u83 83) u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z288,Z4206,Z288,Z288⟩,⟨Z1307,Z5197,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z6224,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3054,(R Z7186 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u3 Z517 3),Z4482,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5414,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6541,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R (R (R Z7320 u75 75) u83 83) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z723,Z4767,Z723,Z723⟩,⟨(R u96 Z1651 96),Z5583,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R (R Z6806 u83 83) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3660,Z7471,Z3660,Z3660⟩⟩,⟨⟨(R Z1038 u83 83),Z5071,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u118 Z1958 118),Z5868,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2821,(R Z7053 u75 75),Z2821,Z2821⟩,⟨Z3880,(R Z7615 u83 83),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z334,Z4278,Z334,Z334⟩,⟨(R Z1355 u89 89),Z5261,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2168,(R (R (R Z6289 u61 61) u75 75) u125 125),Z2168,Z2168⟩,⟨Z3100,(R (R Z7216 u83 83) u89 89),Z3100,Z3100⟩⟩,⟨⟨Z606,Z4546,Z606,Z606⟩,⟨(R u96 Z1546 96),Z5459,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u125 125),(R (R Z6672 u61 61) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3464,(R (R Z7340 u75 75) u85 85),Z3464,Z3464⟩⟩,⟨⟨Z766,Z4914,Z766,Z766⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5649,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z6835 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3706,(R Z7505 u85 85),Z3706,Z3706⟩⟩,⟨⟨(R u118 Z1137 118),Z5100,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2007,(R Z5980 u83 83),Z2007,Z2007⟩,⟨(R u118 Z2869 118),Z7089,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z4014,(R (R (R Z7651 u61 61) u85 85) u125 125),Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R (R (R Z7672 u61 61) u85 85) u125 125),(R u65 Z31 65)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R u99 Z2015 99),Z6018,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u113 Z2927 113),(R Z7097 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z342,Z4298,Z342,Z342⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨Z2176,Z6324,Z2176,Z2176⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7224 u83 83),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5480,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u125 125),(R Z6718 u83 83),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3493,(R (R Z7346 u75 75) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z777,Z4924,Z777,Z777⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5671,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2482 112),Z6871,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3724,(R Z7512 u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z185,Z4098,(R (R (R Z7732 u61 61) u89 89) u125 125),Z185⟩,⟨(R (R Z1200 u83 83) u85 85),Z5143,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),(R Z6108 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2994 u114 114),(R Z7118 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z401,Z4374,Z401,Z401⟩,⟨(R u32 Z1414 32),Z5332,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R (R Z6402 u83 83) u85 85),Z2212,Z2212⟩,⟨(R Z3261 u125 125),Z7255,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z665,Z4650,Z665,Z665⟩,⟨(R u96 Z1599 96),Z5524,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z6753 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3540,(R Z7379 u75 75),Z3540,Z3540⟩⟩,⟨⟨Z920,Z4982,Z920,Z920⟩,⟨(R u99 Z1853 99),Z5731,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2673,(R Z6930 u75 75),Z2673,Z2673⟩,⟨Z3823,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z261,Z4162,Z261,Z261⟩,⟨(R u96 Z1238 96),Z5177,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z6183 u83 83),Z2083,Z2083⟩,⟨Z3032,Z7168,Z3032,Z3032⟩⟩,⟨⟨Z489,Z4438,Z489,Z489⟩,⟨(R u96 Z1452 96),Z5362,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z6490 u61 61) u85 85) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7305 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5550,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),Z6787,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3617,(R Z7421 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z999,Z5060,Z999,Z999⟩,⟨(R (R Z1922 u97 97) u117 117),Z5816,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6985 u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3863,(R (R (R (R Z7587 u61 61) u83 83) u89 89) u125 125),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4230,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1316,Z5217,Z1316,Z1316⟩,⟨Z2138,(R (R Z6242 u75 75) u83 83),Z2138,Z2138⟩,⟨Z3078,Z7199,Z3078,Z3078⟩⟩,⟨⟨(R u3 Z529 3),Z4502,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨Z2295,Z6564,Z2295,Z2295⟩,⟨Z3439,(R (R Z7326 u75 75) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z738,Z4848,Z738,Z738⟩,⟨(R u96 Z1656 96),Z5592,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z6812 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3672,(R (R Z7488 u61 61) u125 125),Z3672,Z3672⟩⟩,⟨⟨Z1046,Z5079,Z1046,Z1046⟩,⟨(R u118 Z1969 118),Z5882,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7061 u75 75),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3886,(R Z7628 u83 83),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4050,(R Z7709 u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1160,Z5121,Z1160,Z1160⟩,⟨Z2019,Z6035,Z2019,Z2019⟩,⟨Z2958,(R Z7103 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R Z349 u67 67),Z4314,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1375,Z5304,Z1375,Z1375⟩,⟨Z2181,(R (R Z6345 u61 61) u125 125),Z2181,Z2181⟩,⟨(R u118 Z3201 118),(R Z7228 u85 85),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z634,Z4586,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5493,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z6733,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3506,(R (R (R (R Z7352 u61 61) u75 75) u89 89) u125 125),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4939,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,Z5683,Z1834,Z1834⟩,⟨(R u112 Z2487 112),(R (R Z6880 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3760,(R Z7518 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4114,Z7763,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z5147,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6130,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R Z7126 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z437 65),Z4390,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1424 32),Z5339,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u99 Z2223 99),(R Z6420 u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7277 u61 61) u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z669,Z4666,Z669,Z669⟩,⟨(R u96 Z1603 96),Z5529,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z6763 u61 61) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3557,(R Z7386 u75 75),Z3557,Z3557⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4995,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1864,Z5745,Z1864,Z1864⟩,⟨(R (R Z2677 u114 114) u115 115),Z6939,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3829,(R (R Z7572 u83 83) u85 85),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4178,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5184,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6204,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R (R Z7176 u75 75) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z501,Z4454,Z501,Z501⟩,⟨Z1463,Z5385,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R Z6512 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,(R (R Z7309 u75 75) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z705,Z4730,Z705,Z705⟩,⟨(R u96 Z1644 96),Z5573,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R Z6795 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3632,(R (R (R Z7433 u61 61) u85 85) u125 125),Z3632,Z3632⟩⟩,⟨⟨Z1010,Z5064,Z1010,Z1010⟩,⟨Z1933,Z5849,Z1933,Z1933⟩,⟨Z2789,(R (R Z7015 u61 61) u125 125),Z2789,Z2789⟩,⟨Z3873,(R Z7594 u83 83),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4250,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1327,Z5236,Z1327,Z1327⟩,⟨Z2154,(R (R Z6252 u75 75) u89 89),Z2154,Z2154⟩,⟨Z3087,(R Z7204 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z565,Z4518,Z565,Z565⟩,⟨(R u32 Z1523 32),Z5440,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z6632,Z2313,Z2313⟩,⟨Z3452,(R (R (R (R Z7331 u61 61) u75 75) u83 83) u125 125),Z3452,Z3452⟩⟩,⟨⟨Z742,Z4903,Z742,Z742⟩,⟨Z1723,Z5619,Z1723,Z1723⟩,⟨(R u48 Z2469 48),(R (R (R Z6817 u61 61) u83 83) u125 125),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3680,(R Z7494 u83 83),Z3680,Z3680⟩⟩,⟨⟨Z1095,Z5087,Z1095,Z1095⟩,⟨Z1992,Z5954,Z1992,Z1992⟩,⟨Z2840,(R Z7069 u83 83),Z2840,Z2840⟩,⟨Z3986,(R (R (R Z7632 u61 61) u83 83) u125 125),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4066,(R (R (R Z7717 u61 61) u89 89) u125 125),Z141⟩,⟨Z1173,Z5129,Z1173,Z1173⟩,⟨Z2023,Z6048,Z2023,Z2023⟩,⟨Z2973,(R (R Z7107 u85 85) u89 89),Z2973,Z2973⟩⟩,⟨⟨Z366,Z4334,Z366,Z366⟩,⟨Z1385,Z5312,Z1385,Z1385⟩,⟨Z2185,(R Z6351 u83 83),Z2185,Z2185⟩,⟨Z3211,(R Z7238 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z647,Z4606,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5505,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6741,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3515,(R Z7359 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4951,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,Z5702,Z1844,Z1844⟩,⟨Z2628,(R Z6890 u89 89),Z2628,Z2628⟩,⟨Z3764,Z7528,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R (R Z7807 u61 61) u125 125),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),Z5160,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z6148,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4406,Z459,Z459⟩,⟨(R u32 Z1431 32),Z5346,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2232 99),(R Z6444 u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7293 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z677,Z4682,Z677,Z677⟩,⟨(R u96 Z1607 96),Z5535,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R (R Z6767 u75 75) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3564,(R Z7395 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u3 Z953 3),Z5041,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5785,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2694 49),(R (R Z6959 u83 83) u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3850,(R (R (R (R Z7577 u61 61) u83 83) u85 85) u125 125),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z282,Z4194,Z282,Z282⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5191,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2113,Z6212,Z2113,Z2113⟩,⟨(R Z3050 u115 115),(R Z7181 u75 75),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z509 u66 66),Z4470,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1480,Z5402,Z1480,Z1480⟩,⟨(R u112 Z2275 112),(R (R (R Z6529 u61 61) u89 89) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3397,(R Z7317 u75 75),Z3397,Z3397⟩⟩,⟨⟨Z719,Z4751,Z719,Z719⟩,⟨(R u96 Z1648 96),Z5580,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),Z6803,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3654,Z7450,Z3654,Z3654⟩⟩,⟨⟨Z1034,Z5068,Z1034,Z1034⟩,⟨(R u118 Z1953 118),Z5861,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2797,(R Z7042 u89 89),Z2797,Z2797⟩,⟨Z3877,(R Z7609 u83 83),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z320,Z4266,Z320,Z320⟩,⟨Z1349,Z5258,Z1349,Z1349⟩,⟨Z2164,(R Z6280 u75 75),Z2164,Z2164⟩,⟨Z3094,Z7209,Z3094,Z3094⟩⟩,⟨⟨Z590,Z4534,Z590,Z590⟩,⟨(R u32 Z1533 32),Z5447,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,Z6660,Z2334,Z2334⟩,⟨Z3458,(R (R Z7336 u75 75) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z749,Z4908,Z749,Z749⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5637,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z6831 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3701,(R Z7499 u83 83),Z3701,Z3701⟩⟩,⟨⟨(R Z1119 u54 54),Z5095,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z2002 u35 35),(R Z5968 u75 75),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2865,(R Z7082 u83 83),Z2865,Z2865⟩,⟨Z4002,(R Z7645 u85 85),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4082,(R (R (R Z7722 u61 61) u89 89) u125 125),Z159⟩,⟨(R (R Z1196 u83 83) u85 85),Z5138,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z6092,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z7114 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z380,Z4350,Z380,Z380⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5320,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨Z3254,(R Z7244 u89 89),Z3254,Z3254⟩⟩,⟨⟨Z652,Z4634,Z652,Z652⟩,⟨(R u32 Z1579 32),Z5517,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R (R Z6747 u61 61) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3525,(R Z7373 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4961,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u99 Z1848 99),Z5712,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2648,(R Z6906 u89 89),Z2648,Z2648⟩,⟨Z3771,(R (R Z7551 u61 61) u125 125),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R (R Z7829 u61 61) u125 125),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z5171,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R (R Z6166 u61 61) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3026,Z7156,Z3026,Z3026⟩⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨(R u96 Z1445 96),Z5356,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z6464 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3322,(R Z7297 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z692,Z4698,Z692,Z692⟩,⟨(R u32 Z1628 32),Z5540,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R Z6775 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3613,(R (R Z7412 u83 83) u89 89),Z3613,Z3613⟩⟩,⟨⟨Z991,Z5056,Z991,Z991⟩,⟨Z1901,Z5801,Z1901,Z1901⟩,⟨(R u118 Z2776 118),(R (R (R Z6970 u61 61) u83 83) u125 125),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3859,(R (R Z7582 u83 83) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z289,Z4210,Z289,Z289⟩,⟨Z1312,Z5202,Z1312,Z1312⟩,⟨(R Z2133 u97 97),Z6227,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3066,(R (R (R Z7187 u61 61) u75 75) u125 125),Z3066,Z3066⟩⟩,⟨⟨Z518,Z4486,Z518,Z518⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5416,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2285 112),Z6548,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R (R (R Z7321 u75 75) u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5585,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3661,(R (R Z7473 u61 61) u125 125),Z3661,Z3661⟩⟩,⟨⟨(R Z1039 u83 83),Z5072,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u118 Z1960 118),Z5870,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2822,(R Z7054 u75 75),Z2822,Z2822⟩,⟨Z3881,(R (R (R Z7617 u61 61) u83 83) u125 125),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z335,Z4282,Z335,Z335⟩,⟨(R Z1356 u89 89),Z5262,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2169,(R (R (R Z6290 u61 61) u75 75) u125 125),Z2169,Z2169⟩,⟨Z3101,(R Z7217 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R Z613 u75 75),Z4550,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1547 96),Z5463,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,Z6696,Z2343,Z2343⟩,⟨Z3465,(R (R Z7341 u75 75) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R Z772 u75 75),Z4916,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5652,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2478 112),(R Z6836 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3708,(R Z7506 u85 85),Z3708,Z3708⟩⟩,⟨⟨(R u118 Z1139 118),Z5104,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u99 Z2009 99),(R Z5988 u89 89),(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2872,Z7091,Z2872,Z2872⟩,⟨Z4018,(R Z7665 u85 85),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4038,(R (R (R Z7684 u61 61) u85 85) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1149,Z5116,Z1149,Z1149⟩,⟨(R u99 Z2016 99),Z6020,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2933 113),(R Z7099 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z346,Z4302,Z346,Z346⟩,⟨Z1362,Z5267,Z1362,Z1362⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,⟨(R Z3181 u61 61),(R Z7225 u83 83),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z621,Z4574,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5488,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z6725,Z2348,Z2348⟩,⟨Z3495,(R (R Z7349 u75 75) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4926,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5673,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2483 112),Z6872,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3756,(R Z7514 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z186,Z4102,Z7745,Z186⟩,⟨Z1201,Z5144,Z1201,Z1201⟩,⟨(R u48 Z2045 48),Z6112,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u114 114),(R Z7121 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z403,Z4378,Z403,Z403⟩,⟨(R u32 Z1418 32),Z5334,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2214 u35 35),(R (R Z6404 u83 83) u85 85),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3262,Z7269,Z3262,Z3262⟩⟩,⟨⟨Z666,Z4654,Z666,Z666⟩,⟨(R u96 Z1600 96),Z5525,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z6758,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3543,(R Z7380 u75 75),Z3543,Z3543⟩⟩,⟨⟨(R Z931 u114 114),Z4985,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u99 Z1854 99),Z5733,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2674,(R (R (R Z6931 u61 61) u75 75) u125 125),Z2674,Z2674⟩,⟨Z3826,(R (R Z7568 u83 83) u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z262,Z4166,Z262,Z262⟩,⟨(R u96 Z1241 96),Z5178,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6192 u89 89),Z2084,Z2084⟩,⟨Z3035,(R (R Z7169 u61 61) u125 125),Z3035,Z3035⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨(R u96 Z1456 96),Z5368,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z6492 u61 61) u85 85) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R (R (R Z7306 u61 61) u75 75) u125 125),Z3337,Z3337⟩⟩,⟨⟨Z702,Z4718,Z702,Z702⟩,⟨(R u32 Z1638 32),Z5562,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),(R (R Z6792 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3618,(R (R (R Z7422 u61 61) u83 83) u125 125),Z3618,Z3618⟩⟩,⟨⟨Z1002,Z5061,Z1002,Z1002⟩,⟨(R (R Z1923 u97 97) u117 117),Z5831,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6986 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3864,(R Z7589 u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4234,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1317,Z5224,Z1317,Z1317⟩,⟨Z2144,(R (R Z6243 u75 75) u83 83),Z2144,Z2144⟩,⟨Z3080,(R (R Z7201 u61 61) u125 125),Z3080,Z3080⟩⟩,⟨⟨(R u3 Z530 3),Z4506,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1520 32),Z5434,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,(R (R Z6568 u61 61) u125 125),Z2304,Z2304⟩,⟨Z3445,(R (R Z7328 u75 75) u83 83),Z3445,Z3445⟩⟩,⟨⟨Z739,Z4854,Z739,Z739⟩,⟨(R u96 Z1657 96),Z5597,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2463 48),(R Z6814 u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3674,(R (R Z7490 u83 83) u89 89),Z3674,Z3674⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5081,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u118 Z1970 118),Z5930,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7064 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3974,(R (R (R Z7629 u61 61) u83 83) u125 125),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4054,(R Z7710 u89 89),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1161,Z5122,Z1161,Z1161⟩,⟨(R u99 Z2020 99),Z6036,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2959,(R Z7104 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u67 67),Z4318,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨Z2182,(R (R Z6346 u61 61) u125 125),Z2182,Z2182⟩,⟨Z3203,(R Z7231 u85 85),Z3203,Z3203⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4590,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1572,Z5494,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z6734,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3510,(R Z7354 u75 75),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4940,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1839 u35 35),Z5689,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6882 u61 61) u125 125),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3761,(R Z7520 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4118,(R (R Z7765 u61 61) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5152,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),Z6132,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R (R Z7127 u61 61) u89 89) u125 125),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),Z4394,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1425 32),Z5340,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2226 99),(R Z6428 u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7280,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z670,Z4670,Z670,Z670⟩,⟨(R u96 Z1604 96),Z5530,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z6764 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3559,(R Z7392 u75 75),Z3559,Z3559⟩⟩,⟨⟨Z941,Z4996,Z941,Z941⟩,⟨Z1870,Z5746,Z1870,Z1870⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6945 u61 61) u125 125),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3830,(R (R Z7574 u83 83) u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z276,Z4182,Z276,Z276⟩,⟨(R u96 Z1247 96),Z5185,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6205,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3046 u115 115),(R (R Z7177 u75 75) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z504,Z4458,Z504,Z504⟩,⟨Z1466,Z5389,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z6521 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,(R Z7312 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z706,Z4734,Z706,Z706⟩,⟨(R u96 Z1645 96),Z5574,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6798,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3639,(R Z7434 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z1014,Z5065,Z1014,Z1014⟩,⟨Z1946,Z5851,Z1946,Z1946⟩,⟨Z2790,Z7018,Z2790,Z2790⟩,⟨Z3874,(R (R (R Z7596 u61 61) u83 83) u125 125),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z308,Z4254,Z308,Z308⟩,⟨Z1328,Z5241,Z1328,Z1328⟩,⟨Z2156,(R Z6262 u75 75),Z2156,Z2156⟩,⟨Z3088,Z7205,Z3088,Z3088⟩⟩,⟨⟨Z567,Z4522,Z567,Z567⟩,⟨(R u32 Z1530 32),Z5441,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,Z6641,Z2326,Z2326⟩,⟨Z3454,(R (R (R Z7332 u75 75) u85 85) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z745,Z4904,Z745,Z745⟩,⟨(R (R Z1733 u33 33) u50 50),Z5624,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3682,(R Z7495 u83 83),Z3682,Z3682⟩⟩,⟨⟨Z1096,Z5089,Z1096,Z1096⟩,⟨Z1993,Z5956,Z1993,Z1993⟩,⟨(R Z2861 u54 54),(R Z7070 u85 85),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3990,(R (R Z7639 u85 85) u89 89),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4070,(R Z7719 u89 89),(R u3 Z146 3)⟩,⟨Z1184,Z5131,Z1184,Z1184⟩,⟨Z2027,Z6076,Z2027,Z2027⟩,⟨Z2978,(R Z7108 u85 85),Z2978,Z2978⟩⟩,⟨⟨Z377,Z4338,Z377,Z377⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5314,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2186,(R Z6352 u83 83),Z2186,Z2186⟩,⟨(R Z3234 u61 61),(R Z7240 u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z648,Z4610,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5506,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6742,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3521,(R Z7360 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4953,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1845 99),Z5704,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2645,Z6897,Z2645,Z2645⟩,⟨Z3765,Z7543,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,Z7813,(R u65 Z225 65)⟩,⟨(R u32 Z1218 32),Z5163,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z6156,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7150,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4410,Z471,Z471⟩,⟨(R u32 Z1432 32),Z5351,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2238 u75 75),(R (R (R Z6445 u61 61) u83 83) u125 125),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7294 u75 75) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z678,Z4686,Z678,Z678⟩,⟨(R u96 Z1608 96),Z5537,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3566,(R (R (R Z7396 u61 61) u75 75) u125 125),Z3566,Z3566⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5046,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5788,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2700 49),(R (R Z6960 u83 83) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3852,(R (R Z7578 u83 83) u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z283,Z4198,Z283,Z283⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5192,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2116,Z6220,Z2116,Z2116⟩,⟨(R Z3051 u115 115),(R Z7184 u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z510 u66 66),Z4474,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1483,Z5407,Z1483,Z1483⟩,⟨(R u112 Z2279 112),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,(R Z7318 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z720,Z4757,Z720,Z720⟩,⟨(R u96 Z1649 96),Z5581,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),Z6804,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3656,(R (R Z7452 u61 61) u125 125),Z3656,Z3656⟩⟩,⟨⟨(R Z1036 u83 83),Z5069,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u118 Z1956 118),Z5862,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2801,Z7049,Z2801,Z2801⟩,⟨Z3878,(R (R (R Z7611 u61 61) u83 83) u125 125),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z328,Z4270,Z328,Z328⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨Z2165,(R Z6284 u75 75),Z2165,Z2165⟩,⟨Z3098,Z7212,Z3098,Z3098⟩⟩,⟨⟨Z591,Z4538,Z591,Z591⟩,⟨(R u32 Z1534 32),Z5448,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,Z6664,Z2336,Z2336⟩,⟨Z3460,(R (R Z7337 u75 75) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z764,Z4910,Z764,Z764⟩,⟨Z1749,Z5642,Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z6832 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3703,(R (R (R Z7500 u61 61) u83 83) u125 125),Z3703,Z3703⟩⟩,⟨⟨(R Z1121 u54 54),Z5096,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u99 Z2004 99),Z5973,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R Z2866 u54 54),(R Z7083 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z4006,(R Z7648 u85 85),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4086,(R Z7728 u89 89),Z160⟩,⟨(R (R Z1197 u83 83) u85 85),Z5139,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R (R Z6098 u61 61) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R Z7115 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z383,Z4358,Z383,Z383⟩,⟨(R (R Z1411 u75 75) u83 83),Z5321,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2201,Z6388,Z2201,Z2201⟩,⟨Z3255,(R Z7245 u89 89),Z3255,Z3255⟩⟩,⟨⟨Z654,Z4638,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5520,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z6748 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R Z7374 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4971,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1850 99),Z5720,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6917 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3773,Z7553,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4150,(R (R Z7832 u61 61) u125 125),(R u65 Z238 65)⟩,⟨(R u96 Z1232 96),Z5172,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R (R Z6168 u61 61) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3028,(R (R Z7157 u61 61) u125 125),Z3028,Z3028⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4426,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5357,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z6472 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3328,(R Z7299 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z693,Z4702,Z693,Z693⟩,⟨(R u32 Z1629 32),Z5541,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z6776 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3614,(R Z7415 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z992,Z5057,Z992,Z992⟩,⟨Z1906,Z5802,Z1906,Z1906⟩,⟨(R u118 Z2780 118),(R Z6975 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3860,(R (R Z7584 u83 83) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z293,Z4214,Z293,Z293⟩,⟨Z1313,Z5208,Z1313,Z1313⟩,⟨(R Z2134 u97 97),Z6228,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3067,Z7188,Z3067,Z3067⟩⟩,⟨⟨Z519,Z4490,Z519,Z519⟩,⟨(R (R Z1515 u89 89) u125 125),Z5417,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2286 112),Z6556,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R (R Z7322 u75 75) u83 83),Z3434,Z3434⟩⟩,⟨⟨Z735,Z4798,Z735,Z735⟩,⟨(R u96 Z1653 96),Z5586,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R Z6808 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3665,(R (R Z7478 u61 61) u125 125),Z3665,Z3665⟩⟩,⟨⟨(R Z1040 u83 83),Z5073,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u118 Z1966 118),Z5871,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2823,(R (R Z7055 u75 75) u83 83),Z2823,Z2823⟩,⟨Z3882,(R Z7619 u83 83),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z336,Z4286,Z336,Z336⟩,⟨(R Z1357 u89 89),Z5263,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2170,(R (R (R Z6292 u61 61) u75 75) u125 125),Z2170,Z2170⟩,⟨Z3103,(R Z7219 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R Z614 u75 75),Z4554,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1548 96),Z5474,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u125 125),(R (R Z6700 u61 61) u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3467,(R (R (R (R Z7342 u61 61) u75 75) u85 85) u125 125),Z3467,Z3467⟩⟩,⟨⟨(R Z773 u75 75),Z4920,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5658,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z6837 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3710,(R Z7508 u85 85),Z3710,Z3710⟩⟩,⟨⟨(R u118 Z1140 118),Z5110,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u99 Z2010 99),Z6004,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 Z2878 118),(R (R Z7094 u61 61) u125 125),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z4022,(R (R (R Z7666 u61 61) u85 85) u125 125),Z4022,Z4022⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31546 ok31546)
