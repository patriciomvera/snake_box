import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31718 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043735273822407524396) (lf 90117) (lf 90117)) (node (lf 11879702673) (lf 10805411862) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568621101254) (lf 9002758782482003574796) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 115457138711704186634616894) (lf 9224281854147646013476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 113811198828687) (lf 9372062982216054931510) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845889723) (lf 909818392851595302) (lf 16845889723) (lf 16845889723)) (node (lf 14967070879) (lf 7305658328797149446158) (lf 14967070879) (lf 14967070879)) (node (lf 3490135) (lf 134148204101682) (lf 3490135) (lf 3490135))) (node (node (lf 10478164998020239958028) (lf 8855419053356566134862) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 47284235075655) (lf 1157559260223012968) (lf 47284235075655) (lf 47284235075655)) (node (lf 9150666052578913616040) (lf 91262820859926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 8043618169236979400728)) (node (node (lf 57728185999397) (lf 1157562552315494408) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465223) (lf 891787497708077064) (lf 5436465223) (lf 5436465223)) (node (lf 140204444672183) (lf 108856349179930) (lf 140204444672183) (lf 140204444672183)) (lf 8043618172535514284062))) (node (node (node (lf 324281165013917700) (lf 9150503890549486485550) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 11363716799950966136882) (lf 108856349040666) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 9076689873965052117004) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1098969576328544294) (lf 3449251) (lf 3449251))) (node (node (lf 7674638256168252850312) (lf 9298140900131284402234) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992669) (lf 111061479538738) (lf 12684992669) (lf 12684992669)) (node (lf 1810649) (lf 7453376396575170412558) (lf 1810649) (lf 1810649)) (node (lf 3539313) (lf 9224416980828165046342) (lf 3539313) (lf 3539313))) (node (node (lf 104464343359630) (lf 9371927891819419615318) (lf 104464343359630) (lf 104464343359630)) (node (lf 57729259986953) (lf 630578716099051528) (lf 57729259986953) (lf 57729259986953)) (node (lf 8456355886) (lf 137447141163030) (lf 8456355886) (lf 8456355886)) (lf 9371657643955939688476)) (node (node (lf 128105521160329) (lf 141296640294924) (lf 128105521160329) (lf 128105521160329)) (node (lf 999913480378695822) (lf 9003056017858387312648) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 113643749955258445950943288) (lf 1044946171204288538) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 8855419026968287068190))) (node (node (node (lf 9814001127880497659915) (lf 9298086853637220974644) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 65424633258007) (lf 141303619682330) (lf 65424633258007) (lf 65424633258007)) (node (lf 137453719216330) (lf 738668406630432782) (lf 137453719216330) (lf 137453719216330)) (node (lf 3391773) (lf 1044926379995054118) (lf 3391773) (lf 3391773))) (node (node (lf 47832447049751) (lf 8855419050058031251528) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 108862456348742) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 1107963581578231822) (lf 16443547813) (lf 16443547813)) (node (lf 5829873768000938803216) (lf 1107996566927278154) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 29139809902597) (lf 9372081032898448162936) (lf 29139809902597) (lf 29139809902597)) (node (lf 50033081278475) (lf 639585921125171208) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867061) (lf 134148203888662) (lf 68727597867061) (lf 68727597867061)) (lf 8855274910680699322396)) (node (node (lf 11879686309) (lf 909815644944941070) (lf 11879686309) (lf 11879686309)) (node (lf 14027399313) (lf 76967558955020) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 137447141638170) (lf 69827377979451) (lf 69827377979451)) (lf 7600959370658021179432))) (node (node (node (lf 1171471) (lf 9371864823832450269238) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 1044925284308811812) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 78070828711950) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 1098987168514752562) (lf 3359031) (lf 3359031))) (node (node (lf 50031738724379) (lf 9371909871923351961676) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 1098989370558283850) (lf 1515681) (lf 1515681)) (node (lf 61579698176040) (lf 5503139862) (lf 61579698176040) (lf 61579698176040)) (lf 9371909838938003128336)) (node (node (lf 3624206375) (lf 88519813251080) (lf 3624206375) (lf 3624206375)) (node (lf 59928551710733) (lf 74774038659080) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150688575524852891828) (lf 909817289648668698) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043537107742221467678)) (node (node (lf 12819226791) (lf 90170758299670) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 909804095509053452) (lf 1761367) (lf 1761367)) (node (lf 68727732019261) (lf 90167201644580) (lf 68727732019261) (lf 68727732019261)) (lf 9371909852132142661672)))) (node (node (node (node (lf 73733) (lf 9150666019036560490540) (lf 73733) (lf 73733)) (node (lf 16174686381) (lf 141303619682326) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 909804095509250060) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118423230) (lf 1107975676206137380) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 113261375897743) (lf 8043699252721969889338) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124061) (lf 1044926383820439590) (lf 4094124061) (lf 4094124061)) (node (lf 778329) (lf 747675610717143054) (lf 778329) (lf 778329)) (node (lf 3539291) (lf 1126035154961088562) (lf 3539291) (lf 3539291))) (node (node (lf 990895282853224588) (lf 9298276019115222040654) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393167559) (lf 134151224066156) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792233005) (lf 1044926379994693654) (lf 68726792233005) (lf 68726792233005)) (lf 9372080980121890029592)) (node (node (lf 89462576903014139050622984) (lf 141296639623180) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6375989323) (lf 1098953083654127624) (lf 6375989323) (lf 6375989323)) (node (lf 140204310323415) (lf 7248166938) (lf 140204310323415) (lf 140204310323415)) (lf 9371783745845017919518))) (node (node (node (lf 110512261243017) (lf 8855401021365870575662) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443187381) (lf 111061479538714) (lf 16443187381) (lf 16443187381)) (node (lf 52232909905947) (lf 9002920912068589207564) (lf 52232909905947) (lf 52232909905947)) (node (lf 3358987) (lf 891803991187963942) (lf 3358987) (lf 3358987))) (node (node (lf 1745049) (lf 8855355999663247949896) (lf 1745049) (lf 1745049)) (node (lf 4228341807) (lf 127554154201138) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 9002902898769591320590) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 9076897071433748742214) (lf 3449251) (lf 3449251))) (node (node (lf 999903581619609742) (lf 9298276023513268551766) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107668906183) (lf 7305541231908302716936) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584194609) (lf 108858899480598) (lf 7584194609) (lf 7584194609)) (lf 8043555121041219354652)) (node (node (lf 8560118009301034107016) (lf 141296773808142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448841) (lf 9076897037348888281096) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554793) (lf 1126010965704917018) (lf 136905775554793) (lf 136905775554793)) (lf 9150666011339979096094))) (node (node (node (lf 42333143965709) (lf 9298140896832749518900) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322663) (lf 141304022384666) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369947) (lf 909805195020648462) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 1125991174495682598) (lf 3359007) (lf 3359007))) (node (node (lf 1253401) (lf 9372062992111659581512) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 1098987171535028294) (lf 516145) (lf 516145)) (node (lf 15638257831) (lf 9076842997451894620174) (lf 15638257831) (lf 15638257831)) (node (lf 7600770206279531741200) (lf 9224480033421971603530) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 99517413531813) (lf 17247862817) (lf 99517413531813) (lf 99517413531813)) (node (lf 49483258355722) (lf 747672307484508168) (lf 49483258355722) (lf 49483258355722)) (node (lf 68177573347380) (lf 1099005860212703254) (lf 68177573347380) (lf 68177573347380)) (lf 8043681221830785957916)) (node (node (lf 12684992653) (lf 1044913185855119374) (lf 12684992653) (lf 12684992653)) (node (lf 5772050515) (lf 891789696731103244) (lf 5772050515) (lf 5772050515)) (node (lf 68177976049722) (lf 747687701452734500) (lf 68177976049722) (lf 68177976049722)) (lf 9298059825442386935848))) (node (node (node (lf 43432789811215) (lf 9371873831031705026614) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 1098968479837356068) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 1107963581577773070) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 1044946171204288562) (lf 3440961) (lf 3440961))) (node (node (lf 50031738707979) (lf 9150666036628746534988) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105505) (lf 1157562556744679498) (lf 2105505) (lf 2105505)) (node (lf 128108608430249) (lf 135247849275414) (lf 128108608430249) (lf 128108608430249)) (lf 9298275985030361579536)) (node (node (lf 127005875364007) (lf 1157536164036034568) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315496973) (lf 738665109035188232) (lf 7315496973) (lf 7315496973)) (node (lf 69827109511255) (lf 1098968476816801818) (lf 69827109511255) (lf 69827109511255)) (lf 8043564129339985739806)) (node (node (lf 855780697969049742) (lf 10804936726) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 65427317907539) (lf 1098955282677186572) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672658288700) (lf 7453376408669798318116) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9372026945722454507560)))) (node (node (node (node (lf 1122313) (lf 9372080991117006307372) (lf 1122313) (lf 1122313)) (node (lf 3892740147) (lf 137449758998550) (lf 3892740147) (lf 3892740147)) (node (lf 5973286937) (lf 1098955282677383180) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 1107975676206350372) (lf 1056893) (lf 1056893))) (node (node (lf 82208726765350394861289480) (lf 8043708259921224646714) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094009373) (lf 1098969579348983846) (lf 4094009373) (lf 4094009373)) (node (lf 1056857) (lf 891790796242960398) (lf 1056857) (lf 1056857)) (node (lf 3473761) (lf 9076707920249398837318) (lf 3473761) (lf 3473761))) (node (node (lf 34636696870927) (lf 9298140914424935563348) (lf 34636696870927) (lf 34636696870927)) (node (lf 126457663258823) (lf 137449758998636) (lf 126457663258823) (lf 126457663258823)) (node (lf 68177036410924) (lf 1125991174495322134) (lf 68177036410924) (lf 68177036410924)) (lf 6862900449926877265948)) (node (node (lf 101716168335525) (lf 88520081686540) (lf 101716168335525) (lf 101716168335525)) (node (lf 6375989263) (lf 909801897023062024) (lf 6375989263) (lf 6375989263)) (node (lf 9372063017957968232630) (lf 909835981346619418) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 9298077834343338311710))) (node (node (node (lf 109962438312073) (lf 9298276001523035996206) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 17247649818) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 76973062373388) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490065) (lf 9076689888258703278118) (lf 3490065) (lf 3490065))) (node (node (lf 12147990681) (lf 8855365006862502707272) (lf 12147990681) (lf 12147990681)) (node (lf 8523341879) (lf 134151224066098) (lf 8523341879) (lf 8523341879)) (node (lf 1712289) (lf 8560199055398266290190) (lf 1712289) (lf 1712289)) (node (lf 3416479) (lf 1098989367538106442) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 9298239996915272777818) (lf 270361) (lf 270361)) (node (lf 128107668906121) (lf 630578721870413832) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753663295664) (lf 111056177938454) (lf 140753663295664) (lf 140753663295664)) (lf 6863008536317934354460)) (node (node (lf 1523886) (lf 747686058359308302) (lf 1523886) (lf 1523886)) (node (lf 7583965201) (lf 639588116256112652) (lf 7583965201) (lf 7583965201)) (node (lf 136905641238745) (lf 135247849734170) (lf 136905641238745) (lf 136905641238745)) (lf 7379517376979811090472))) (node (node (node (lf 112710479126669) (lf 9372062981116543303732) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252279746726) (lf 141298250432548) (lf 135252279746726) (lf 135252279746726)) (node (lf 6241820701) (lf 1098956382188781582) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 1107976775717978150) (lf 3457321) (lf 3457321))) (node (node (lf 10330573028833030774792) (lf 9150512914241415659596) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564857) (lf 1126008769299300422) (lf 1564857) (lf 1564857)) (node (lf 1108013067185733798) (lf 9076897040647423164430) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 7379454313390888255504) (lf 134148204101714) (lf 7379454313390888255504) (lf 7379454313390888255504))) (node (node (lf 98967590600869) (lf 1157502079175065608) (lf 98967590600869) (lf 98967590600869)) (node (lf 14631403723) (lf 1044909887320145928) (lf 14631403723) (lf 14631403723)) (node (lf 139104933028021) (lf 135247849947158) (lf 139104933028021) (lf 139104933028021)) (lf 9150566931048665137180)) (node (node (lf 3288719375) (lf 141296774512654) (lf 3288719375) (lf 3288719375)) (node (lf 5973385299) (lf 76973061881868) (lf 5973385299) (lf 5973385299)) (node (lf 138005018534075) (lf 8560036937906308562980) (lf 138005018534075) (lf 138005018534075)) (lf 9371864816135868874792))) (node (node (node (lf 43433863536651) (lf 9150548930943806783542) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622837) (lf 1125990077601628196) (lf 16711622837) (lf 16711622837)) (node (lf 6376054863) (lf 7453223274187839537166) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1126010965704917042) (lf 3547567) (lf 3547567))) (node (node (lf 405355854179819530) (lf 9372062994310682837068) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 5704851461) (lf 17247862866) (lf 5704851461) (lf 5704851461)) (node (lf 136905372803241) (lf 891802890870751254) (lf 136905372803241) (lf 136905372803241)) (lf 8043483061248158040088)) (node (node (lf 126456052383911) (lf 1157552656710696968) (lf 126456052383911) (lf 126456052383911)) (node (lf 120960239378634) (lf 738665112927502344) (lf 120960239378634) (lf 120960239378634)) (node (lf 69277286588502) (lf 891803990382395418) (lf 69277286588502) (lf 69277286588502)) (lf 7379517371482252951582)) (node (node (lf 3288703017) (lf 111055640731670) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 738667310205927436) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245757) (lf 9002902910864219226148) (lf 139105067245757) (lf 139105067245757)) (lf 8043618180232095678508)))) (node (node (node (node (lf 40134926016521) (lf 9297996778346138517550) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864371) (lf 91270269943834) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885015) (lf 891789697536802828) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 909818389160411174) (lf 2105597) (lf 2105597))) (node (node (lf 79724190736521) (lf 9298122885732774887482) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 1125991177113255974) (lf 12685107373) (lf 12685107373)) (node (lf 1827033) (lf 78072573739022) (lf 1827033) (lf 1827033)) (node (lf 3408241) (lf 1107994367903809606) (lf 3408241) (lf 3408241))) (node (node (lf 52228882882575) (lf 9372026969911710318676) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416071) (lf 1157562559563251828) (lf 5436416071) (lf 5436416071)) (node (lf 8523472943) (lf 127550328553494) (lf 8523472943) (lf 8523472943)) (lf 8043492070646436053020)) (node (node (lf 128105521160359) (lf 88520081948684) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 1044909887320637448) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 1098987168514752538) (lf 2039929) (lf 2039929)) (lf 8043735266125826129950))) (node (node (node (lf 5033271307) (lf 8043618184630142189620) (lf 5033271307) (lf 5033271307)) (node (lf 34638307680295) (lf 10805411866) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967399051466) (lf 1098955282677858316) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3424537) (lf 909818391442309158) (lf 3424537) (lf 3424537))) (node (node (lf 116560313417880) (lf 9150539933640156676168) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325111) (lf 137449758998578) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 9224281842053018107918) (lf 1990887) (lf 1990887)) (node (lf 3359103) (lf 9003056054142271029322) (lf 3359103) (lf 3359103))) (node (node (lf 1319065) (lf 9372081016405773746266) (lf 1319065) (lf 1319065)) (node (lf 1044953874766045320) (lf 6051171642093026263048) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16846348531) (lf 1107996566926999574) (lf 16846348531) (lf 16846348531)) (lf 7379535384781250838556)) (node (node (lf 59926403915789) (lf 891790796242821134) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 8559928838321111941132) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302006923448) (lf 1108013059601661978) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7600896320263237877800))) (node (node (node (lf 112160656195725) (lf 7896107283534492270646) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655833) (lf 909817295487451172) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 747675606019424270) (lf 14832853205) (lf 14832853205)) (node (lf 3359023) (lf 909835981346619442) (lf 3359023) (lf 3359023))) (node (node (lf 972878685320454280) (lf 9150539935839179931724) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 1044946175029739594) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 91262015455254) (lf 62129453998121) (lf 62129453998121)) (node (lf 7896107262643771342864) (lf 9076897090125446414440) (lf 7896107262643771342864) (lf 7896107262643771342864))) (node (node (lf 1368103) (lf 88519813054472) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 738665108095582216) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104664461493) (lf 1126035154961088534) (lf 139104664461493) (lf 139104664461493)) (lf 9372062967922403770396)) (node (node (lf 11142112670088899641358) (lf 1157560353694859278) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7852433491) (lf 738667307118837772) (lf 7852433491) (lf 7852433491)) (node (lf 1135045111048782010) (lf 9224119724561060380708) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 9298086847040151207976))) (node (node (node (lf 2877899257575297376266) (lf 9298140897932261146678) (lf 2877899257575297376266) (lf 2877899257575297376266)) (node (lf 34638576115739) (lf 891803996489564198) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523603999) (lf 9002749776382260445198) (lf 8523603999) (lf 8523603999)) (node (lf 3391821) (lf 135247849734194) (lf 3391821) (lf 3391821))) (node (node (lf 51129237069837) (lf 8855401038958056620110) (lf 51129237069837) (lf 51129237069837)) (node (lf 5637734404) (lf 141303753916498) (lf 5637734404) (lf 5637734404)) (node (lf 9150666052579048063144) (lf 90167201529878) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7379454317788934766616)) (node (node (lf 57727112241189) (lf 1157559253780561928) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960038027404) (lf 7453232278088559411208) (lf 120960038027404) (lf 120960038027404)) (node (lf 140204444672243) (lf 91266713174042) (lf 140204444672243) (lf 140204444672243)) (lf 7379535385880762466334)) (node (node (lf 7583703081) (lf 10805198870) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415303) (lf 7453232280287582666764) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523833463) (lf 8560199067492894195748) (lf 8523833463) (lf 8523833463)) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 81924) (lf 8855392013067104190508) (lf 81924) (lf 81924)) (node (lf 16174686383) (lf 17247862806) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 9076545758776975998988) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889919) (lf 1044925280483426340) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 95668115996815) (lf 9372080996614564446262) (lf 95668115996815) (lf 95668115996815)) (node (lf 137451705696443) (lf 1157536166049300518) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038159) (lf 7453232281387094294542) (lf 14967038159) (lf 14967038159)) (node (lf 3359067) (lf 135247849947186) (lf 3359067) (lf 3359067))) (node (node (lf 12684861581) (lf 9150666037728258162766) (lf 12684861581) (lf 12684861581)) (node (lf 5235081287) (lf 1157560359734657128) (lf 5235081287) (lf 5235081287)) (node (lf 68727060930637) (lf 891803990382395414) (lf 68727060930637) (lf 68727060930637)) (lf 7896107267041817853976)) (node (node (lf 57727112224777) (lf 725157614727577612) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465167) (lf 909801896485994504) (lf 5436465167) (lf 5436465167)) (node (lf 136905775308983) (lf 111055640870938) (lf 136905775308983) (lf 136905775308983)) (lf 8855274911780210950174))) (node (node (node (lf 92919001391241) (lf 9298077843139431333934) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136868) (lf 108862456250394) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626206978123) (lf 909804096046317580) (lf 67626206978123) (lf 67626206978123)) (node (lf 3482023) (lf 1107976775717503014) (lf 3482023) (lf 3482023))) (node (node (lf 7674638256168252833928) (lf 9371927876426256826426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091053) (lf 141300800766002) (lf 16980091053) (lf 16980091053)) (node (lf 1810641) (lf 891790797048430606) (lf 1810641) (lf 1810641)) (node (lf 3375481) (lf 1098987168515063878) (lf 3375481) (lf 3375481))) (node (node (lf 122056529404046) (lf 9150666042126304673878) (lf 122056529404046) (lf 122056529404046)) (node (lf 7047094345) (lf 630578716367486984) (lf 7047094345) (lf 7047094345)) (node (lf 1974385) (lf 909835981346619414) (lf 1974385) (lf 1974385)) (lf 6862945485923151052828)) (node (node (lf 6789194545579406164104) (lf 1157559254048997388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465225) (lf 9076842994153359736840) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 111057922768922) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9150566932148176764958))) (node (node (node (lf 1155085) (lf 8855392017465150701620) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 135250735710234) (lf 65424633159703) (lf 65424633159703)) (node (lf 137453853434058) (lf 747675606019391502) (lf 137453853434058) (lf 137453853434058)) (node (lf 3440925) (lf 91266713534502) (lf 3440925) (lf 3440925))) (node (node (lf 47281013456919) (lf 9150666034429723279432) (lf 47281013456919) (lf 47281013456919)) (node (lf 12819226783) (lf 141300532396102) (lf 12819226783) (lf 12819226783)) (node (lf 134155989721252) (lf 1125977980356149262) (lf 134155989721252) (lf 134155989721252)) (node (lf 6862891436130552741904) (lf 1126010965705195594) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 24191940468740) (lf 10805583894) (lf 24191940468740) (lf 24191940468740)) (node (lf 49483258363979) (lf 9002650693891923230728) (lf 49483258363979) (lf 49483258363979)) (node (lf 66528305913909) (lf 135247849734166) (lf 66528305913909) (lf 66528305913909)) (lf 9150422815860589019164)) (node (node (lf 11879686285) (lf 1157536164438687758) (lf 11879686285) (lf 11879686285)) (node (lf 16174948497) (lf 738667307118805004) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 1108019656671526938) (lf 68727731871803) (lf 68727731871803)) (lf 7822320299542938452008))) (node (node (node (lf 25839664226315) (lf 7896134305132256542774) (lf 25839664226315) (lf 25839664226315)) (node (lf 8120639513) (lf 1157552658589745188) (lf 8120639513) (lf 8120639513)) (node (lf 16980353229) (lf 1044913185855062030) (lf 16980353229) (lf 16980353229)) (node (lf 3506491) (lf 1107994367903711282) (lf 3506491) (lf 3506491))) (node (node (lf 32437673615371) (lf 8855419052257054507084) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105529) (lf 1157559258209747018) (lf 2105529) (lf 2105529)) (node (lf 65977744687144) (lf 127550328356886) (lf 65977744687144) (lf 65977744687144)) (lf 9371927853336512643088)) (node (node (lf 3624255527) (lf 141296371384328) (lf 3624255527) (lf 3624255527)) (node (lf 7315529805) (lf 1098953083653931016) (lf 7315529805) (lf 7315529805)) (node (lf 9298262528114529304756) (lf 90165456699418) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6862963501421172195358)) (node (node (lf 11745419407) (lf 141298250317846) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 76971317084172) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 1098968476816916516) (lf 68727329366109) (lf 68727329366109)) (lf 8855419032465845207080)))) (node (node (node (node (lf 2483134469) (lf 9372026947921477763116) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 135250735710230) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901717) (lf 76971317280780) (lf 8120901717) (lf 8120901717)) (node (lf 1153061708849987774) (lf 1125990074984054820) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1187857) (lf 9298077849736501100602) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 1157552658723962918) (lf 8389107771) (lf 8389107771)) (node (lf 761945) (lf 9002758783581515202574) (lf 761945) (lf 761945)) (node (lf 3375457) (lf 8560199086184591867974) (lf 3375457) (lf 3375457))) (node (node (lf 17044242358287) (lf 9372062995410194464846) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007486189767) (lf 141303619682412) (lf 127007486189767) (lf 127007486189767)) (node (lf 68177238007884) (lf 91266713174038) (lf 68177238007884) (lf 68177238007884)) (lf 6346391615862070296604)) (node (node (lf 89464347826477860678582280) (lf 738678858970333196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302214671) (lf 891787498513547272) (lf 5302214671) (lf 5302214671)) (node (lf 140204310323383) (lf 134148203626522) (lf 140204310323383) (lf 140204310323383)) (lf 7822320294045380313118))) (node (node (node (lf 92369178460297) (lf 9150548926545760272430) (lf 92369178460297) (lf 92369178460297)) (node (lf 12685058213) (lf 111059332055066) (lf 12685058213) (lf 12685058213)) (node (lf 67626072694859) (lf 9076707888363561631756) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408145) (lf 8560181054193896308774) (lf 3408145) (lf 3408145))) (node (node (lf 1482909) (lf 9150503904843137646664) (lf 1482909) (lf 1482909)) (node (lf 4228341791) (lf 141302814277682) (lf 4228341791) (lf 4228341791)) (node (lf 2105561) (lf 9076689875064563744782) (lf 2105561) (lf 2105561)) (node (lf 3506553) (lf 9224480031222948347974) (lf 3506553) (lf 3506553))) (node (node (lf 1318945) (lf 9372062999808240975958) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 7453115184498247565320) (lf 119310502125705) (lf 119310502125705)) (node (lf 111225898279994892218925104) (lf 1098987168514752534) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9371720694350722990108)) (node (node (lf 12550791341) (lf 88520215707662) (lf 12550791341) (lf 12550791341)) (node (lf 7583965261) (lf 639588114377064460) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554777) (lf 127550328815642) (lf 136905775554777) (lf 136905775554777)) (lf 9372026940224896368670))) (node (node (node (lf 42334217707533) (lf 9371927873127721943092) (lf 42334217707533) (lf 42334217707533)) (node (lf 104465954168998) (lf 747687708901818404) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241869853) (lf 78070828679182) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 1044926380263669798) (lf 3490079) (lf 3490079))) (node (node (lf 31337759301641) (lf 9372081006510169096264) (lf 31337759301641) (lf 31337759301641)) (node (lf 1056831) (lf 1157559257941311558) (lf 1056831) (lf 1056831)) (node (lf 16577781959) (lf 1098956382189486094) (lf 16577781959) (lf 16577781959)) (node (lf 7895918111459421437968) (lf 127550597431378) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 125905692598437) (lf 141303619682337) (lf 125905692598437) (lf 125905692598437)) (node (lf 120410416455883) (lf 891787497707847688) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664576213) (lf 1108013059601661974) (lf 139104664576213) (lf 139104664576213)) (lf 9371846795140289593372)) (node (node (lf 846773498580074636) (lf 1044923633766301710) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6040485971) (lf 909804095509020684) (lf 6040485971) (lf 6040485971)) (node (lf 69277487677498) (lf 7305658340891777351716) (lf 69277487677498) (lf 69277487677498)) (lf 9371846801737359360040))) (node (node (node (lf 43433863553039) (lf 9371900852629469298742) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 1157559255659610148) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 6125057700878335901710) (lf 6376087631) (lf 6376087631)) (node (lf 3473729) (lf 111057922768946) (lf 3473729) (lf 3473729))) (node (node (lf 261225272941174794) (lf 9298239989218691383372) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 9445588753034933305504) (lf 127554154201170) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136904835899593) (lf 137447140966422) (lf 136904835899593) (lf 136904835899593)) (lf 9372080975723843518480)) (node (node (lf 100067236446375) (lf 88519813513224) (lf 100067236446375) (lf 100067236446375)) (node (lf 100344827939109294114947084) (lf 7305649318299359805448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69827109511223) (lf 1107975676205760538) (lf 69827109511223) (lf 69827109511223)) (lf 6862999530218191224862)) (node (node (lf 3288719405) (lf 17247387670) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470487) (lf 1107962482066145292) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672121417788) (lf 891802891676336164) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9372062974519473537064)))) (node (node (node (node (lf 13745036271621) (lf 7896026214343152943150) (lf 13745036271621) (lf 13745036271621)) (node (lf 3892756531) (lf 141304022384662) (lf 3892756531) (lf 3892756531)) (node (lf 8120901657) (lf 1107962482066341900) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 1125990074984267812) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849072140) (lf 9150512904345811009594) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 1157559255793827878) (lf 8389107757) (lf 8389107757)) (node (lf 729121) (lf 909805195020877838) (lf 729121) (lf 729121)) (node (lf 3490145) (lf 1044943972181098566) (lf 3490145) (lf 3490145))) (node (node (lf 52228882915343) (lf 9371927890719907987540) (lf 52228882915343) (lf 52228882915343)) (node (lf 126458200129735) (lf 141304022384748) (lf 126458200129735) (lf 126458200129735)) (node (lf 8523751503) (lf 108856349179926) (lf 8523751503) (lf 8523751503)) (lf 7379409283991684235292)) (node (node (lf 92919941079177) (lf 891801246301208588) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300615) (lf 909801898767892488) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150697582724241866934) (lf 108857154650138) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 9371864810638310735902))) (node (node (node (lf 900812294652559497) (lf 9372062977818008420398) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772796967) (lf 127554154201114) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1098955282677645324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 9224263840848648126502) (lf 3522833) (lf 3522833))) (node (node (lf 14295474329) (lf 9150512912042392404040) (lf 14295474329) (lf 14295474329)) (node (lf 4228243487) (lf 141303619682354) (lf 4228243487) (lf 4228243487)) (node (lf 9445732885817342951584) (lf 909805197302775822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3441021) (lf 1107996566927065162) (lf 3441021) (lf 3441021))) (node (node (lf 270353) (lf 9372026973210245202010) (lf 270353) (lf 270353)) (node (lf 1044953874766045382) (lf 9002641686692668473352) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1153054011328954544) (lf 1044946171204288534) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7896026204447548293148)) (node (node (lf 1417261) (lf 1157516373229092878) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 7305550241306580729868) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238713) (lf 137447141425178) (lf 136905641238713) (lf 136905641238713)) (lf 7896026211044618059816))) (node (node (node (lf 112711552868493) (lf 9372080995515052818484) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 891802896977936420) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369933) (lf 1107963581577740302) (lf 8389369933) (lf 8389369933)) (node (lf 3506473) (lf 9076897053841562697766) (lf 3506473) (lf 3506473))) (node (node (lf 12416393353) (lf 9298086866831360507980) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 1157562556476244038) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 9224470993237368012814) (lf 1908841) (lf 1908841)) (node (lf 6715425569931664982032) (lf 137447141638226) (lf 6715425569931664982032) (lf 6715425569931664982032))) (node (node (lf 125355869667493) (lf 725157614459142152) (lf 125355869667493) (lf 125355869667493)) (node (lf 14631420107) (lf 74774038626312) (lf 14631420107) (lf 14631420107)) (node (lf 136905641205941) (lf 137447141638166) (lf 136905641205941) (lf 136905641205941)) (lf 9298140883638609985564)) (node (node (lf 4228243495) (lf 1098966829294845966) (lf 4228243495) (lf 4228243495)) (node (lf 64327403610195) (lf 1098955282677153804) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144052860663513306) (lf 747687705345048612) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 7896134297435675148328))) (node (node (node (lf 43433863667727) (lf 9298122883533751631926) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 1157562554194542628) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 738668409717555214) (lf 8523604055) (lf 8523604055)) (node (lf 3424585) (lf 127550328815666) (lf 3424585) (lf 3424585))) (node (node (lf 405355854314037258) (lf 9372081008709192351820) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 5704884229) (lf 134151224066130) (lf 5704884229) (lf 5704884229)) (node (lf 132506789159081) (lf 909817289648668694) (lf 132506789159081) (lf 132506789159081)) (lf 6862900447727854010392)) (node (node (lf 126456052433063) (lf 88519813726216) (lf 126456052433063) (lf 126456052433063)) (node (lf 990906280989769868) (lf 9002749773083725561864) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69277286588470) (lf 909818389160312858) (lf 69277286588470) (lf 69277286588470)) (lf 7896026205547059920926)) (node (node (lf 3288702993) (lf 111061479538710) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907479) (lf 8560027917512914272268) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609606779068) (lf 9076689887159191650340) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9371783753541599313964)))) (node (node (node (node (lf 40134926082057) (lf 9371783754641110941742) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834789) (lf 141298384551962) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384921) (lf 8560181039900245147660) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 91264968441894) (lf 2105593) (lf 2105593))) (node (node (lf 97316511015049) (lf 9371909862027747311674) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091067) (lf 1157562554328760358) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 1098956382189010958) (lf 1827025) (lf 1827025)) (node (lf 3441009) (lf 1044943972449714246) (lf 3441009) (lf 3441009))) (node (node (lf 52231030431767) (lf 9372062998708729348180) (lf 52231030431767) (lf 52231030431767)) (node (lf 7047028807) (lf 1126035157578367094) (lf 7047028807) (lf 7047028807)) (node (lf 8456634446) (lf 7248166934) (lf 8456634446) (lf 8456634446)) (lf 8855148809891132719132)) (node (node (lf 128104447402121) (lf 141296640081932) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439694991) (lf 74774039117832) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440393833) (lf 1107994367903711258) (lf 66528440393833) (lf 66528440393833)) (lf 8855392005370522796062))) (node (node (node (lf 1812062219) (lf 8855337974269622157364) (lf 1812062219) (lf 1812062219)) (node (lf 34638307680279) (lf 8657928218) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060556427466) (lf 1107962482066817036) (lf 122060556427466) (lf 122060556427466)) (node (lf 3473689) (lf 9002920926362240368678) (lf 3473689) (lf 3473689))) (node (node (lf 30238650343447) (lf 8855401035659521736776) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325103) (lf 141304022384690) (lf 12819325103) (lf 12819325103)) (node (lf 16242229476) (lf 1044913185855520782) (lf 16242229476) (lf 16242229476)) (node (lf 3383707) (lf 9076843030437243453514) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 9298276037806919712880) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 6124958618387998687240) (lf 1663051) (lf 1663051)) (node (lf 137455464251635) (lf 1126010965704917014) (lf 137455464251635) (lf 137455464251635)) (lf 7822257242551085383708)) (node (node (lf 11068316686594672459788) (lf 891801246435426318) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432137) (lf 639588120148426764) (lf 14027432137) (lf 14027432137)) (node (lf 9445854496202495295672) (lf 1126027458379579418) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8043618178033072422952))) (node (node (node (lf 112161729937549) (lf 9371846809433940754486) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825639449) (lf 1157536165915082788) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 78068681228302) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 108857154650162) (lf 3391797) (lf 3391797))) (node (node (lf 32437673631771) (lf 9371900864724097204300) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 1157552661139882058) (lf 1548449) (lf 1548449)) (node (lf 66527500509225) (lf 3355656214) (lf 66527500509225) (lf 66527500509225)) (lf 9298077826646756917264)) (node (node (lf 30239724216359) (lf 738678858701897736) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315497035) (lf 909801896485797896) (lf 7315497035) (lf 7315497035)) (node (lf 9298276040563618513108) (lf 747687700647411738) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 9372080982320913285148)) (node (node (lf 11879702695) (lf 1125977980355747854) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262711230546) (lf 747674506507796492) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144052310303523002) (lf 891802890870865956) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 9150539916047970631720))) (node (node (node (lf 351306061715726346) (lf 9150666024534118629430) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 67623924949019) (lf 1157533967026012198) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070935) (lf 9076536752677232869390) (lf 14967070935) (lf 14967070935)) (node (lf 3391829) (lf 127550597431346) (lf 3391829) (lf 3391829))) (node (node (lf 10478020867438799962124) (lf 9150548944137946316878) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5637767172) (lf 141304022384722) (lf 5637767172) (lf 5637767172)) (node (lf 8855486620552901755048) (lf 1098968476816801814) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 6715425574329711493144)) (node (node (lf 57727649128487) (lf 1107974028146950152) (lf 57727649128487) (lf 57727649128487)) (node (lf 120960239378572) (lf 747672310437429256) (lf 120960239378572) (lf 120960239378572)) (node (lf 136905775538391) (lf 1098969576328445978) (lf 136905775538391) (lf 136905775538391)) (lf 7527109338470707314718)) (node (node (lf 7583703057) (lf 17247649814) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568621101254) (lf 747674509460684812) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8523833439) (lf 909817291930681380) (lf 8523833439) (lf 8523833439)) (lf 9298077842039919706156))))) (node (node (node (node (node (lf 872488965) (lf 9371909854331165917228) (lf 872488965) (lf 872488965)) (node (lf 11879686313) (lf 134151224066070) (lf 11879686313) (lf 11879686313)) (node (lf 5973401673) (lf 9224119711366920847372) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118619870) (lf 90167201906724) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 113260302041231) (lf 8043681238323460374586) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124085) (lf 91270270304294) (lf 4094124085) (lf 4094124085)) (node (lf 17114587343) (lf 747675608972312590) (lf 17114587343) (lf 17114587343)) (node (lf 3391835) (lf 137447141638194) (lf 3391835) (lf 3391835))) (node (node (lf 14832345229) (lf 9298239990318203011150) (lf 14832345229) (lf 14832345229)) (node (lf 5771952199) (lf 1126027460996972648) (lf 5771952199) (lf 5771952199)) (node (lf 68727060930605) (lf 909818389160312854) (lf 68727060930605) (lf 68727060930605)) (lf 9371864807339775852568)) (node (node (lf 57727649128457) (lf 88520081457164) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 74772294025224) (lf 5302214727) (lf 5302214727)) (node (lf 140204310421719) (lf 5503336474) (lf 140204310421719) (lf 140204310421719)) (lf 9150422816960100646942))) (node (node (node (lf 110511187435657) (lf 7896134300734210031662) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622757) (lf 108860308766746) (lf 12416622757) (lf 12416622757)) (node (lf 52232909905995) (lf 8560199054298754662412) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 1125991174495420454) (lf 3514795) (lf 3514795))) (node (node (lf 1286297) (lf 9150666026733141884986) (lf 1286297) (lf 1286297)) (node (lf 16980091037) (lf 10805198898) (lf 16980091037) (lf 16980091037)) (node (lf 2105565) (lf 8560181040999756775438) (lf 2105565) (lf 2105565)) (node (lf 3408249) (lf 1107994367904022598) (lf 3408249) (lf 3408249))) (node (node (lf 122058542678175) (lf 9298239994716249522262) (lf 122058542678175) (lf 122058542678175)) (node (lf 7047028745) (lf 6124949611188743929864) (lf 7047028745) (lf 7047028745)) (node (lf 7584194665) (lf 108857154650134) (lf 7584194665) (lf 7584194665)) (lf 8043537106642709839900)) (node (node (lf 8560118009301034123428) (lf 1107974028415385612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965263) (lf 9224416946743304585224) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 1098989367538040858) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9298140884738121613342))) (node (node (node (lf 42332338626571) (lf 8855419039062914973748) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104730989123407757334) (lf 141303753916442) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 78068681195534) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 1098969576328806438) (lf 3473693) (lf 3473693))) (node (node (lf 387339256781275159) (lf 9298239987019668127816) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 17114325167) (lf 1157552660871446598) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 1044913186124136462) (lf 16577798375) (lf 16577798375)) (node (lf 8043483056850111528976) (lf 9076897073632771997770) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 28589986979844) (lf 141300800765985) (lf 28589986979844) (lf 28589986979844)) (node (lf 42886054371338) (lf 74768535699464) (lf 42886054371338) (lf 42886054371338)) (node (lf 68727329169461) (lf 137447141425174) (lf 68727329169461) (lf 68727329169461)) (lf 9297996768450533867548)) (node (node (lf 12684992677) (lf 88520216166414) (lf 12684992677) (lf 12684992677)) (node (lf 50033618231379) (lf 747674506507763724) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827243499579) (lf 1126034055449444378) (lf 69827243499579) (lf 69827243499579)) (lf 7896107275837910876200))) (node (node (node (lf 43431850270731) (lf 8855364996966898057270) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416639157) (lf 90170758889508) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 78072573542414) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 1126008766681628722) (lf 3375425) (lf 3375425))) (node (node (lf 50029859659787) (lf 9298140910026889052236) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 1157560357721391178) (lf 1450145) (lf 1450145)) (node (lf 136904835915977) (lf 7247970326) (lf 136904835915977) (lf 136904835915977)) (lf 9150666003643397701648)) (node (node (lf 100617059377319) (lf 891801246032773128) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448781) (lf 1107960283042889736) (lf 5436448781) (lf 5436448781)) (node (lf 9298276040562678857908) (lf 1044925280483049498) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043555122140730982430)) (node (node (lf 12819226767) (lf 91270269943830) (lf 12819226767) (lf 12819226767)) (node (lf 48934106587159) (lf 1044912086343434252) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366077) (lf 1107975676205875236) (lf 68727329366077) (lf 68727329366077)) (lf 9371927866530652176424)))) (node (node (node (node (lf 106501) (lf 9298276000423524368428) (lf 106501) (lf 106501)) (node (lf 31889461510195) (lf 141303753916438) (lf 31889461510195) (lf 31889461510195)) (node (lf 5973385241) (lf 1044912086343630860) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 1044925280752042020) (lf 2105473) (lf 2105473))) (node (node (lf 9346855575561) (lf 9371864826031473524794) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 91270270517286) (lf 4094074909) (lf 4094074909)) (node (lf 761937) (lf 9076545759876487626766) (lf 761937) (lf 761937)) (node (lf 3408225) (lf 909835983628353606) (lf 3408225) (lf 3408225))) (node (node (lf 34636696870935) (lf 9372081009808703979598) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023109831) (lf 135250735710316) (lf 127008023109831) (lf 127008023109831)) (node (lf 68177238007852) (lf 1098969576328445974) (lf 68177238007852) (lf 68177238007852)) (lf 6641539521041959993372)) (node (node (lf 89464347826477860678565896) (lf 1157515273583230988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6375989319) (lf 891787500258377736) (lf 6375989319) (lf 6375989319)) (node (lf 9372063017957968363734) (lf 135247849472026) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7896107270340352737310))) (node (node (node (lf 109961364504713) (lf 9371909855430677545006) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443154597) (lf 141300800765978) (lf 16443154597) (lf 16443154597)) (node (lf 50033349713947) (lf 9224281840953506480140) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 891803992932794406) (lf 3440913) (lf 3440913))) (node (node (lf 1745053) (lf 9298077857433082495048) (lf 1745053) (lf 1745053)) (node (lf 8523341883) (lf 10805411890) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 9224263827654508593166) (lf 1777825) (lf 1777825)) (node (lf 3539321) (lf 1044946171204354122) (lf 3539321) (lf 3539321))) (node (node (lf 270367) (lf 9372081014206750490710) (lf 270367) (lf 270367)) (node (lf 128106595147913) (lf 630578720125583368) (lf 128106595147913) (lf 128106595147913)) (node (lf 140753663492304) (lf 1107994367903711254) (lf 140753663492304) (lf 140753663492304)) (lf 6862972507520915324956)) (node (node (lf 1425580) (lf 738678859104550926) (lf 1425580) (lf 1425580)) (node (lf 7583965257) (lf 639588114645499916) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554745) (lf 7248429082) (lf 136905775554745) (lf 136905775554745)) (lf 9298275992726942973982))) (node (node (node (lf 2804103266384421666820) (lf 9298239976024551850036) (lf 2804103266384421666820) (lf 2804103266384421666820)) (node (lf 1107989974287311014) (lf 1157516374705487908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241820749) (lf 1044913185855029262) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 9076843010646034153510) (lf 3522847) (lf 3522847))) (node (node (lf 10330573028833030774806) (lf 7822347340931912024140) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 96718788214909369626001440) (lf 1107994370789785670) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781927) (lf 1107963581578444814) (lf 16577781927) (lf 16577781927)) (node (lf 8043492064049366286352) (lf 1099005860212703314) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 125906229469349) (lf 141303753916449) (lf 125906229469349) (lf 125906229469349)) (node (lf 119860593524939) (lf 909801896485765128) (lf 119860593524939) (lf 119860593524939)) (node (lf 134706483601589) (lf 1126027458379579414) (lf 134706483601589) (lf 134706483601589)) (lf 9371864809538799108124)) (node (node (lf 1433647) (lf 1157552657113350158) (lf 1433647) (lf 1433647)) (node (lf 6040502355) (lf 76971317051404) (lf 6040502355) (lf 6040502355)) (node (lf 140204713140443) (lf 7453232293481722200100) (lf 140204713140443) (lf 140204713140443)) (lf 8855355982071061905448))) (node (node (node (lf 25840603750411) (lf 8043744286519220420662) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622761) (lf 1107975679092113444) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 738668407570071566) (lf 8523604059) (lf 8523604059)) (node (lf 3506497) (lf 1098989367538040882) (lf 3506497) (lf 3506497))) (node (node (lf 405340461017030666) (lf 9372026965513663807564) (lf 405340461017030666) (lf 405340461017030666)) (node (lf 5704884297) (lf 141302814277714) (lf 5704884297) (lf 5704884297)) (node (lf 128108474212521) (lf 747687700647411734) (lf 128108474212521) (lf 128108474212521)) (lf 5829873772398985314328)) (node (node (lf 1035927981531660455) (lf 141296371646472) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912724082829) (lf 738665111182671880) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528440148023) (lf 1125990074983677978) (lf 66528440148023) (lf 66528440148023)) (lf 8043591150937750011934)) (node (node (lf 3288719377) (lf 108862456250390) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 7305649320498383061004) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792886373586534460) (lf 8560181053094384680996) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9372080988917983051816)))) (node (node (node (node (lf 22541666230281) (lf 9150404811357684154414) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 90170758299674) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 1125976880844259340) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 9076897052742051069988) (lf 1056881) (lf 1056881))) (node (node (lf 82209907429036952849072136) (lf 8043735281518988918842) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 1107976778603741222) (lf 8389107741) (lf 8389107741)) (node (lf 106390194915959185433296928) (lf 78070828908558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3514795) (lf 108858899578950) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 9150666041026793046100) (lf 52231030431771) (lf 52231030431771)) (node (lf 126458200178887) (lf 1108019659557224564) (lf 126458200178887) (lf 126458200178887)) (node (lf 8523751471) (lf 111055640870934) (lf 8523751471) (lf 8523751471)) (lf 7822131141761518780444)) (node (node (lf 128104447402149) (lf 909815644810723340) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300559) (lf 9002920909869565952008) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372063017957162926262) (lf 1044943972181000218) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7896134291938117009438))) (node (node (node (lf 1006739467) (lf 9372080992216517935150) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796951) (lf 141302814277658) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 9003056020057410568204) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375385) (lf 909818389697478694) (lf 3375385) (lf 3375385))) (node (node (lf 14295670937) (lf 9298086864632337252424) (lf 14295670937) (lf 14295670937)) (node (lf 8523341871) (lf 135250735710258) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 9002920913168100835342) (lf 1892581) (lf 1892581)) (node (lf 3506557) (lf 1126010965704982602) (lf 3506557) (lf 3506557))) (node (node (lf 1319071) (lf 9298276025712291807322) (lf 1319071) (lf 1319071)) (node (lf 972891882211819656) (lf 9076428662987640897544) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577896691) (lf 111057922768918) (lf 16577896691) (lf 16577896691)) (lf 8043600157037493141532)) (node (node (lf 59926672416805) (lf 88520215904270) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 7453124193896525578252) (lf 14027448521) (lf 14027448521)) (node (lf 136905641107641) (lf 127550597431322) (lf 136905641107641) (lf 136905641107641)) (lf 9371765736944066543656))) (node (node (node (lf 112711552966797) (lf 8043618185729653817398) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682399910) (lf 891802894830452772) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241755165) (lf 1125977980355657742) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 9224471006431507546150) (lf 3522857) (lf 3522857))) (node (node (lf 14563877001) (lf 8043735291414593568844) (lf 14563877001) (lf 14563877001)) (node (lf 1564833) (lf 111061479604298) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 9224480000436622770190) (lf 66528037642313) (lf 66528037642313)) (node (lf 9371765723749927010320) (lf 1099005860212736104) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 125356406538405) (lf 88519813021704) (lf 125356406538405) (lf 125356406538405)) (node (lf 1679437) (lf 1098953083653898248) (lf 1679437) (lf 1679437)) (node (lf 136905641074869) (lf 1108019656671526934) (lf 136905641074869) (lf 136905641074869)) (lf 9371927859933582409756)) (node (node (lf 3154436111) (lf 1157559254183215118) (lf 3154436111) (lf 3154436111)) (node (lf 6241820755) (lf 1107962482066112524) (lf 6241820755) (lf 6241820755)) (node (lf 1144052860663513274) (lf 9002758795676143108132) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 8855364989270316662824))) (node (node (node (lf 351297264683180042) (lf 9371909859828724056118) (lf 351297264683180042) (lf 351297264683180042)) (node (lf 1531963) (lf 91270270042150) (lf 1531963) (lf 1531963)) (node (lf 6376054815) (lf 8560027918612425900046) (lf 6376054815) (lf 6376054815)) (node (lf 3457353) (lf 7248429106) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 9150539936938691559502) (lf 1286173) (lf 1286173)) (node (lf 5637767240) (lf 141303619682386) (lf 5637767240) (lf 5637767240)) (node (lf 136904835670185) (lf 90165456699414) (lf 136904835670185) (lf 136904835670185)) (lf 7379409281792660979736)) (node (node (lf 1384489) (lf 141296371859464) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 9076536749378697986056) (lf 114362968260748) (lf 114362968260748)) (node (lf 65978684325942) (lf 91264968343578) (lf 65978684325942) (lf 65978684325942)) (lf 8043600158137004769310)) (node (node (lf 7583703085) (lf 111059332055062) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 747674507313201164) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609204125884) (lf 9224263839749136498724) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 7600977387255553949740)))) (node (node (node (node (lf 324272368384024580) (lf 7600977388355065577518) (lf 324272368384024580) (lf 324272368384024580)) (node (lf 64324987412517) (lf 10804936730) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 891789699281633292) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 1044926379994791974) (lf 2105585) (lf 2105585))) (node (node (lf 114908697043081) (lf 8855419042361449857082) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058221) (lf 108862456250418) (lf 12685058221) (lf 12685058221)) (node (lf 2105567) (lf 1107963581577969678) (lf 2105567) (lf 2105567)) (node (lf 3457393) (lf 9003056051943247773766) (lf 3457393) (lf 3457393))) (node (node (lf 86441664369572614550798350) (lf 9372081013107238862932) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4899528713) (lf 1157562559697469558) (lf 4899528713) (lf 4899528713)) (node (lf 8456634414) (lf 134148203626518) (lf 8456634414) (lf 8456634414)) (lf 9150296715071022415900)) (node (node (lf 101716168319113) (lf 1044923633632083980) (lf 101716168319113) (lf 101716168319113)) (node (lf 999913480378728646) (lf 1098953083654389768) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528440295481) (lf 1126008766681628698) (lf 66528440295481) (lf 66528440295481)) (lf 8043744273325080887326))) (node (node (node (lf 5033287691) (lf 8855355988668131672116) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 17247862810) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453853442267) (lf 1125976880844734476) (lf 137453853442267) (lf 137453853442267)) (node (lf 3490073) (lf 9076707902657212792870) (lf 3490073) (lf 3490073))) (node (node (lf 47830836387863) (lf 9150548940839411433544) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325087) (lf 909835987185123398) (lf 12819325087) (lf 12819325087)) (node (lf 16443580645) (lf 78072574001166) (lf 16443580645) (lf 16443580645)) (node (lf 3506559) (lf 9224416983027188301898) (lf 3506559) (lf 3506559))) (node (node (lf 1351717) (lf 9372063014101892137072) (lf 1351717) (lf 1351717)) (node (lf 43435877294091) (lf 7305550239107557474312) (lf 43435877294091) (lf 43435877294091)) (node (lf 2007157) (lf 127550328815638) (lf 2007157) (lf 2007157)) (lf 7896044218846057807900)) (node (node (lf 11068532865973856010252) (lf 891790800202547214) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027432081) (lf 9002650696090946486284) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 134148204101658) (lf 2056315) (lf 2056315)) (lf 8855274917277769089064))) (node (node (node (lf 112161730035853) (lf 8855355989767643299894) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639541) (lf 90170758676516) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 891790796242763790) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 1044943972181000242) (lf 3424565) (lf 3424565))) (node (node (lf 50029859676187) (lf 8855401037858544992332) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 111061479817290) (lf 2105533) (lf 2105533)) (node (lf 65978214719560) (lf 108856348983318) (lf 65978214719560) (lf 65978214719560)) (lf 9371864802941729341456)) (node (node (lf 29689901285415) (lf 1157515273314795528) (lf 29689901285415) (lf 29689901285415)) (node (lf 5167996941) (lf 74772293828616) (lf 5167996941) (lf 5167996941)) (node (lf 9298276040563618513076) (lf 90163309215770) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6862945487022662680606)) (node (node (lf 11879702671) (lf 1157562552718147598) (lf 11879702671) (lf 11879702671)) (node (lf 16443449557) (lf 76969169600524) (lf 16443449557) (lf 16443449557)) (node (lf 2072701) (lf 909817289648783396) (lf 2072701) (lf 2072701)) (lf 8855401018067335692328))) (node (node (node (lf 113810124972175) (lf 9298239977124063477814) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751533025091610) (lf 909818389160312865) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070927) (lf 9224110705267177717774) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 1099005860212703282) (lf 3424597) (lf 3424597))) (node (node (lf 10478164998020239958042) (lf 9298122896727891165262) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 141302814310504) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 1107975676205760534) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7379517368183718068248)) (node (node (lf 57727112241161) (lf 1157560353292206088) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 9002758780282980319240) (lf 1695823) (lf 1695823)) (node (lf 136905775538359) (lf 1107976775717404698) (lf 136905775538359) (lf 136905775538359)) (lf 7822257243650597011486)) (node (node (lf 11879702701) (lf 127554154201110) (lf 11879702701) (lf 11879702701)) (node (lf 122060287959238) (lf 8560036924712169029644) (lf 122060287959238) (lf 122060287959238)) (node (lf 8523800671) (lf 9002920925262728740900) (lf 8523800671) (lf 8523800671)) (lf 9371864818334892130348))))) (node (node (node (node (node (lf 2483101701) (lf 9371927868729675431980) (lf 2483101701) (lf 2483101701)) (node (lf 11879686289) (lf 134149076582422) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 891789696731332620) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099733975230) (lf 1098968476817178660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 113261375783055) (lf 8855337977568157040698) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124077) (lf 141298384912422) (lf 4094124077) (lf 4094124077)) (node (lf 14966972575) (lf 8560036925811680657422) (lf 14966972575) (lf 14966972575)) (node (lf 3490139) (lf 1126034055449444402) (lf 3490139) (lf 3490139))) (node (node (lf 14832607389) (lf 9372026966613175435342) (lf 14832607389) (lf 14832607389)) (node (lf 5772001351) (lf 1157562558757945448) (lf 5772001351) (lf 5772001351)) (node (lf 62129722466349) (lf 91264968343574) (lf 62129722466349) (lf 62129722466349)) (lf 9372026936926361485336)) (node (node (lf 57728185999369) (lf 88520081489932) (lf 57728185999369) (lf 57728185999369)) (node (lf 43435743043599) (lf 1044909887320375304) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805995245751) (lf 127550328553498) (lf 135805995245751) (lf 135805995245751)) (lf 9297996769550045495326))) (node (node (node (lf 110512261177481) (lf 9150539919346505515054) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702591025317) (lf 111055640731674) (lf 134702591025317) (lf 134702591025317)) (node (lf 67626341195859) (lf 909804097791148044) (lf 67626341195859) (lf 67626341195859)) (node (lf 3547567) (lf 7453376409769309945894) (lf 3547567) (lf 3547567))) (node (node (lf 1482905) (lf 9372026955618059157562) (lf 1482905) (lf 1482905)) (node (lf 4228341815) (lf 17247649842) (lf 4228341815) (lf 4228341815)) (node (lf 1810593) (lf 891790798793261070) (lf 1810593) (lf 1810593)) (node (lf 3424633) (lf 1126008766681940038) (lf 3424633) (lf 3424633))) (node (node (lf 999903581619609742) (lf 9372026971011221946454) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135754527527676485877768) (lf 630578717978099720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584194641) (lf 1044943972181000214) (lf 7584194641) (lf 7584194641)) (lf 9371702679952213475356)) (node (node (lf 8560118009301034123400) (lf 1157562552583929868) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465169) (lf 1098953083654602760) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 1107996566926999578) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371927861033094037534))) (node (node (node (lf 24740957921293) (lf 9150566944242804670516) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 137449758998554) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 891790796242731022) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 1107976775717765158) (lf 3490077) (lf 3490077))) (node (node (lf 47282624118807) (lf 9372026963314640552008) (lf 47282624118807) (lf 47282624118807)) (node (lf 516153) (lf 141300532609094) (lf 516153) (lf 516153)) (node (lf 15638257863) (lf 9003056021156922195982) (lf 15638257863) (lf 15638257863)) (node (lf 6862900443329807499280) (lf 9224471026222716846154) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 28590255415300) (lf 141302814277665) (lf 28590255415300) (lf 28590255415300)) (node (lf 49483124137994) (lf 738665108095549448) (lf 49483124137994) (lf 49483124137994)) (node (lf 65978550091828) (lf 127550597431318) (lf 65978550091828) (lf 65978550091828)) (lf 9371783744745506291740)) (node (node (lf 11611185293) (lf 141296774299662) (lf 11611185293) (lf 11611185293)) (node (lf 49483795300435) (lf 76969169567756) (lf 49483795300435) (lf 49483795300435)) (node (lf 69277555056698) (lf 1126035154961088538) (lf 69277555056698) (lf 69277555056698)) (lf 8855337967672552390696))) (node (node (node (lf 25840603766799) (lf 9150512902146787754038) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 141298250907684) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 1098956382188814350) (lf 16980353181) (lf 16980353181)) (node (lf 3408193) (lf 111056177938482) (lf 3408193) (lf 3408193))) (node (node (lf 50031738740763) (lf 9371927886321861476428) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 1126010968322555978) (lf 2105521) (lf 2105521)) (node (lf 136904835915945) (lf 134148203429910) (lf 136904835915945) (lf 136904835915945)) (lf 9372026932528314974224)) (node (node (lf 127005338443943) (lf 1157533965012746248) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628109) (lf 6125057697579801018376) (lf 7315628109) (lf 7315628109)) (node (lf 2023543) (lf 90167201529882) (lf 2023543) (lf 2023543)) (lf 9371720695450234617886)) (node (node (lf 105015105872015) (lf 141298384551958) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641470535) (lf 76973061914636) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658419772) (lf 1125990074983792676) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 9298239969427482083368)))) (node (node (node (node (lf 303109) (lf 9372062976718496792620) (lf 303109) (lf 303109)) (node (lf 3624304691) (lf 137447141023766) (lf 3624304691) (lf 3624304691)) (node (lf 8120901705) (lf 76973062111244) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 1098968476817391652) (lf 1056895) (lf 1056895))) (node (node (lf 44531361882121) (lf 7896134307331279798330) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107765) (lf 141298385125414) (lf 8389107765) (lf 8389107765)) (node (lf 729169) (lf 9224119712466432475150) (lf 729169) (lf 729169)) (node (lf 3440993) (lf 9002920943954426413126) (lf 3440993) (lf 3440993))) (node (node (lf 52228882915351) (lf 8855419056655101018196) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570236615) (lf 141303753916524) (lf 117661570236615) (lf 117661570236615)) (node (lf 61579966644268) (lf 1107976775717404694) (lf 61579966644268) (lf 61579966644268)) (lf 6715326497336932417564)) (node (node (lf 97318121824421) (lf 747686058225090572) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181903) (lf 9224263824355973709832) (lf 5302181903) (lf 5302181903)) (node (lf 9372063017957968363702) (lf 137447141163034) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 8043681222930297585694))) (node (node (node (lf 109962438246537) (lf 9372026949020989390894) (lf 109962438246537) (lf 109962438246537)) (node (lf 1098981675520925860) (lf 10805198874) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694811) (lf 1044912086343893004) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 9002902911963730853926) (lf 3457297) (lf 3457297))) (node (node (lf 1745077) (lf 9371864833728054919240) (lf 1745077) (lf 1745077)) (node (lf 4228309023) (lf 17247862834) (lf 4228309023) (lf 4228309023)) (node (lf 2105553) (lf 909805195557945358) (lf 2105553) (lf 2105553)) (node (lf 3391869) (lf 111057922834506) (lf 3391869) (lf 3391869))) (node (node (lf 270365) (lf 9150666044325327929434) (lf 270365) (lf 270365)) (node (lf 128107132035209) (lf 8559919828922833928200) (lf 128107132035209) (lf 128107132035209)) (node (lf 140753663492272) (lf 1126008766681628694) (lf 140753663492272) (lf 140753663492272)) (lf 8043591149838238384156)) (node (node (lf 1523884) (lf 1157515273717448718) (lf 1523884) (lf 1523884)) (node (lf 5436416017) (lf 6124958620587021942796) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456441) (lf 134148203888666) (lf 136905775456441) (lf 136905775456441)) (lf 9372080983420424912926))) (node (node (node (lf 95118293082253) (lf 9372026952319524274228) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682408119) (lf 90170758414372) (lf 135252682408119) (lf 135252682408119)) (node (lf 8389369941) (lf 78072573509646) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 1098969576329019430) (lf 3424553) (lf 3424553))) (node (node (lf 84628054252200188107210760) (lf 8855365009061525962828) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 1157560357452955718) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 1125977980356362254) (lf 15503777959) (lf 15503777959)) (node (lf 8855148803294062952464) (lf 1108013059601662034) (lf 8855148803294062952464) (lf 8855148803294062952464))) (node (node (lf 125906229502117) (lf 141304022384673) (lf 125906229502117) (lf 125906229502117)) (node (lf 13826097355) (lf 74772293795848) (lf 13826097355) (lf 13826097355)) (node (lf 139104933028053) (lf 134148204101654) (lf 139104933028053) (lf 139104933028053)) (lf 8855419025868775440412)) (node (node (lf 3288719399) (lf 88520216379406) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1044912086343401484) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 747687703600218148) (lf 139105067032763) (lf 139105067032763)) (lf 9298077839840896450600))) (node (node (node (lf 43432789794827) (lf 8855401025763917086774) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622745) (lf 1157560355171254308) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 7305649321597894688782) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 1107996566926999602) (lf 3522881) (lf 3522881))) (node (node (lf 405355854314045467) (lf 9298276018015710412876) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 5167980549) (lf 10805411922) (lf 5167980549) (lf 5167980549)) (node (lf 136905372803273) (lf 90163309215766) (lf 136905372803273) (lf 136905372803273)) (lf 6862891440528599253016)) (node (node (lf 126455515512999) (lf 1044923633363648520) (lf 126455515512999) (lf 126455515512999)) (node (lf 121509793849485) (lf 8560027915313891016712) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826975031351) (lf 91262820859930) (lf 69826975031351) (lf 69826975031351)) (lf 6863008537417445982238)) (node (node (lf 7583703087) (lf 141300532297750) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 7453223273088327909388) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245789) (lf 891802893421166628) (lf 139105067245789) (lf 139105067245789)) (lf 9371765739143089799212)))) (node (node (node (node (lf 40133852274697) (lf 8043618181331607306286) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 141298250317850) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384969) (lf 7453376395475658784780) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 891803990382493734) (lf 2105599) (lf 2105599))) (node (node (lf 82209907429036952849055752) (lf 8043744288718243676218) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 1157560355305472038) (lf 12685107381) (lf 12685107381)) (node (lf 1827037) (lf 1044913185855258638) (lf 1827037) (lf 1827037)) (node (lf 3539297) (lf 1098987168514850886) (lf 3539297) (lf 3539297))) (node (node (lf 34636696838159) (lf 9298239993616737894484) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 1157560360539963508) (lf 1646665) (lf 1646665)) (node (lf 7583948847) (lf 5503336470) (lf 7583948847) (lf 7583948847)) (lf 7895918118056491204636)) (node (node (lf 128104984289447) (lf 1157536164304470028) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439695047) (lf 9224281838754483224584) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372058511608756486326) (lf 108858899480602) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 8855364983772758523934))) (node (node (node (lf 1812045835) (lf 9371765743541136310324) (lf 1812045835) (lf 1812045835)) (node (lf 65424767508503) (lf 7248027674) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003676356811) (lf 9076842996352382992396) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408153) (lf 8560199068592405823526) (lf 3408153) (lf 3408153))) (node (node (lf 14295670941) (lf 8855392028460266979400) (lf 14295670941) (lf 14295670941)) (node (lf 8523341855) (lf 141303753916466) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 9076707889463073259534) (lf 1990885) (lf 1990885)) (node (lf 3539325) (lf 1044946171472969802) (lf 3539325) (lf 3539325))) (node (node (lf 1319069) (lf 9372063002007264231514) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769480) (lf 639585915622244360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846332147) (lf 1098989367538040854) (lf 16846332147) (lf 16846332147)) (lf 9371765730346996776988)) (node (node (lf 59927477723173) (lf 141296774037518) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 639588118403596300) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 1099005860212703258) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7379535391378320605224))) (node (node (node (lf 94568470151309) (lf 9297996782744185028662) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825655861) (lf 1157533966891794468) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 738668406630465550) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 9224480013630762303526) (lf 3391789) (lf 3391789))) (node (node (lf 119309428007049) (lf 8855392030659290234956) (lf 119309428007049) (lf 119309428007049)) (node (lf 2105535) (lf 141300800831562) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 90162369609750) (lf 66528037642281) (lf 66528037642281)) (node (lf 8043618164838932889616) (lf 1108013059601694824) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 125356406571173) (lf 141296371154952) (lf 125356406571173) (lf 125356406571173)) (node (lf 5436448843) (lf 1107960283042856968) (lf 5436448843) (lf 5436448843)) (node (lf 139104664461525) (lf 1126034055449444374) (lf 139104664461525) (lf 139104664461525)) (lf 9372026939125384740892)) (node (node (lf 4228243471) (lf 1107974028549603342) (lf 4228243471) (lf 4228243471)) (node (lf 64327672045651) (lf 1125976880844029964) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144052860663316666) (lf 9076545771971115532324) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9150512894450206359592))) (node (node (node (lf 351306060776202250) (lf 8855419040162426601526) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 33539064487963) (lf 141298384650278) (lf 33539064487963) (lf 33539064487963)) (node (lf 8523604047) (lf 738668411462385678) (lf 8523604047) (lf 8523604047)) (node (lf 3539273) (lf 134148203888690) (lf 3539273) (lf 3539273))) (node (node (lf 33537051025421) (lf 8043744299713359953998) (lf 33537051025421) (lf 33537051025421)) (node (lf 5100863492) (lf 135250735710290) (lf 5100863492) (lf 5100863492)) (node (lf 9150666052579048063176) (lf 1044925280483049494) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 8043492068447412797464)) (node (node (lf 22542605918217) (lf 1098966828892192776) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769868) (lf 7305658325498614562824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69277219209270) (lf 1044926379994693658) (lf 69277219209270) (lf 69277219209270)) (lf 9371765731446508404766)) (node (node (lf 3288670225) (lf 141300800765974) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038939215052822) (lf 7305658327697637818380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089087) (lf 909817290185850916) (lf 2089087) (lf 2089087)) (lf 8043699245025388494892)))) (node (node (node (node (lf 324281164477046788) (lf 8043699246124900122670) (lf 324281164477046788) (lf 324281164477046788)) (node (lf 93091568025198314593337380) (lf 17247387674) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564270233) (lf 9002902897670079692812) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 91266713272358) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252850316) (lf 9150566947541339553850) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 141300532297778) (lf 12685058205) (lf 12685058205)) (node (lf 1826977) (lf 1125977980355887118) (lf 1826977) (lf 1826977)) (node (lf 3482023) (lf 9076843028238220197958) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550765582) (lf 9298140915524447191126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874311) (lf 5239505895649074839560) (lf 57729796874311) (lf 57729796874311)) (node (lf 7516831790) (lf 135247849472022) (lf 7516831790) (lf 7516831790)) (lf 9297870667660967264284)) (node (node (lf 128104447385737) (lf 1157552656979132428) (lf 128104447385737) (lf 128104447385737)) (node (lf 999913480378728590) (lf 1107960283043348488) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 113643749955258445950943320) (lf 111056177938458) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9371909846634584522782))) (node (node (node (lf 5033385995) (lf 9371864822732938641460) (lf 5033385995) (lf 5033385995)) (node (lf 65424633258023) (lf 134151224066074) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967399051466) (lf 78067070582798) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3522841) (lf 9224281855247157641254) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 9371909869724328706120) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325179) (lf 1157536168196784198) (lf 17114325179) (lf 17114325179)) (node (lf 15638241445) (lf 1098956382189273102) (lf 15638241445) (lf 15638241445)) (node (lf 3539327) (lf 1098989367538319434) (lf 3539327) (lf 3539327))) (node (node (lf 29140078370853) (lf 9372081028500401651824) (lf 29140078370853) (lf 29140078370853)) (node (lf 50032947060747) (lf 639585919380340744) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727597867093) (lf 7248429078) (lf 68727597867093) (lf 68727597867093)) (lf 8043618171436002656284)) (node (node (lf 90673421238059478307602444) (lf 1157533965415399438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948553) (lf 9076437672385918910476) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 135247849947162) (lf 69827377979483) (lf 69827377979483)) (lf 9150422822457658785832))) (node (node (node (lf 918828892453732493) (lf 9150503894947532996662) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825541145) (lf 141298250694692) (lf 3825541145) (lf 3825541145)) (node (lf 14832804045) (lf 909805195020681230) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 108858899480626) (lf 3506485) (lf 3506485))) (node (node (lf 50029725442059) (lf 9298122895628379537484) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515697) (lf 141300801044554) (lf 1515697) (lf 1515697)) (node (lf 65978214719528) (lf 111055640674326) (lf 65978214719528) (lf 65978214719528)) (lf 7896134284241535614992)) (node (node (lf 3087335463) (lf 747686057956655112) (lf 3087335463) (lf 3087335463)) (node (lf 59929625469003) (lf 1044909887320178696) (lf 59929625469003) (lf 59929625469003)) (node (lf 9298276040563618382004) (lf 891802890870751258) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7379454321087469649950)) (node (node (lf 97318524477583) (lf 10804740118) (lf 97318524477583) (lf 97318524477583)) (node (lf 134155184308437) (lf 891789696731136012) (lf 134155184308437) (lf 134155184308437)) (node (lf 68727732084845) (lf 90165456814116) (lf 68727732084845) (lf 68727732084845)) (lf 9150548923247225389096))) (node (node (node (lf 113811198713999) (lf 9372026953419035902006) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845873339) (lf 909818394999078950) (lf 16845873339) (lf 16845873339)) (node (lf 17114587355) (lf 747675606824828942) (lf 17114587355) (lf 17114587355)) (node (lf 3359063) (lf 1126027458379579442) (lf 3359063) (lf 3359063))) (node (node (lf 85837127663781805736280076) (lf 9371909873022863589454) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 1099005863232700520) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579047833768) (lf 1125990074983677974) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 9371765728147973521432)) (node (node (lf 57727649128485) (lf 1125988426656464904) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 9076545756577952743432) (lf 5436465227) (lf 5436465227)) (node (lf 140204444672215) (lf 1125991174495322138) (lf 140204444672215) (lf 140204444672215)) (lf 7896044219945569435678)) (node (node (lf 11879702697) (lf 141302814277654) (lf 11879702697) (lf 11879702697)) (node (lf 135254830153943) (lf 747674511205515276) (lf 135254830153943) (lf 135254830153943)) (node (lf 8523800639) (lf 9076707901557701165092) (lf 8523800639) (lf 8523800639)) (lf 7896134299634698403884))))))
set_option maxRecDepth 524288 in
private def p31718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187443f8619110621a443085030c36220443a877690d30e24008861d0c3612bc25584a510d23e2419c8ef109f212f41ef4f898c2e187443f88690f6a0e240088619110612ac1718f8b0a0a1fbc7bd86d5002a3e227c5c6190c2e220c30d888110d614fc30e887f10d21ed426b8afd161612f47cb48698712004425784ab10d2134c19c48699f1621a45858afd09da3e347cbc61b0c323e562b28f93842a3e461078aae9f1f002417b4f8d9f1621a43bbc6170c36220430c88830c1a1ddc05780ad106e1cdc12e8f8290d3185c30d88810c32220c29f854110d221aa7c5c3890022185c30d88810c3a21fc30c8883095e12ac25285051f1e1fbc7bd86d506f60ce4021805509a61cdc1f9886b0eee0e9443ac54110d302bc41b47778c2e186c440841301521bfa1d2c6190c2e220c14a84570c3a21fc1d881fb0266186c440860d05d20e921f9c6190c2e220c14a84570c3a21fc1d881fb0266186c440860d05d214fc20583a58b4e1a94353861f0c421904316868f01fe024c24a811300c23d7c3bb4389895e12ac1d284d30672185c30e887f0c3622041d284d70f6a134c30c88830c1a3e2c7c68029004e1bfc36a813108260ec47c8886108a6140c7c98043012e18ac316862f0c3e188431186790c721a441b580cf092a0e244348edb10ea16441f98b0e9f27185c30e887f0c32220c28189a100923e4a7c8c6170c3a21fc30d8881074a135c3da80270daa00a437f8f8d1f1612bc2528f9106f53e4e7b787369f23185c30e887f0762186c44084130262010c7c3c0971e0f18b4310863901a1046e30c86171106183424e82e905ae115c14a8495059a046c78343a58c2e187443f8619110612bc25283a50a0a140c3f7886106f6010c02980550daa1cdc09981fb08ae0a547c3862b0c3e19040804f8f8c2e186c44084ab05c6098c7c68f899e4e1bfa7c3c04300a61b540998f86874b185c30d88810c3a21fc30c88830c1a25d457e832d1f160e9434d86210d4e3e347c4886b0a7e102c2d34f898c2e186c44089751f1a2bf41968ac7062e3e2420383049f1b098413187b500521bfa7c4c97515fa0cb430b861d10fe3e2c1d2869b0c421a9c31c89490c36220430c88830c1a169c2d285411f1220dc0678f7c874b185c30e887f0c1a12bc252849d0a560eac1d283b110c221a436a837b01320e827c5c1f903f61ed401386d49f13159c30b84ab093a2bf41968ac708020fd443a4f878762025a7c2c43115ad3e0e14a84570b4e17b47c0c6a51eff1ac43574f7d816a1bfa7bdc4af05d20b9c02980a28cf70f6c33d86a48c7f189c31f4f79845a15727bbc5c314913dd622b81009ee729ac7b8c00f05ed3dbe25282e905ba04227b6c2dd05ae20341414f6b807a0d127b4c1790fd13d9e08587809ecb08f40b14f638c2e12142594f61840a05240d14f479e8e04027afc2d7093a049a7aec4950c021ae43454533826e11742994f5b8cb6088a7acc4bf02a914ce23e84b2877f18741df85329eaf127424f82ea9eab18742994f538cce0b327a8c5250a3d3d3e29a858e8b23164425c85949e9b14e42c64f4b8c4e1a5a7a4c16504953d1e24a86410d621a327a2c2cd0376199c35886569e8712141d04465826e119402a81088cf71ac433d46938c4a1a4c24a46b98d761ae27a0ce0b085a380279fc14903953cf627a85ba931b26344c582ea9e770ae40d84f3982723c9c25582ea9e6f040411186430d52197279ac53909753cce29b84ba9e63052414e822e9e5f132425d4f2d844a06440aa4f2b885a0d1a794c4cf02e53c9e09c80d8824304d415e81209e4b00040794f23852a3c863088457059a04043338f1f8d62190278ec6b10d313c6e0e380569e33130425d47bf845a055a3dec4af05d20b9c029809e8f6f187430d87bf0f6e13543de4f098c3a186c7844f17821603ca78ac3ef14193c4e29b855a9e230fc44f74f0989b2136c4914ef787da0c1a406c6190c2e20342eb85d30a6e14e477b8ab3156e2a9c1ec8f0907913bde13a8ef69e1f090c4f54f0d84262ada783c1250eed2036210880d1e0e12dc5538f0d097a13045558a51001e05e430d8619028a0f2c10a83cf0abd3c1e783880d084212ec29b8f0d954e2acc785c3d907953c261f889ea9e0f20342108aa7079a056425c8aa707c2186c30b82e305ae092c4f5859107e22ada77ac17502a5203621086190c2e3bd425c85d504ea20347808af51df212d425c86190c36157410a820c90cb146428a88649e0b0d5418b82f49e0312e425a861b0c320f341e583e1079e156c109861b0c2e08c411f8591162d3ba61f683cc92131504108480d84ea3c0425a82d704ea129424e843b0842056430e861b0c32185c17382111dca3c0c782893b128214542898831121206ac0f4807f0696203437488ef0096141c4d08ee914cd3c162a183ca9e0715141e54f0184263be611e89fa9deb3be429c85d11dea06c477fc1cd02c53be630c86170baa09d477c4efd83aa058a77dc3d9162d3be60ac861b0c2e0b8c16b824b0b1e3bde1098ef5847e3bba779c17902c13bc625a861d0c3612bc25584c7066a1402777c23d14193bb611f82129dd70d744d04ee9838e055c773c0ab00b93b9610e82109dc7026404348338ade20ca485c56d12153b861fe858c9dbf0e141834edd85ce0b8c0b281a49db712bc25583090665) (ReplayFast.packedGroup 6 0x251c1d6840f05ba072c021861911e6183424e82e905ae1a6c05380af015600b446d874d13fe049404c8451052a3d1c3c9811913991a6e05982dd05ce087c0e5804305c606a4008869b0c36185c478861d11da18ac45784d51602251c207861911e6183441f8389051e09742d386a5015a187c3a686411ee918ae16e82e70166072c30b80430022186c478861d11da009c01486dd0e0a04cc0fd83b1012e104c1318f06843f02cc30b861b11e21864479861d11da0b9c17187fd0a0a2bf426a84d7115e1f440d480270dba017c3a6805b1edd02ce30b861b11e21864479861d11da02cc3e884d7043e1ff40a98505097e2bf210fc1c7043d07d630e861b0c322bf458584f7097215720dfc1f50a0a0a4c0df852b1e3a195a059c21f0c2e186c478861911e602cc2a0853f107e236c0a480b700b902ce10f8043027a186c30b88f10c3223cc05986dd0c561d3402e8457052a052441f825d0ccf04bc79b462b843e185c30c88f30c3a23b4027880e8167185c30c88f30c3a23b405981490ffa14141168b0a8167187430b88ed076207ec099821f008604f430d88f10c3223cc306883f051e097434e87050446196c32e861f0c4218ac333864301260b340598f750e9902ce030861b0c32185c17480b31ebe0e243c9811114811a7630d861711e2104c12e861911e60a3c30e88ed076207ec099821f008604f4306849d05d20b5c111865b0c3e18ac31b8667012603341668061022e04a43c9421f827a186c30b88f10c3a23b410f84d509ae22bc3e886d50dba1a74099885b029220fc30d861711e2097430c88f3051e187447684d70fa2135445782230cb6187c31b8861002200a4382886b88260342430c4d3095e12ac19c485b8d3a185c30e88ed0c3223cc407c7fd0a0a2c2c3dfc4c10f7d1a7630b861b11e21874476821f09aa22bc26b87d10daa1b7430c88f30a8214fc41f88db02921ff402f869c8dab12bc17482e7004e028a10fc61b0c2e23c430c88f30c3a23b410f883f10c21b540a4885b0ffa1d342828b0b016e14fc46d46d58daa185c30d88f10c3223cc30e84ff062e203c434c53f05e9203e36a861d097e186c27c8861101e2aca430c617043e08b441f485b8c2e087c41f86d50c3223cc30e88ed095e0ba41738149033e1ff4051805f0db920de25f861d0c3613240ca84f88fdf1fbc547421f8c36186410a86d5097e187410f855d097213dc18b82150c32186c1c486ff879e0bd210fc6170c3223cc30d88f104ba0a3c2a082150daa12fc09e860d106e087c32d861f0d4a169c20788af02aa13a437f48378daa186c30b88f10c3223cc2a086ff101f0b8c16b84c9098a2a4c58b87ef849a1cde11f811a8dff186c30b88f10c3223cc2a089a30daa12fc30e84f909ee067c18b8979000a0bda36ac6170c3223cc57e861b11e21b5458085410bbe14fc58386ff0a722bb45558b03041e15b41e446ff8c32185c2ea827504222aaa36ac619133e186c1168389079e003417d469d816e1d3234dc61b0c2e23c430c88f30a8214fc41f88db016e02d43a68705025e115c14a81010826098c06886998c821ac431b40f5911a170c473405f81ea06cc282804700be2682335c61d0c3613e401484f68acb187430d8b0114d6067c27f45018c3a186c30c8617128224f4407850300a623c227fc501096a13fa1f9c967063625c21d2c69f0ce90e262b284b70abd046e30b861d10fe0e2442d83ad0c36220426a861911061b543f785050c1a07d4295869d0c461a44335869b0c4218e434c8b0b0a8220dc1d286ff04c604c41f9840f016e033408d87368dab185c1f9861b1102186444188750da91ed625784a506f51b5630b83a50dfe1a6430e887f0c32220c25784a51616140c43086d510d60dea36ac617074a1bfc1c4885b0022005c7bd86d4874b0fcc30b861d10fe186c440838910b6135420786191106183417382dd10d21ed405a80b3106e1cdc147825d0b4e0e9435281cb0c3e04f47ad47b587e6185c30d88810c321ed444148698d320fcc30b861d10fe186c440861911061fbc2828b0b0f6b15043da469987e6185c30e887f0c3622041c4885b09aa0eb430c88830c1a14f443484bd09ee12e42ae8ef10fde07d428282930a561a6430f86af0bda115c05b87369de321a425e861b0c3218741c484f70972157426485010a7a0fcc30b82e705c60b747b081490022072c7be886b8086185c30e887f0c3622041c4885b09aa103c1d6860d04c6169c3538621074a04c43168737009e1b540fd8096874b010c30b861d10fe186c440838910b613542078619110618347c183a50a061b54029886090d314f41f986170c3a21fc30d88810712216c26a840f0c32220c25784a515fa141428187ef10c20dec021805300aa1b5439b83a504c6097437f87b5816a20da1f9c6190c2e220c30d888110d614fc30e887f0712216c26a84af094a0b8c176886106f6010c4348777161614143f7805300aa1b5439b83f304c209743da8f31106d21a625284af0c2e1864441861d10fe0e2442d82ed10c20dec021861b1102135457e85050fde014c02a86d50e6e0fcc131825d0dfe029c41b47778c3a186c30c84bd0ab612e427b43898c2e186c440861d10fe186444184af09560e24008886910c2140c3bb886b0a7e2c2c19c84bd1f291dde1c48011095612bc19c84d30c2e)) (q (ReplayFast.packedGroup 6 0x282241fc0a70061203e31281310c7a03423e5c24b101d1e4e30e86170f26135447047938c3a185c3e588c68c9318e4354868e8c5f188c31745a18d7619222a6c4ab093a0ff2280c6190c2e2474585845387b22bc20fac54d03ea186430d8389045a1684008853d0166127417482e705ba0b5c0a081b303961ff4053804300b204942808793025a20fc30e86190c2e24fc48c87570e0e114c205829504c621fe0688699020120fe09680b30c32185c30685030e122474206826301a218f431286ab0a4a169a3c9c61d0c32185c3d785030f5515362a684b7096a07d430c861b0712085430b8aaf1ef6163c118820e8a9b07d430c861b0ab614d47bd861903ea186c2ad85370a6a22bc05941f583ea21fc26783cf0b4202cc30d86190c2e0b9c16e8f89028206cc2a68f5b03961ff405780a900b2157404c8501097a1e4c2c683e1107e00c476d834f06b63e327c8c27b04253e3616b849d05d2049430e861713862b6c51689f7021614943d5483f816612bc24e8027062220fc1cf835108420f1c16b849d05d2049430e861715da27ec51889c709aa042c3d54793899e12ac24e82e305ae093c1ff8171004e0c4a2a6c0b30b4207d443f8f890282133c25784ab093a0b9c16e85350a6e15347c581cb0ffa1e4c02c83ff067602647bc4f8b8326236a7c4c4cf079e2bc47bd8f838c36185c29a858d1efb0f841e44f7b94062abc17182d7049e2c3c777c241023521fe0598ef102363bbc29a87ef095612741ff887f043d3bbe0fa8ef1023602cc255849d1eea0ffc7774f79873e0c527bac61b0c2e132c2c74f5b8c36186411684c10ab93bc617182d7049507d62d080b30c3a186c30c8617095e12ac0fa8333097a3bc429a84c50b1e157443084f90462085411680271e6e05047c84f3785ce0b7402c81ca9de312f42d0869d016612ac24e82e305ae0fec126811b1ddf087c43f87ee83eb1684059861b0c3212ac24e82e305ae02bc0fa84c111b615740cf81930a6a09341fd88bf0fde046c43f8b0306362b3a43fc61d0c36185c43f41f5816602bc30d8617095612740fa84b5096e12f47778141158e2bf418d8ee1117d3bbe2d080b3015e07d425e84b7096a186c30c86170956127417382e305ae02a41fe80310b1a069445f824f02e606ac2ea879306b62b1c18d8afc83eb14f4059861b0c32157429a8537117e07d4457c35b0f27129424e843d06a23bbc55141f5958e0c6c0fa45a1816616844b383f3095612bc19a883f12ce186c30c82e705c622bc0d4822d0982157429a88be87e70fcc1928792917f127425583fb0c2e20fc45f8ac715e20fb45874967895612bc19a861d0c36186425e84ff09ee1ddc25c8f78907f187430c86171196140c46345a18c3a186c2d084bd098e13e427b83171de2259a0a0c61d0c32185c0a0883f127d3bc625e861b0c323bc4783c55d015e156a778c175016614d429b8f07042a08b4778897514ce00240a24f078a6e14d430d861907120f3c78389751e3b002417c4f0781663bc61ad8eef894a127417182d7087a093c1a8811b15ca09044fb49678166186c30c84a5093a2abc1ad896715462944116855d06a214dc21e49678166003c4b38971879e0be24b3c61b0c32129424e855b0a6e2abc1ad8aa311e310f41a847ef955e2c3c17182d70fdd23b605186e68b4302cc17382e305ba0b5c79c85a0915f12bc25583390c3a186c30b88af15fa24f446388e189b61fa246dc4c102a9168625784ab0672186c30c849d05ce0b8c2d081a9034e08b426084cf0aba0c4c29a83fe8b4312bc25583390c36186430b874d115e140c4a088cb0e121fb426a85a0915f12bc25583390c36185c57e8975064a1f2c464488d86b62b923e5c4d70f95220630c86170c36250430e893f095e12ac19c88cb09aa005c4b8487f90ea140c49e856d124d21d630d86190c2e25042b6892c90c3186c30c855d016e156a41fc5071021050630e861702811e4e18e8ac48e9b187430d84ff0c2e24f438387e9118e136c2d0c01b12e1087e55b8eef152d05062818509101502ce0a080b30a7a017c021821f09a6186c30b88f10c3223cc30684ab093a0ba416b81250f2604b43fe874d08ae0a5408086410c3e1a942d385a1080e159c1ff88e08ffb186c30c80ad01560e223bbc61d0c3612bc25582e705c6068c19a84c909ed1c1614181b08283185c30d88f104c6097438280a7107d02ce30d861711e2186447980b305c60b74117883f0a8205040ba8a6b0c3a23b43bb85050fa3003c0a141418c2e02cc17182dd045e20fc30d88f10c3223cc2a08a6b0fa2050430e821f09fe0c5c17b47778166299c10f86170c3623c430c88f30ffa236c29f8b0b0eee216e18b8f708ffb02cc53383cf0dbb003c17d469d8c3a186c264819b09f1017e05986170c3223cc30e88ed094a0ba417382dd03961ff434e86dd00be04243a6480f847a046a34ec0b30c3a185c476861911e60b7417381cb0ffa141410f84af093a0ba416b80a3013e3dbc3a68a3d024a1e4c06d888d1eda2a3c264819b0d37078c0b7462b8c4e18ca10fc61b0c2e23c430e88ed0c561f4426b894703f2098416e82e70166087c0e580430c3223cc24e82e905ae28d44ff81250f260434791874d009e029436e802b0e0a00544b8462b8c36185c478861d11da087c05982e705c606a431588af09aa) (ReplayFast.packedGroup 6 0xe9e3598621074d074e30b861b0c3a24f430c893f0a7e017c14a8457025e024430684af094a03f432386250d6a17b41b980b303ea0da44d1417b825e098c068869901f9023e17182d704961334127405f8122187430b849d05d20b5c09287ab00be24cc06e846f131205ec38386170c36187449e82630826186449f829508ae04bc048860d095e0ba417380fd0c82187c31b868d01a21254008808f11d905ee30b861d05ae127417481250f56037404884af094a05ea02fc6170c3a024425784a500be074c383817b9f3605ec52041d383a6185c30e82d7093a0ba409287ab017a186c49e841300be108430c893f052a115c0978365123214fc07e86430c420f341d3c67d07b50d9630b861d05ae12740e982e9024a1eac30c893f0c3624f430684ab094a104c13180bd124e0ffc21e85670b7a0d9429e83de86cb0a5422b85e91f02168a02fc6170c3a0b5c24e81d305d204943d580db114e043c30c893f052a115c30d893d0c1a12ac16e82830b7a017c48c80af0152213c383854104ba104c05e85e9124e1abc1ff861f0ace1a942d1405f8c32185c30e893f052a115c09780910c3624f430684af05d20b9c29f840b0bd21abc35a861f0c4a18dc3468647092a22bc1b2805f0696241c1d383a30dce231c05186d5004a00443f4870704c203420e9c091095e12941bd81d30c3e12ac252865b03ea0f7a32dc0b30d5e186430b861d127e0a5422b861b127a183448c853f0bda190422b812f06d222ba110c377028202ca0f6c54104ba088a0e9c6170c3a04bc30d893d0c6e074c383841304c603320e9c6170c3a074c053884e83a7186430b861d127e186c49e8541012212bc2528a0902f70dec0fa40918c32185c30e893f0c3624f40218f990e0e04c4209826302f6074c0bd86190c2e187449f861b127a024442785410ffa28220bdc6190c2e187449f861b127a02444278541037a1eac7cc870704c6104c021860d05c60b5c05d811b049e159c2d186a50c3e19040dd817b0ead06ee0988457115d05ee30b861b0c3a24f47cc870704c6104c3068619127e02444278541037a1eac05d811b05c60b5c12785670b461a9430f86af0cb60a3c16e82210ffa02b45208919089e17a42de827b037502de06e8f768123024430e861b05c60b7405b817b106e13240f6822e8ca318ec0f5c69f0ca106260e3815282f702dc0bd8091095e12ac19c83330022133c0b881890a7a07aa311c13110fd07ae30b861b0c3a24f47cc8707082604c430682e305ae3e342b3824e8313185c30e80b70fd202440ac861b127a3e643838263082604c417182dd045e04f4068863b038e188c405865103e206220bdcf9900621d3205bc6170c3a0b8c4308f3110160b74117813d037a1eac7cc87070c3224fc0578919089e02dc0f5817a90c305d410a86170c3a06f43d5861b127a3e643838263082604c430c893f0c1a0b9c17182d70a7a08b40fa89570176046c12785670a6a168c7c686a50022187c0d484bd10c21d5c22b8f9692af278c417c00f0289195e30d86171e9d07ae30c86170c3a24fc14981bd0f56024430d893d1f321c1c1318131008618340b2882f056607ac7a2431f8d5218e20f6c4bd09f1074e3ab8457115e1a6406641cf8cd20b320dec49d05d20b5c09241bb8506229a048c6170c3a3e6438380910c3a185c24e82e905c60b5c092824b0f5605ee05d811a82270b8c16e822e81230b9c16b817b03d2044c30b861b0c3a24f47cc870704c6104c098804305ce0b8c03081bb0022026406786e7005600b431c832d0c42069431681c7012207cc40541bb93ce255c0e38f6d035d05ee4f386170c36187449e8f990e0e098c09880430c3224fc306882f03aa074c0e789a903da255c09e81c710160a4c7a241138c2e186c30e893d1f321c1c13184130262186449f860d1f4a0044067863d0c4a1aac08984d30b4e14fc2a08919015e213a089c6170c36187449e8f990e0e098c20981311f4a004406786390c421a3c31b861f0cae190424e82d705d23e8409487ab135227bc4f382e705c627fc08981a51ed2278a089c6170c36187449e8f990e0e104c09880430c3224fc306813d038e202c14981bb037a07cc0bd81410dce1fa4059802700a2231c3ab831f08ae03fc08984949f4b0b5c7d082e703d23e927d0c9e71f323e9c0e68fab1f42255c25f81c71f52054a7d5cf99013200ac7d4c17502bd3e9e30b861d105e3e940f6c0610c2e186c30e893d1f321c1c13184130262010c0088099019e1b9c31c81ed0c4218b40484fa592ae3e8e0e381ac92af255c4f3861d0c2e0b9c17181a313c605dc3f44f8782623e1a353c6390d5218b208bc1310d4e1aac31086250c5a19a431e8093059a045c0664fa1895e12ac17382e3034e0cdc3a64f9f895e12941b881f4816f185c30d861d127a3e643838263082604c40218619127e2824066853f0a8218dc48c884f0c3e02dc32088af0ead3e7625f84f69f37186430b861d127e186c49e853f0a82246405a884e8cc31aec3304f9980860ba430c86170c3a24fc30d893d0c1a129424e82d70152029c05281251232213c1c487570f56113c29f828f129622bc520864701ba189449986b5087a16f42f44f97895e129432088af1f2b010c1bd4f8d84c6168c0688f898d56238634a863c915f0a5408047cb95662a4c17182d70f96))) (q (q (ReplayFast.packedGroup 6 0x17c30b8619095e0b9c174805101421bac1d881fb1f0e185c30c84af05ce0ba402880a1091e1baa028c13d0c32185c30d894100be004402881f903ea009c01287ed0e12135c130848d0262104c32880d083eb01441d581f90022186430b861b1282017c37581f509ae1fb4014870904c6104c7c3848f8086186430b84af094a3dbc1bd875b009223ca246c261031907d60258051065a19aa089c6190c2e0ba424e82d7025227fc32e87ae80a304f405b86190c2e186c4a0805f119613542b2804b00a2186430b88cb0c32185c05b84ab094a0f7c48e805f0c32185c30d894109aa0f6457640518c3a186c2638f9c8097186430b82e9093a0b5c0fa8051095e0ba402580b70c32185c25584a505c60cd433e88cb01b20f7c1f980b9106e044a08bc6330ce219da028c6190c2e0144174849d05ae045c0fac1270f5d045e02f86190c2e186c4a088cb09aa1874052854d0e1219ac0f6861f0abe12dc27b4051809612bc25583348097017c30b86190c36250402584d5119612bc25584d30665012e30c86170c36250434c81170d3207e41d586170c32014437581330022123434a8631012e07d435086710caa18f430d894100961fb4014886b0e1107d6021805f0c32185c30684af094a07d4295404b8086186430b84af094a0b9c16e818d027a0dec0e588f300962042246c6170c321a6435281f90022186c4a086530cb605640cd87ed04c2062a028c69903f2004405b86190c2e186c4a082e9095e0b9c04f8027004a010c3f6870904c204c42098051091e24742808811009e1d6c24680d1051a18f442986950226194c09e818c8a03185c30c88f3016e017c2838500891f02dc029c4ab094a0f7a028c6190c2e186c4a08413008602dc25584a500a60144408875b052212341ef891c891b114431143ab8022186430b861b1282017c17484af05ce123c24683b107561bac479809f004e0094029805100861fb438488110eb6098414886228d4b12bc25583330d3107e602f86190c2e07e40fd87ed004e1baa32dc4af093a0b9c16b865a8d33186430b849d05ae0ba409487af0c3a186c33584ff033619f630d861705c60b5c2a6824b0b2207b2335c6190c2e127416b82e902521ebc4e689ff0cbb042c51a465b874207a4323c6190c2e243402f85171069190634a86308c4b07ec1d880928c3f186c30b84c50b1908864ff83ef15d907d61b4837b11e5045e13082630fda00a438440b78c32185c30d894100be12bc2558117016e07d425e8333119613542a68ac515da27fc1f7892c83eb187c0fa869d022e02dc30c86170956127417182d70c4a12e429a866b07f6093411087088c4b186430d8f0683eb186430b811703ea1efc05b83550c36250402f84af09560ccc46584d514c6003c31283cf05f5189630d861905ba0b5c2ad8537050606ba30fc117016e186430b84af0956187c19b83f31195187e08b80b712cd157e30d86190c2e12ac24e83fd011e0d96441859106c908861b28882822f08840fa853d0c32185c30d894100be0ba424e82d70086014c02a86eb0eb607ec1d881250f5e07b429a859f022e24742af840b014e1c24131888100223e1a08bc1ed0ace017c1d881fb0c32185c30d89410c1a02bc05488530e1209741468413022e168a2cfc535097a131425d44e989d212ea07dc4af094a0dc205bc53d0442010c30c86170c1a129424e82e905ba0b5c3fe8057024a03ec408872b052a04bc22b81010c8e189435a85e90b7a0a0c21e80b681f70b5c24e82e9024a0884021805f0c32185c32d85050eb61ebc0f6853501f507b630c86170c362504255849d05c60b5c1ff824f125a046c2b680c1141903ee30c861705ae1274174812500be14143d7861b128207d41108043094a132c2c7858d1de20f8407d8a3113f603740858939138e10ec1a5808983c6022207dc567052204bc29e860d0cba03ec320861f0d4a07b4269859f08163e0a32dc2d7093a0ba4092861b0c32185c7bd8a3d15e214d4265858d07c2196c3ad87af0cbb03741e6465b852614f430d86190c1a3dec4a48af10a6a132c7ad86370cb612f4326465b8c36185c3ac805f05ce0b8c57e84d709aa1c9c3a58027035118de22b88af0c6e17b21b2c6190c2e21d41b2892c8c9b3e0c1e7855a8c8704c41318413019a3e242d346378d6a189e34a86468c430f3457c43db8a6a12ea1b9c4c706710d9605f8a0c84431ed40fa40fd81fa1d543a380e70e4103f607e878901ba228a0f6c5251469074e30c86170a6e17520bdc39906a50506313864c816f186430b88110ece201c05b87f281fb038406d87a681232a2c581823f1555017e30e86170122017c7b7875680bf024430c86170c3a24fc30d893d095e0ba417382e305ba0b5c07e80a31e721b9c383805f016601244a880150fd207d44d18541109e05ec0a089a082f70b9c16e8f3e80bf12bc048805f094a0dda07ec6190c2e187449f829508ae186c49e801103a624641b280fd0e0e104c0bd40fd86ca017c30c86170c3a24fc14a8457025e024430d893d0c1a12bc25282e705ba3e6c05a884f01fa190c32386210c4a197435a81ed0bda04f40e5822086cb017c048861d0c2e12bc252849d05d20b5c09287ab01ba24cc1b287071f363e7c4d18ae306e60d7405941d380be185c30e84a5093a0ba416b81d3024a1eac06e843b1265) (ReplayFast.packedGroup 6 0x132439b47578cb60b7416b874d83c61c1239bc9dd139a27642fc873700bd1d2e31188bd09ae1f1232dc4b90c32185c04784cb0cb61754406870794ee09d43834747939a1cde29289d08e571cac7c28a308e5710bc2158a2c8ce7186c30b805f126e135c3f2465b811e132c32d86730e4f129424e843c8dd7129424e843e8ce705ec33943ab87560d94375467389960b5c171824d098e087c08d8673153617e454b467385ae0b8c126821f0236127425583ff0c361c9c5838b1d15f6284c1f8865510e2145426b86730f651c9e08d861d0bf22be4572842b0d3e21da390c42f11451bae30c811b0756170443c46358c3a186402f89310b822272047c635011e1baa384c3e1079918ce13a86328dd7185c25c8619101a29ec2e984210dd62a5a383c21f04251bae7748a868dcf10841e646b38fb2136445a46af86360c12019c09900651a962ef85c88d430c6c181469f8a2a058a34cc6190c2e23f447f85bf11ed123e30c8617091e0d9444d85bf113119fe28180b28cfb0c5c0ba84fe8cef00fc2188348891f186430b848f112d18d604786348ceb10bc1e646739f522a6a335c37d06a518e630e861b118224bc26d87e2811f186c30b84ab093a023a31ac61d0956127417182d7049a190c1fd821f0c6a046c43786390bf214540b18a9a8c730b5c171824d163a2a5c55b8af902c6046c30e861b0c32073428a81b110fa21ec13a85bf0c71190e16b82e3049a2b4c5678a7b0c862a7a329c0370005192631a8653159d18d632486348cbb18cc2c8452b8c3a185c29588248cb7191c4ee408f811e0ff42c8465990c615ac47d46558c3a186c491856b10dd194e7888ac28c930fb41fa89fa8c471874324421f8c46279c10f824114ed19462e1861d0c360f042e087b7114a136c44343c18c3a186c30c83c08c6b3c5457c4401893a12ac200861d15a62c1c58e8a1307ea18d4324c7dd1e1222ea2e1c61b0c2e017c3c985c309b22322323c2d705c609344d989d9136e190e2fc87368a9b1534581463d8c36185c02f892b09ae1f8231cc9091e0118d62928b128c6708c41094631963a2aec316c23f02c5188e10f823f1e1d0246545809102c5187e5728abf0c2e12ac24e89f708020fd441645eb8faa1f5c26a87c08b87186c30b87930fd515962fc85208abf2b4c255849d0802284c1fa824110c5040630d8617020115364ff8aab0a9717e4777452b91fe145447c4101820214ac2b58569102514ae30b861b0202046c2b6882c8a330b8c16b824d0122046a28bc4d50fbd140611f8aa6891f247c2e0892088ab15bc2e543c192761f9c26d88c4875b12bc25583328757186408d88550b7e215a1b2c5c50b86006a152c385158d097630c80b3111616fc4444253934e0d8458941f98a32145c02f41f591ca238c28287f683df02cc30e8619119e144c3fa850511a507b6085807a83b304bc12f80d08227152c2ab84ba82032054419882a81b30a942f940b78776116c259409f8782027a05ac61904e215442db40b1852a17aa014c13300921154080402384c6104c24a86490199006e30b861901621c24014801b016e186c4a082e9093a0b5c05388530152247409285430f5e1f2c0f684cd03c605bc0118082816300a400d801100c2186430b861b1282017c30682e9093a0b5c09882630826034431e86390d2a1aa4355862d024a1ebc0f685670b4a135426b88cb0fda07e401386eb07620252025c1e3049e05ca00dc0290c32185c30d89410c1a0ba425784ab093a0b8c16b80d9024a123c38487af0262098c20981ed0ace006c46583350672134c2d286ab0d2a18f406680bb017a220c496804b0495006e30c86170c3625042098263026200a4030805f0c1a0b8c16b84d5003616943f686a30d561aec34a86590c7a033405d88831e92092c41a815903de0acc0ec405183c606c2025c309011100a601480b713aa186430b84ab094a0eac4e3402980960ba425582e3016200a419680d900a202dc25584a505c60b741ef822f0c2e1864429870900520ba426980b70c362504306849d05ae24742a1864302521ebc0858a40805302c4028804b0c32185c30d894100be0ba424e82e705c60b5c08984d70fda06a401380290dd61c2409487af00ce01a441a890d1dba0c241b240b180960bf430c86170c36250402f88cb075a135420781f5064e19d434f863b04a6251c058870904c60342058c6170c320974429805f0c36250446584d503ea094c4a383ad081e012c17e83270ce61aa4347860d05d2127416b80b5016204a44ff891d0eb61ebc08c8451092909760fa805f0c32185c30d8941119613541298947016e2c041d6840f00960bf419386750d3e18ec12e854301a22474054870884a7186c30e804b098e13dc25b831309fe012c255849d05c60b5c1ff848f1eea066c12541f58c32185c46582e9095e12ac17382e300220284375801701b21c22028c1f50c2e186425782e705d2014405086eb0266012c17e84ab093a0b8c16b80d902521c243d78017002a232c3f68253061224343238069135202ec7a4888284a7186430b861b1282104c13180b705c60b5c49680bd08ea282406686350d7619fc1fb85670b3621d44ff8883106e094a0fac0510c32185c30d894105d212ac17180d90e12104c13181f4891f02dc4bc86190c2e12ac252896d07570f7c1ec891c83eb)) (q (ReplayFast.packedGroup 6 0x203454b8a870a263bda034c0910c3a1864257849d05c60b740fc8ad300d22a7c094883714ae0ba41d0859f159608bc563821d0bbe006c426851310810ba6094861f00d104a62ca806983f22b4c30b82e9095e12ac24e82d7159e0fec2fc801b00be0fcc2a5804b074226fc1a78ac70a0a1924094880511fe1e7c3de80690dc1152e0fc8ad3159e17e4255849d07f62b0c30b84a5157e10e42158649124107e60fc854b012220dc035861d0c36185c255849d07fa163425b84f90d3a1dda30fc091106e01ac30d8617095612740f1816f03360ff42c6855f896e1dda2a5c59503f312bc24e82e305ae18841d083f303f2093c2a58abb163a27741c7855e8a97127425783a109560fec17182d7049e192436f8699071e26dc4ec854b135107e624e84af074212ac1fd82e305ae1b2c0fc861f163907e6252849d087212ac1fd81f88cbb0b9c16e82d703d21c12310c04b07e712ac24e83fb0c3a0b8c16b824d0c422a6c55d8b1d07e608fc08d869f10dd188616b82e3049a12ac24e83fb0c32087c324811b10e617e42df86208a5709d4110c1b3035d0246035861b0c2e12ac24e852b080214ac1108091137e127425783a115862a7c2558acf07f60eb428bc353084219241e643ad8c32185c55f8517007a0eb4118821304ea175c21083488a57088404889bf093a12bc1d08ac3094a2b4c295843d06a514ae55f8517085614aa048c091044229ec32ac06b0cb208c454f80510bd709d4109452b807a0d22110c5eb00d6186c30b84ab093a0884200c5391dc10886255849d07fa197424e84af0caa0e842f5861b0c2e16442008b07044227341c7852b0d31100632e865508022bec50989dd0d670fbc35944018bd6186c30b849d095e0e842c8823109561d2c10982750362059419984008e971d2c1c789b68cbb19542f5809105ce0b5c53b81e913660e3c0d882750cba0f84183465d8c36185c32e474d84262aea3a5caa713d6196e1f7830686cb01ac30d86170b1e08c41b2465585ba0b5c3a685950bd717ac32a83530842196c3a3c747071e271c77489d88e8f1924183465b809617ac32a83530842024432d83cd150d195624e84af07420df402580910ca9187e12783ac8bd702442f5804b0d96187c57c8ae513b2291401e8707885a0d2230fc61f095e12741ce80910bd6012c36587070c2e1864252843b0bae09d425583fb075a08c429583ed0c47084c553452b8c3a186c47d852b11f205940d587d30e96188a39bc49d094a10ec25583fb05c60b5c1278649075a23dc57c8ae5085a2912383c4ab093a0fec30e861b163a2c1c1f983ad11f614ac47c84d702ca1f4a2f5c4af093a0e7425582e305ae2a5c5418385049a0fec1d6c5eb0c36185c1d646cb8a2e0e144e146998c32185c47e888f0b8223fa30fc6490d32187c255849d07f612bc36f81b103c60e84365861700be23fc1c787468dbf1274257827500960e841a984210b961b2e2fc89d90d670e3c183404b80d60b8c16b804a8d33024454b85f90a31187e255849d07f616f404884af094a0e7421c86b303f31924257849d073a1a6428b81f9070a270c57281e30bf2187a359c4a5093a16f421c84ab07f6196c54183850d3119660f1817286cb084c1b283cc8c8717e42e5409182b2165404846318bbe2c0228cc05f0a3214943f745018bf2017a048cf6d02b212ac24e83fb101a190c0d881cd012218c424e84a5101a10f40ac82d705c6093430e861b091e0eac2808a4515f22adc13d842f113e227426b815e8b2b01ac30d86170956127417182d70496165232aca7b0cb60c1a328c545125114061f685008b2b0ff42ca463d87ea0c1a2f5c61b0c2e17ac485811a8bd715a42b788668b8718742f585c309b6135c45845c38c3a186c48184d911650cde1c7830282d312bc2528101838e0dea035c10100c201ac26782d705ce07a40d884cb1eda1c1a047c2e91ebd01ae255849d011e13341fd810100c212e430c861705d2129419b85d50ba610ec7af8649093a12bc080806107420d3c26684c900d605a40b381ab0d96170c31e838f0a26195456745c3871e2b12035c10100c206b439b87bd00d61e5403386de866f023c2668649066d100632885c30a261aca19bc08f00e606c40b381690956127426683fb09920cda1d6c65911fd0cde1d68401066e1532365c61b0c2e23fc47d88630e9615ac587407385ba0b5c141406b80d601cc36545eb8c3a186c2f546b38ca2186c30c86b30b821ee426b889287e72b4c1f98b1c8cb7196c54b474b8c3a186447c88fd0a0a1ffa39bc61d0c2e209441485131059196e53d83ed150d0cde30d83370e95188e26b8afc8a2f0e2c1c78abe87e70fb457d43378c36188c784851682031cdc30b84b90c32040432d84cd13b2133c4df85d308423ba44e341018cb6133417182d7049e196c26784cd0c2e12e430c87370ba610840f181ad099212d430e861b095e12ac0b5810116062b3c57c875703260524587833712fa15742928321162e2314781883a8203196c0f1816b099e133430b84b90c321cdc2e981ad093a129421d84ab07f6132430e861b05d212bc17381010eae064c0e383370146021c1a583f30eb222fc28a86550ad2230a3acc61d0166145445447578cb6127426482e905ce0b8c16b81a9024a196c0f181ad05ce0b74041809903951cde3ab865b099a) (ReplayFast.packedGroup 6 0x1ac43a492d8a720ffa2c3c317009601ac1888587125705cc493c4af093a078c1cf4587862e012c03583130b0e12ea490c59b0ad6084c559491f832600c21e3c8ff00d60f1c43acb13097614dc29c8b0b0b362c3a1e3c3c711fe21d4453c35b15d121d61ad806b097614dc29c8ae30b3622321e3c3c7062e01ac1a1837d0622012a1e3c8ff15d20c5c269806b10ea0c4c1f08ad70c3618641e388a7079e3c4c571491d86e223a247fc91d11fe017c2df85bd094a127416e82d7087e0a0c31a491d91fe16f430e8619094a127421c872b1261246630e8619093a017c30d893b095622342b483ff124924362158af0921716f43754909955e1f7450148ff91fe0c5c292804b00d60c4c1f0887b15e1241e2fc8570920701ac188468780d61a1a47fc52515bd23f6549880d163122e61a28001028522de0bc815e90fb064c0a947c38c3a186c45c87c309ae22da425c4a5093a10ea423c61b0c32185c423884910fa212a408c175102123ee00788ae91f3186c30c89350b82227a47bc54505e923ce00782f891db0df4465c31507c223263738352841b0bec1ec8a5f041a2a9a463ca13149204a44ee48c185ce0b8c16e82d7001e00344c648bf82ea1f4245ec175117706cc3e848b587b20f22459c1d502bd22c601d8002915f0f6445387e38fc60be2453c3d9078d229645281b09137186430b84a5093a226a452c6190c2e129424e82dd05ae0a0c44dc43b0ba5226629f82f891273dfc305487b88560f322c3c58710f5083610e820c911f2acc504823d1525222e57683d91601221e11e82128dab01ac1cc80870daa0c42026c0350099220e57c85f915f5220604183ff1ef121fe58385f9160521f62e0890890f70b8c16b824e90f3064c0b74877901e0b3243acadb06362afa439c2e705c606a404c802d10e3029402c486f80b2029401541d39602074c583486b833205c2433c2030a61218e292850e90c315ac26f48578bee146a429c59b09bd1a460e68690909f06543f9817102aa0994160824e909b0c5c189484193fe27f4175483b8bd23dfc7a94835846205c23f2c4bf033e0cb43f28153062208243e9466380121f7a32ac6550cc520ce0d98ef4905b0a740fe82ea9057266c4cc82ea905328c451782ea904b0f642a44815847e083a409c2090a61204610a81548fff05d43ff480b82aa20160ba81608fff1f540aa47f389921fca3fbc5e508920fca3fac31b1a311eae1f887aa876f0edc18847f3832a05ba3f7c3250d611fb61f0830e8fd31a3c33747e5897e067c19684fa8fc70c5c1f083128fc30d6c17d47df8d320bda168c5db0ba60a6c2f9425584d61652128c25505a209423eec24104251a6618b86988fb3090c7794229845215823ebc31706211f5610a820e8fa70edc29847cb879e0f223e0c21507111ef62ee850c8f7314942704197832e05ba3dbc537097a12ea3dac41b07fd1ece27681708f5f09043b347ab8486031a34ac1770d291e9e00380028f3f090c0b147958c960b323c9c64b0cc51e261e4800305e20c123bbc35b06891d9e10e820e8eb705dc0af4759813200ba3abc22d1f151d2e118817502e11d1e0c981508a8f166c2a347378012000a370c267049d089e113819111b51b7e1de80a08d9708ac0ab46bb842a0542358c35b1f1d1aa610a85608d3f0c74182469d87da0fc467846998d020c4234bc1830d2b001c0a14691846205ca347c3e106fa0c52346c42d0ce20c42345c17502dd1a1e1be8310809b0234002804c8d0b002c0a1468384ea19b2291c5dd0a46142a340c37d068919e629b8f188ce30df41a4466f885a0f32336c577079a17dc21085da825f04bc7a340238262008a31bc12f0c6d199e14686668cd304bc79041bf8c2206fa332c12f1e45076620681d88163184405846578c363cf22d3c6130b4d169630985a481ff04bc07f46018c1e18022d1c6130b45179e30885e6812f04cc04b40938266024a068c13101a1033609880cc819f04c406745e98c2217a22f6c6110bd9195634a86868c9f1a54340464b8d2a192a324c6b10d0918a6358867880831aec02046258d761a0a24ac6970929188634884948c3f1a3c24a460b8d1a1252304c68b09290b3633682cc808318a4020411d825a047204ac1330129047e096811e81b3186406c409f8276027a303c1330c4918161368f608beb09b479840a38276028a050c13b0141042609b8108824b04d409245318c3a14c2297c61d0a5d14b630e852c8be718642fa45bb8c3616ea2dcc6170c1516de30d85b88b2b186c2db4123826a048a093c135024d157e30b86088a97185c30345178c2e1812232c6190be51156035865685430a842324401862e13720c5c18b059a19a41fdc6a90c9d0fce16684951e9619ba1d6c66505990ba616686710cdd093604c805a83f3084c22a83cc825300ec0f64091839a06c2034c5f915d1012e035861b0c2e12ac24e8069080212bc24e80911586012c09483a10a2d04a609480910ca9012e034812901222b3c54f84ab093a0fec257839d00960eb44df4091895e12740fc809107420d4c2108746812301a4048812900d6078c32c805102de08c413a824d08423c347748622849b066c41b86190c2e157c2e941f98252012c36584af093a0e7439b412980d204a44068a7a825301a416b82e3049a12ac24e83fb0c3a192410f811b10de)))) (q (q (q (ReplayFast.packedGroup 6 0x16341f08af108a621ec589445395e212dc30c8617129107c60298a6700d6186c30b81f1097a2bf42298b0f0b862c4c2fc85730fd608c40bc8171151d170e25b86190c2e175413a890888a712dc035861b0c2e16342c783e104622bc43e5861b0c323e4c1c441f180a6299c007861d0c36130c58584ff062e114c17c40538982014c5858453098212ac25283df0982014c25f8afd012207c42e18adf095e12941b8861b0c2e12ac24e88d912361f6c1ae85130a2a13644d088f5104e1f0c1cf807f10de0ce22e1cb0b096e01ac30d8617054907c602984c1161612fc57e84b700d6186c30b81f1054b166c587858d07c222d457841f180a6024456f84af094a0dc42608b0b097e2bf4106835d134207c424e84dd062e0c9448189750eb20e7a0f8cafd15be12bc255849d073a0ccc15285c280a7024425f84c103e22b6c292805305272b8c30e86190956129456b83df029f0f6448b4053812212bc252837109822b8c25f8adb0a4a08341b489970c3a186c284829301221304571861d0a8214fc0298843029e200a106c61d0c36083447487cd0a7e136c17a41f1895e02442528371097e130430e861903e22c041ad80b306fe2c0c2fc8b070dfe23ac02983648dff185c30c84b70ba6108433ec51306850dfe25b806b0c2e186c2c683e1097e1304576888b079107c61ad81f08527071c40441f18a4a017c2578091094a0dc425f84c1096e01ac30e861b0c2e183410688e90f9a098426d88a90cfa252c37f88d70816113c0f88b170b4616343558edb119e11dc1bf869283e309842fc85ff10c60a4c0f8883a8cfb187430d886911d10d9630e861b11d214fc46b420d8c3a186c30c88eb0f9e135c477409180d624fc048867d03660d9410685df0a1223c457a84c112ce297a106c3650cfa06cc04885bd127e12dc035861b0c2e006c441858f046225e457a898d0a4a141c57684bf14be003c0d7827504192636048867d0366263449f49798c3601ac30b84b7012216f41b2801b1106163c2c6867d036624fc29e84bd098223c4292850b06aa06b41a78edd1db60f021b2c67d0366024449f83650a4a25e44c6c50b13130d540d7835104ea10842e44979812224fc1b2852500be17e433e81b300d6177c2848951162e13045378967801e012c17b81ad062e0734188895786fa3d424a8c52500be1c9e2df895686cb024433e893f096e01ac30d86170e4e12f41b285050bbe017c2fc85bf12a22c5a1b2c091003617e42528727097a12ac1ef84bf0cfa24fc30e861906ca2c5c53783d9001e245c28382fa86cb024425b806b0c2e186c2c683e106ca1c9c25e8ab3096e01ac30b861b0b1a0f8445a48fb839a06b2393c67d012224fc393801b0bf22c0c25b806b0c2e186c2c683e106ca2aaa393c4b700d6186c30b850500be17e42df8951160519f6048893f0e4e250447d8091127e1c9c02f85250036177c47884b700d6185c30d867d0b1a0f8425e8365156523c657684bd15e91c9e49f80910e4e01ac4788aed0a4a143c28683550bbe2bd42608a5f069e0df428f87d1039a05d40bc816f150d23c649f80910e4e16f4252849d097a2bd42ef88f10a211c9e33e8727012224fc4ab85bf0a21255e25b806b0c2e186c4a8c7090b191c9e393809091e30d54478467d812224fc33e872786aa0d442de87269283017c281801a8cfb187430d84010bf2006c2ef88fb097a12fc535800f0fa219f417b48fb80be149430d86190c621304531800f028e0bec463c215079e0e22430c5df0a2118c602f801b0a4a18c2200c8631606144425e85df162d0246200835306fa012c1cc86170c3212dc2e982dd05ae231c141809088032504210893f096e186430b84a5093a10f42ea880d04ea012c035840110c212fc4a88aa7156623ec5284951897e01ac109823112a20f341e583e107b223f40b884ed0625254657a8ee514bd2186035886104260844118895115f22a1c5768af502e214940ba885292a3187430d8619079a0f2c4a8852500be15bc58b8f030a8624ea4a8cb0116063c0c2b7801a90c301ac55b8aa715562acc1e685250b360f8442684dc880301ac25e8861156e2a9c55583cd0a4a0f8402f83130ad21002430c06b0c3618641098211046208541c483cf07962be45438aed02e214940ba886100bd2506252849d087a186c0358617096e163c2c683e108421864255849d0baa09d41fe849d05ae049417382e305ba092c4a08951079a271c49a882892a30e640444941879a27ea49fca03147a12dc578893f0c32185c4a08b1312931b9c2e949418cea2bc249fc06b0c36185c1f083f10b1a2c3a49ec3f107991a2e34587d0926b00ec78b492f805613b4016491d870e3daa47fc3850689135602583c791fe0f1c26a89211626187430d84af094a149448e4921914e2c4a43ac2310cb1135643a84d5078e0c5c343861d0c36149403584a5093a3d4426f81cd02ea05bc406843b14362a1c216892e90eb13541e3831700d61494343831307c212ec29c8ae51ea2137c2ba81cd02ea056c0b78a828b0f01ac25d44d5862e01ac26a8587062118ce12085748b0f01ac257849d124e0e7c0288aaf0c6605ca26ac80d151d0f1e47f88750b0e0f1c21084d500be248447f804b062e2ba4481837d114e0d1401f8a48924301ac30c86170976175c29b853904ea24844068a9690eb) (ReplayFast.packedGroup 6 0xe7c03f805a80d30e9403484bf012200640ba806b095e127417382e300960c441cf806106ca06b40f1807f034600440d681cd097a02040af8a92810312bc04884a506e20d6c0d681cd00960bf425f84d30c3202bc29382610102057c526408181021fec45686db0372103c3038117064d0d962578091093a01a425f8019009601ac188839f074a12941b882e705c606cc20083650345100616e82e70396026479b80a500590d961be84bf012212f40ba819b124e0d94535835b11710d962578091094a0dc425f861b0c320d6c05980af0a2a208c410808112ba002420040af895e024425283710c3a18640f888eb015e0d92200c35b0c36186441188210a7e1f821d2c069097e00640ba8a6711760064257809102ea01ac24e804b06220e7c0d681cd03c60dfe0af8a8e854b15040a24081801e14fc17d40698122006425784a505ce0b8c04084c106e206940348019012212bc24e82a500960e7c48142a585ba0b9c43981ca82ff06cc28740818032024425784a501020dc40a6817f15fa2c041ad80b303e20dfc39342618c36186447785050ff105fe0bf8019010212bc04884a506e2052c0ba8261054a0c6c1d28ac713421a1c1e0c03906ba0d12152c4b700d6186c30b82a509c50e96257849d06360c945638975120609341cf426182fe0064040814d095e024425283710a4a0d6c0f8c61d0c36186447588e90a8220f20bfc4af012212941b8861d0c322c2c292835b00be23ac025890308a60df423b408180320b9c17181a5012212dc0258903124e2292034c0910096240c49381ac80a710b41e540198122187430d81f10782149400c805309fe0d6c56d405383e200641ad831703e20f0429280530122296c56d84bd15c6003c33f82f880330f040f8852500a6024430e861b0032296c56d885b09fd0066034801b078214540f885250a5205fc0258053012212dc035861b0c32185c30684af093a00640f788d310461f3c477839f06120204130858d11be1e442b4840708e604b415b8a6f0b4a1a8c35686b905d218040db8400803301a4048861b0c3212bc252801906e223ba00cc61d0c3613fc03480910c3212bc252801906e222b200cc1f1078214944a3806900361454293817f00960bf4048860d081e00641d286ff160e0d0c2fd84230c41006630c84af094a1274193837111a6208c3e7839f00fe006436d43c180d205fc02581f1012212dc035861d0c36186430b84af094a241426d858d061213fc1e08adb06b60dc447544db895e024430c861d00d205fc482801b009607c402984a509b60dc4475888d0bf2229c1ad87c289b7187430c81ef11d6186430d861d1276006c04884c3111a13fc2b48309124907be04880fa80d305fc02581f100a6024425b806b0c3a186c25784a506e201a426d84c309fe0cb40f7805f0a8a0d6c47487cd119e0c2446e856914de25f40bb8573152d1516035861d0c36185c2c6830906b6233a0f7c317095e02442528371096e01ac30d86190c2e12ac28180b30a2a15142c6830907be20740f788d1119a06ac29f85d508a62c622a2c5050a0612bc04884a506e202cc31c87cb1632151453947cb896e186430b85d30ce710841a144db80d212bc04884a506e207c425e84db0a4a140c05986730e4f1bfc43f467383e2136c29284bd0a0612bc04884a506e202cc29e84b70c32185c42588f10ba61c9c58344db89b6185c30c84b70ba61084034817f03e2170e1ad834289b7017c25e8069095e0244252837102fe012c0f880530c3a186c2e1887f09b618e604885f90b7e22341a145c380be12f42578091094a0dc430e849d0872170c583835b0b7e238a2e1c4a50122127421c84b700d6185c30d858d00be12bc1b8861d0b8616fc26dc8a714e6003c26d45c38c3a170c480406983e20244034867315ae2ba42ef8ae3097a254456d45c3861218e2034c1f101222b942e184bd15b6149402f80690f8712f40f8809115b605fc0358f51039a05bc4068a828b8702440298a5b001e07c430e861b0b8519ce30b8619096e174c210809100d6186c2c683e1079a2b5a23bcb190c2e186425b85d308420d2401f8a4088a712dc035861b0c2e17e42df8b170b1a0f841e68af482ff114c0bf835b03e1114e257805308a605fc1c5837d009601ac2558311062e0ce47b889af05ee127416b88c101320494042445382fe012c0f880530c3a186c27f832d062e114c358895c88a70d6c7b8417f86fa012c0f88053012201ac30e8619128a296c229801b0a2611dc3f38311062e05fc56d84bd15c619cc48b867f87b22b5a339c09100a6296c007897082ff187430c84af012212941b888eb06c60d9c007861b12760984269817f098625c429e86190c36187449d801b0c1a245c1c4840b042a1a4c24a86ab0b4617fc0a381b705d1114e0f88091095e12941b884530a2619fa229c09100a6296c00781f10c3a186c22985c395c6130c27f831705ee14242a2c00f028e151417c44538122014c52d800f095e12941b8837d03e2187430d84bd15b6114c28484db8f9a23a426d82f688a702440298a5b0096003c035861b0c32051c10a8389079e1f5c17c41f188a62c3c0f885c3162507c62298b0f03e2024456f86170956129424e85bd0bf2006c48684390ce62bf425e83df161614fc4894573924e05ba229c09115be12dc035861b0c2e)) (q (ReplayFast.packedGroup 6 0x1f4281883100fe1ba203ec61d0c361ea403e86e4837f253c4a681bd80d6186c30b8f4c81f712bc252837101f5042600c806b0956127449684ba81f7042407d804f00be009c30e861b095e12941b888e904c206f418b81c7134e003417b41bd804e012c00c806b0c3a186c27b88ab078e2c1a07dc0fb004e0064035861d0c36042453981bd10b613da0dec02700be013c30e861b11d204242928b068213013c025801900d6186c255849d05c60b5c25d8539049e0ffc42f8315015a087a057c479056e0fca027c01900d6013c79a804f004e2bec0138091149210b4384804b00d60b7416b8315015e249c382404f85c60b5c127849d09560ffc02781bd037e009c08486eb15f62c741f8856b0e661dcc43680dd14910426025806b093a12ac1ff8315015a012c035849d09560ffc18a837d0122203450d8a87007e1c1a056c06b12550156385876501c21d8a027c055037a186430b80ad1096175c0278275003202ac3fe8157143e29047728a16815b013c4068091007e012c00c806b0956127425d8539035a0ffc18a837d124e1c1c543404f894a0b74084804b003201ac30c8617095e12ac24e804f0876175c25d81ab0a72220202ac0270122129424e82dd1492042421f82a500aa1ff40568afb163210b449083d911a90a96252849d087e009c52482a5004e024400c861901561ff457d815715762c642168a73043a2122152c2a5094a127421f80271492017c04885050ffa02b457d8b19085a14fc40042a5894a127421f80271492009c048861d0c320a94498842d15f50a9601380910c3a02ac3fe8afb163210b42a0884484a70264016420d867e000a07fc0ff0c0e18bc32241bf895e129402f83710165045e00c858680bf2bc4048805f0cde28f202fc05f161e0fc4501407389c61d2c2ba405f804e045c589402780960244035802700be2bc4034c42b0299017e2de84a5093a10fc0488027121a012c039802700321874035861b09ee0cb44ba8009062e13e40ba82e305ba017c41b8a67037e2c3c5788aaf041a01a458541bf8c36186430b85f9003624dc15282f9028a231c585405f8122012c0398253004e0d5c1ae80190c3a01ac30d84f7065a13e4269861705ce0b8c0d1813d064e2c3c2fc805f003606fc0e38806864f009c578820d064d02ce4a080b2804f0d9425784a506e20244485835b004d01a6117821d108d009e30e80b3004e01a447181ab0a2a207a1b2c04b00e6006430e806b0c3613dc18b832d012210ac358896c864f04f40488af1085612942de849d087201cc25783710c3a134c30c84ab16160f7c1ec88d51222243c1ae835704a606fc0e3880084bb1494280407380e6012c576809108562bf425285bd093a10e4035861905ba0b5c51a8283155609ec31a88a10a0605360a68342841b0064035861b0c3214d432641f1839a3d92039c72b094a16f424e84390c3a18640398af10a4a017c31a8931110609d42ef8af508aa08c43114073894a16f424e843903e21494039863483e307c4025809100d612bc24e83cb079a0f8418a831306fa0e7c1a18355095e12ac1ec8339161602643fe805883e312942de849d087207c41068091134200e41298346841b024412e820d133d097625784a506ee0244129825c852719c418a425d8c3a1494471420d80720d841a341f1895e12941bb80910c3a186417382e305ba0b5c2158aed15e220ac1b080b30b7e149447541ef86b62bc20a6c37d0e120c520a5c23d041d024656f814b15b6149400c84d50c3a186c30c84af095607c4571825d01220ce44618899118902460f88ae3029a296c25784a506e22b7c0a58adb0a4a024400c8193041a0da40f7425d829a296c0488019001200344b4899703eb064c0c441f1829a296c04881f100121d5c4b441f1829a296c56f814b15b6006426a82f70f720da40ba81ef8312265a0a6c14b15b6006426a8adf0c361864007814d15c607bc7b882f90a120f3c3e0814683df0534571800f15be052c56d85250032135417c86190c36187425784a506e223ac56f8019079e156c29a8918829b003c56f814b15b6149400c84d50a7a0be426e853f0525052e048883714b6003c00c861d00d6186c27b831709f205d456f86190fa205147b882f9042a141c28483cf071224ec2a18ae2822f006429c8586815f186c30b82e305ae092c2c84091950602444068ae881232a8c2de8a83094a127417182d713ee092c11e84390bd60eaa040c8a101b61d4a034c619016623942e0825c804f187430c81f4803301a40f78019010212ac27684af0672009c0a5805b012202bc08b8996815f0244193806903de0064040814b095613b42578339004e016c252849d087e064c0a684c102ea02bc0f8861915fa2c0451a85df06b610c447241f18c3a07c45858a410a4a0d6c21888e283e307c4129c35b1dd507c605981f10a4a14541bf40af9632094c58980af160d0c9e04884b71135020603482e300320b9c276804b0102069404884b700d6186c30b84ab093a06b44938165062a163c1ff4081803201a427684c305c60b9c0d4802703de1ff479b4069803205d40488069010206cc0a587d114b5020604884af094a0dc4048806915be00640ba8081132e045c52d81b90d09045e0488adf098212fc0a68ae315b60da4057c52503e10206025809100d612bc24e81ad0622) (ReplayFast.packedGroup 6 0x17402c82070141042603d868f018d02de0cc824702e1006600c882c80d7006405b404f803214ca025c0190965009e00c82ea80370fb4180401980360064035861d0c360b9c17182dd05ae012c406802710522a1c08b89c70076013c57684f7065a1cdc4b6404f8096006c4068027150e2bc40358019097614dc57a853915f2013c2cd885309ba05d418b816f0d0e05a2013c01b00d6006425d8539101a127416b8027148a2c3c54b8117024e04245818525003614e455b8537162e187430d8619095612941ef8efb0f36245c48a83cb0a82039c1084109803601ac00c84bb0a72009c29b804b0c3a186c27b832d062e3bec78e897c804f006c0358019097614dc2de861d0c36042458588fd029e17440d781b10366073401381d309f220dc0ba87d114d5009e013886306aa255c1a7414f803601ac00c8027097614dc585835306a20df41aa814f1602086643181b3035a05a60e68f50829f006c0358019097614dc2de88fd0c3a186c27b8837062e3dca08bc06b0032009c00d84bb029e012a084c06b0032009c00d84bb101a012c0848a77022e053e02883990ba20d4a08bc04b0212287c03580190c3a186c4db803b022e2aac27b832d0e6e258a08bc109136e0b5c24e8127155e287c30e861b0a4a166c3d4810b13d5042608b827502d204241eb83d30c32006c30b85d70842012c0d881cd035e01ac00c84bb0c36183424e82e705ae0f340a783e107d2049c0f4831504ba0df414282191e06150c28f85210f5a149c29482ad025a0fca12ec01b0a6e01ac30d8617041e08c42b7856d02e217d442841098036203424e82d7021105a630c801b0c2e045c13a85d7023710841e54109951e014409389d1147a006c0358019097614e417182d70212093c50183f102d1045e00d8109022e0b5c171801b00d6006401384bb0a72093c08d85d106a60df440683f113ce05cc0e682130ade14820b4c10b04821dca08dc01b009601ac08d81090629046e30c801b0c2e175c21081b1039a0df410985210ade0f3208bc61b0c3208441e485430ca102ce210866a811f0d541be834e809f1494578401b811e006c5578a8f15e2013c77e814f13a1013e11e8a028037023c08d801b0096045c17380190c3a01ac30d84f7065a0b8c27c81a302ea013c16b814f03d2191c0d688b302d22a5c2fc80b2829f012c013806b0732232a08bc11b022e006c29d814f011e013c013861b0c32146443f852504ba17042df8211118e0f2a0aec17502b9006e08b8535029e023c027801b0bbe0a9431885c1111e084a152c08f1526012c013801900d6187430d82e705c613e427b832d02ea068c0af81cd03aa06b44ea81c70da9006e00c806b0c3a186c15284f902ea0ad400d808f009e009c549815f0a2a0972152c04f004e0ad41528b00856b023c027804b004e0b9c16b82b5036614441aa8351069e10841cc86a503d20c9e13a81b0856b023c0258027009e0b9c16b81af035a09d40f486a5073207be2108352829f046c047804f0096045c013801900d6187430d8a7703de14d455985df029e13dc55582a58a4a0976286850b036626220a7cab30c3a186425584a5062e09744b1832d15560f7c292814e84bb097455582a182fa1ee212ec01b15660064035861d0c36186425584a509f205d41ef815f07b2145448b41ef8096023c027801900d6187430d8ab70bf2250428c84f7065a0c5c7c7896282372a9c025802703de0e640478a871df2187417182d70496046c432816283df1974047c2dd05ae023c38241bd81021e92047c1bd03de023c027804b004e12ac252849d05c60b7416b8283087a0ffc12781af06a2123c0d9835504ba218c2a6425d80d6127425583ff06260c5c41b8f7114de0fc44f1408f83de078c04781bd022e013c252849d05ba0b5c29a825d0bbe2acc4ea8283148210f4504842f04f63d9a130c1b310c509760de8027094a127416e82d7050610f40d78351015b06cc05641ef83c6023c0de811703de14d457a804f0bbe2a9c0138619094a127417382e305ba0b5c1418829087a06bc13d83510d4a1e1c150821f81ba1d120f7caf9009e0064035861d0c3609742fc894115da13dc41b83171ee2297a0decaf105ba0b5c14181ef07962abc08b804f0c32129424e8a3d087a06f413d88f9114217e429f8b0f0a6a2c2a0f7c04f085e28f20dfc035000506f60278a3d04f628f40278617094a1274578843d0e4103ee40c881b0b7e205a056c3550a2101fe27088330a1d01f60ba8154809f012c013807d009e0d541a7839913ba00ec524407d80fa2c1c0258027009e0d541a7839913ba0df4589806b1ea207340ea81b1153609d40b982310e9901f6025801900d6187430d84f7065a1cdc4c0404f80960064035861d0c36013c58384f7065a0c5c7c7898080bf06cc0d6404f9626009c025806b15f6218c0d981ad039a23b47a84027804e013c509804f009601ac17182d7101a04244f38315037a093c056404f8c361864027807d00fe017c084892880bf01fc03e805f01f6013c30e861b0a060424491409188f20adc7ae407f81f6009c490407d81f601f41f881ef012101f61f0802700fa0f9457d81bd15f101f601383e1037e012c035831500be03ec4a0847301220d7c1b08359009e186c30c860d095e127434986210d7a18bc30082c9056e0ad41cf80610126))) (q (q (ReplayFast.packedGroup 6 0x7cc0fd872910261d3a2bcc095162204dc25882e50c410eb62ee813701f6025425882e5075a175c58885790c433d5458285ed8a4a1d3a2bcc095026e04ec36284f112fe005c00a874909ea1c92278c13b027218d427a802a875b1774256849f05c20b541d6854b0b2a14dc2ec43ad8bba04d409b871901f602542bc85810e6a02ec2ec8a10812b127c16a85bd0abe02521cec13b026a1b1c0fd8782848b04d409b878501ba1d0a10fc135026e087a0dec135026e04e437780dd0de5062e06d84570f4903ee09a813702721bdc06d86f0819712c417284f11ea9025625382db0b7a119409a813701fa06f4343873f1142115c14a878108f20adc09c870102761b5c307849f025612c41728531113a14540fd83b10a2603ec448818b073a0e7c03082450c4218241f9862f0b420254065811e848b10242088897061222120c5c4a705b616f423281bd0d0e12c41728531113a144c09d86d703f614542fc81350f0204dc39f88a108ae0a5423c82b702721c04307812b05aa1a3c29e86b103d205640c587bb02ca215405d8259075a1984122418b83f6005412f82e903161adc29285ec8d6304ec36b84b105ca14c444e81fb026e1cfc14a81390e0204d43c0812b00c2078c35386b10a4a058c544859f15291a3e25382db0b7a11940de8687112204ec36b84b105ca14c444e81fb026a1e0409b873f11420a5423c82b702721c04307849f02561a3c1d0806103c61a9c35885df02c62a42358c16315191a9e05d82590f2a047a347c3990d1e177c4e7810b14011a3e4e9810b140906f609a81370b8a17040de4687826a04dc2df821f843e1e1a20ac41500950b1616281e9099a16e2342cf7d062919fe6b3810b18ed140632685008cd704c409683ef0185081e13885550b75028e10380a28c9b0c4c1da831487670d441d9835283cb002420741dd83ca077401343738932126c18a8373061d14ae0a3852b042118c60d885db03ca16e2167c2cf050212ac24e4065855609f43c9811c80c7018c253849f0875018e0328063069618c4326837d027604dc18383ef00b22612326c06500c600dc1be86310cb6277a180c1cd0ac90196032806306960efc175866a80cb018c1a582eb132600dc51140638c9a0d3c1aa8301027604dc0008063139600d401d899d1e36019417d467382c6084c338c1cd064d01961e7813b026e04e400080b900ae08540d981471429018e335834f06aa04ec09b8f1b00c626b47b88317064a18d44a94063869e0d54000806305ee0c5c192863512e5018e031830109620b947aa813b026a14947a8806f00ca1b3a31ac13b027200b2180c63108420c043388635098e24f44f6865d079918d631a849f094e1edc21e46718c9a275c01d8a428cd719ac01a803b130d19ae4c18037135519761f683ef141518d6326865c86030d3c2cf83010c6a197632e89d3007628fa32ec63108423c2a32bc22f017101c61f783cc80c704ec09a806d00e2018c3644651863a0c0a326c13b026a0212318c63105c20b6c17282d5145e00dc4154647827604d41cc80848c6318c44e2803b145d18c63188635827604d409b863500b11916511831d12b118e609d813700ad18d61a580848c632b54318813b026e00e401e898300b20dc625884a706e118c631882e105b60b9416a8ad500720bac415463195aa04ec09a808506fa0d54339462392aa05dc4f0461d85c204ec1728139005600b40a781a48c3716a42ae4619819a0c7c0e7461788f20adc08e460d852a17a22fac3cf017117565cc831b17150996136826502e1163e0e286ca8b0f0cb41884573871e1a82067c2630826033c353809480cf019c159811e84cf099c0ff8165034d15be13185a2883b10bc1e54415883a105418944a3892e128c1cf456d86a20e4c1cb811708ba10f21dfc399069d0ede1df83b71ea915ae26782dd062a105c19c4569845a05522a6c4c909f515162668f34845708ac013454387de0f222a0c193097e13243f9815510fa0de60b882c104ca0062137c09f04de09a41bc81548a7f071c0d7409f8056027c48f45338b72176a28ccf2d004d140619c8312844b08940a844ed835e06c40e281c109d3078401344e383561fca21fc4bf087d06260e3818889b712fc26ac4c51e69074e23181d289670c6c17b44af85fe0f32255c2c5057e06c2252c2c11e7512762eb84398bb614dc2f941d383a610e42324493869e123e1a98311062a01ae23d806a88ef224c2f44455898e1f920c4c18908aa055c0d781ad024e0a5c23b44858a4a01fa23bc1ff004d11560e3818904da055a229c19302a60a740aa443f832a054a21cc29b035d108e43e819306f312d40b8437586f2128c1ba440f863a0bda203c3cf0ac1100626487b6853306c414c81ac8413076c10481ac87d312142af43d7833605ba1e9c5f90aed01ae20b806a84ff09fc0d743ab899e0eaa1e3c1ad0572099c10243ab82de099c0d882b906ff0dfc0d843a5899e0c521bfc1ad040b081414c802686cb3cec0b54361838206b21afc13b0272064c0154359827604d41abc1e301050c0625384b106f50bae09d813700b10b9e1be808485c70c6c27042dd899e0c4216bc2bd0902049215dc23d02c10ad6051820103590a962c1825484e7122c24884930b820ab441d425d84e6195a0e9c2a308c9053e27684e8824f06b415d81ae822f) (ReplayFast.packedGroup 6 0x8c23781bd012a04ac10f85d708922c442928b05002e0914131841307e61a4c2f286ab0b4d005e09d81370d8613c44bf8017002a1ce427a8722808f04dc00880dd09620b9402385310e81011e00880dd026e0244396802302761b0c23781bd093e0b6c25382d50b72157c02a85670a720914209808108921d142f9853d008e15bc2c4858b0d461cf439885a10182019a048c023002211bc06e81bd093e04dc16d84a705ca0b542dc855f0ace14e402a82450826020422487450be614f4023856f0b120b142c586a30e7a018439885a10182047a040c011037a104c131813b026e037436183b10c2a11bc09582db094e1a4c35585a30a7a17cc2ec4055893e0b542dc813b026e037436183b103f6185423781bd05c204ac16d84a705ca15e405a87310e7a02ec12c8a010812149442085a90be628143fb821e808f04dc16d84a7089211143a2873b022617ca011c13b026e004406e86c3037a04d416482b70222043415982af01fa1cb439886210af21d0412283b1019e00540b287228023011c25882e501b604e4023870100aa227c209826301f604dc39f813b0dae04d43c082e102560b6c25382e503f60ec4011808108ca17cc29b80f901220a3414880f710721fc47c38559002200543dd81490c0a3cbc0d440f982721c0409d86d7026a1e0409b82b70222043415982af01fa033c40b8855075a004400a82670f75024604883b103f60fcc16680f90c822384303810b019902460fd8090804707ec2098263052a008c048c115021e1862011c29508ae0ec40fd841304c60fcc086802280ab03ec02381390e0204dc39f813b0dae04d43c08095095a0b8409582db094e062c02a825f04b2096c3dd88551072032c2bc889d01fa0ec423c81670be6165412e80810ace221422b84110121059e09c8701026e1cfc09a8781025614f42aa8551112a0204228840d08ed03ee02384b105ca185406dc5311139015602381eb0316015409c8701026e1cfc09d86d7026a1e0404a84ad05c204ac16d84a705ca0b347a981cf0c82238407d8f7f07f622140b387bb002a076444a80db0be616ec04084d309de115c058818d113a04f41d88505012e1fc402181ca82cf011c0f5818b00aa04ec36b80950196059c1d8889c83d704d43c08137056e0abc07e857910a9062e09b80470e7e04d43c082db094e0a3414a88390b0202020b3c1390e0204dc39f813b0dae04d43c084ad02560b347a988e11efe03ec442825d01b62254228840d0c5e0fca07dc8e10822152a06dc53d0a9e020422b85e880ab04ec36b81f703f61eec065889c808f025409d8135025604dc07d816701b60a24366804709121244245840d0812104420987990f3a1e3c3d18055016a03f40c581eb05d207dc0fd876109e61e820f5c4ad026a097c12d87610eda155412e418b895a0b8409a86bf0d6e18042b385950a7a153c2d240b5893e0b542bf85b880ab04d409b82a7055a1dd42bc80fc808f04d40b380db02761b3414480fb025604dc05a8761002a07dc12f818b01fa18843d0861507620a1c15387750af21e8c26b8f8704be07dc00a8135026e0b6c1728043008e015406881cb0c7604f40f5848c850f097c143418b81f6097c09d813501b61b34144812b0c1e0ab414340b5826a059c06d813b0d9a03ec04a812b026e0b6c25382ab05520b1c12c826304b61dd43d1876d01961e841d8857901fa02d42b385830f3a11cc30086bd0d26062c2c0c5510be502d609a813701b615e407e813b0d9a0ec414484ad025602d412a818b0f4a175c29e8b1b0bd21ad42fe86928af3127c16a85810b710aa60b380db026a04dc2bc82a9054e0ab43b4877501fa05960b285e3893e0b542f1416582ca127c17082db094e0b9416a84650be60eb40d285b90b1619e22f1c5b90cc2157a2bcc16701b604ec09a86cd09620b942bc81fb0a621e822d2c5e90f4915e60b380db026a03ec09d86cd02560aac14481cf063e0b342a5862700530344014801305ed13ce25882e509e63d522a5c01701a10aae09a86150c261e8406587a283e704dc09c85f482cf04dc16d84a7027207cc3a985f302ce15442a780b8850f00540fb887682cf129c16d813703e61d4c23285f30a6e04d438c82ab01f612c417287510a963d543a785790b4a0a1c14282770e521cbc2ac84bb02ce1c9426b8aa882cf0b841728149034a059c0d845a5826e04ec36281fb0826098c309853d093e04ac16a82e90d5a17b22bcc13703e61d4c25382db087310e4232454b894e0b6c23285f30a6e176c1d6c49f05aa167c2dc41f3826a04dc38c82ab02761b1407d84b105160eb43a882630826152c2d284d303e617742eb841304c6184424f812b05aa0ba435685788b4b177413184130a96175c308813702761b1424f812b09620b9416a8f550e9e07ec17482cd0d5a23842f185798af216922f1c6b70bba175c04a85e30bce166c58686618a7217622f1c13705ca12c47aa874f0d5a04ec36283b10826098c30881350e3204ac2f184950c5f043c06645e38826127c16a85e30bdb15bc2bcc5670b71152e09b8135012a127c25882e505aa2c442bc854b01fa18bc2698f550bd918be09a81370e3211e4308813b0d8a04ac310874f03f60ec417483f30d5a178c2d3462189620b9429845798c2204dc09d86c5025612c42b3857909a6169435682e903e7)) (q (ReplayFast.packedGroup 6 0xd0e639833f98e20f2c2168c56859b10d41a842c9856e044c16242c782ee0582162ccbf197a097410e8c94856f31cc1598c6f056b12d41e583c908420f841a8835509860bec139800916710ace2a18c40856331ac153811319090ab622c845f06a10aae194804a855300fc00142a79906097c64442a5995e097c65e42a39892097c6274295843a324210fc00f06b6087c0018341060d0a36183828b86fa2322144c1b311f50a1e3f0800100121ddc59c837d01b9083600786dd041a0f2a13fccb504be332a139c32d062509be216803f068d099e19f83ca84c708740a5425f86b61b7212ec00f0dba1524284814684b70fbc357425598e231dc122c35b05f60bd4000877705fe1e2210fc343040f12bc7b841f786360be20f5c23d0ce507663388162839f04e409b80b8837b06bc13a8ee4837708c42cb4115896e04541a841a98b9608c42fb8596831f072413f418d86de012a0c5c1af0392009c7ab84a702cf10f40084165843a052613d8210825701ac1a9411586de0b42089c3cb0dba0446210810f86aa0d42057c60f015d043609886a6813f064c04f40ff807e1a3207dc19304dd03e614a863681ef07841b240a381460ad207ac3ab1e5103860ed836080ab131402a40df882615ba05bc4c5016d0376263858681b7133c18940d986be1502067c4190549032e23380d8816b0d541a740b180120c9417c409582e205cc0c8818f09d10246151808188c21192039c4cf0975019e18d8f70809311341b540478886125c22040298a4a2802011c59b00e5005e26684ba8023088400880290092176452380471472008c00b80670a2203d42df85c11111019e01480490bb2127c16a855e80ab12f42d484f68093004451c8023002e1774288404780460dc2014c1370022008c5148017093e0b8409d82db0962129c17282d50a6200a452185b9093a119452385f9105210ac3aa88a311ce24cc49c86e305120ddc22b8043068e00f407f402989620b942988a39093e0b8416d84a705aa14e429a8465148e157c51f88290bbe10ac498867d1271008e0088a3905b6129c1a981b1035e0df41a881cd03660d5401185f3147e011c024853900510126008849f05b6129c16a8a430b72159424e8a46808f004451c85d9005321845234023947206c40e6837d093e12c40118a1903c60e842678029097612f47a88a32805314dc29a8a470aca290a011c4b105ca0d540d881cd035e129c16a815903d2191c011810102b2285430e86451ee1008e29a8a430c5a287200bca2906b628e2008c135026e004400b80e701c2188438d81390dda127c16a80290046011c2dc85890b3e162c38b870f017e280429289fc808f008c29e8029026e004400b80e7027604d407086c10c421c6c0fd861502721bb404a812b05b6129c07e849d055a1194588871f0a4a112414585e9160a1adc26482e91532097c12c8160804700a425c8023026e004400b80e7027604d407086c10c421c6c1d881fb0c2a04e43768095095a0b8416d84a70be6011c38f85d901fa11241458b11055a14940248b05082613142ca871c8053008c09b8011002e039c09d813501c21b04310871b076207ec30a81390dda025425682e105b6129c01485f30e3e1124145804701fa175c1568b110a4a2c1402484090822104c38b87130e3a1654275857b0975012609a8139026e1bb4256812b0c120fcc35c825904c61804387871d0ace0952023c4a705b617cc2f14029804604dc008801701ce04ec09a80e10d82188438d83b103f6185409c86ed012a04ac29e80290e3e112414585e90d6a1a4c206840908261c5438b871d0aaa02d438680fd04b609ca014c2db094e119429b80290ab212ea014c1370272044c05c40238022005c0738137026a038409c849f05b6129c16a846908da1c5c07e85b90abe16142c484bb0bb217cc2ab85590171005e09d813509620b9400b86c700460ec42988782804700440de8023048a104c0958135026e005c388844b009200a407e846d092a098c06f813b008e1b1a014c011037a008c122841304c6012409a8137002e1c4406f844b02761b1c0958029092a011e02380138026000a023c63f01a100a60088023048a04d409b80170e22112c0de846908521dfc2098135093e0b6c25382d50b72157c2b385890b0a176425d85f30a7a155c2b7867b0ef9008e0248135002e004409b80470052008c234846d0efe02d407e4049826a005c09b82db0962129c17286150c1e18443c180fd0f0e3d541d685f2805304d400b81370e2200440de8095095a0b84206840908221df43bf8779016a03f4014839d009201542db85bb040e160c2a7876b0ede087c147825b056219a202ac135016a04ec36382db094e04e427a875d002a1274015897e809304d409d86c7026e1c4425884a7008601241bd877a805312c41728028808f04d409d86c709620b941d883af0f061de4014c4ef1ea9008e0088135026e005c388844b02761b1c0de812b09620b94349860b092a1ad478f863f00461e0c7aa80cb09de1d743bc825f0a95008e0088135026e005c388844b037a025416d84b1094e008c29e85f3043e02c4281877b1f2a06ea011c13502761b1c09b871105b6129c30687870be615443b5825b051a152c0144017808e129c16d8439027604dc00880dd0d8618843a083b103f604d402380fd0c1e) (q (ReplayFast.packedGroup 6 0xc7418d865b16a112361be848d060512461ac83c6891b0e6c18b82530c6a03540c643c7896a078c32c869b078e0142103c08b08e20d54225849106a61084103848c89230d541be848d8ca212342488489174d1246204865b16a910261ec8408891b2e24244c3d90db911ce1ec82a6811711c41aa81a908e612f4045848905ee00245b7825b168d122618e831b16dd022e04c848901160d4a244c4bd09120b62245c0d502ea00aa244c37d063611fe32d8cf688e711c41aa844b03ca2dcc1ec83c907de2d1a238c1a908e211cc052c4bd08fe003c052834f06fa19441a7837d0baa0c0a052c099049a01640d980a5005605d40a1447f897a0d3c1be847f0ca21a845b744818ca22db223fc09900b202940158e031c0a05d423cc52505c511ce238844b069e0df42398651001e2e145ce8477843a14aa239c34f16da0c7416c447188e206a41a784bd06fa11cc23b834f06fa11e4328865b16a511e61a7837d0ca20d3c1be865b096a2d4418d8f510f7207340ba817902de2d2223bc65b0ca22d1a239c4bd069e0df404c824d00b206cc052825300560c5c0ba87d10cb633e43dc8cf688e3112c238405b82ee1a5402d801e88e30d44210834f06fa196c785865116a9115e1ec8cfa8353117c651845f192231bc10684bd194a329c22b835503520d4c236c37d0431119642d802c83773dc428784d90fa106a625e8ca706aa329429e89b9137a10841a582a707a20f540d485bd0a4a218c0db8f710a160f3410c83230bd211c444941a98842317425b84b5195a06a414f827b08fe07e410981bb1955115e65384bd194a115c59e8287864a060c3dc41a98842317425b84b5195a10f413d828703f2084c0d48caa88bf051c25e845f18e632ec232835500cd119622f8147097a32ec18d846185b20d3a22fc14708c211941aa806708bd119e07180c688cb051c25e834f06fa1a840e18c4c88c31104620445f897a110462644599ec6163222bc351069e11f41dac3a1013b027443883b48897083404c84570132130c228892f06a604e406a844a88af0164052892f09850ed604e83b5005911461a5837688970e6c0c64445863a10361ec82f887fb0f6402943bd86aa08621bbc09901170acc240808480b706cc045805a86cb063c013430987b2150a16cc37d06050b0e1bb83ca856b17742e942b381323b8c04282c302490a9e08d8352854b0df405a82f6853b0c6c3e880670a0e138214ac3ef06090a1e24b84a107f906f625683fc828f06f41068287028d033e06e819b02de05c40678308850f130c25a8295014e0a740cd8296828f08340a381bc84ff32ec1ec8cc684db02ac08b425d831a012c1c9834e828f08540a3825d05920eb41a182a5001e0d6c0a28f7102ea05dc18b883f056909760a3821504fe0a1c00782a704ba09b45a08177028909b626184b504e60f8410a827f04ba0f2465e414784da051c15a834305620aca15acb3f07b22d0a0a3c147056509b626184b504da09ca159cc7305920ad2155c35b0fbd0a9665a83d9195d0a8e65e835b195d0a7e1a9834f08f6116c21e4271872e063202bc0570dbe0172136c4b504aa08bc16f82e104da09c42068492852f0cb4018420d837a0a5c106427f84fe31e214ec29f053a0ef416c829f053a028402b4297896a095414ac265045d095614e8297035d065e25a82c503c2065a106c1bd041a0b2412a8c85197e10e4134c2631895095610a83d9191610e4107823d18a108360de8255041a0a9413f821504ba0d9212ac1bd042a0acc0898cbd04ba32fa106cc7304aa31ba0a3c00f042a051c36e81b306aa3b9a0dec20d037a0a8a082c10500b9070e1f78448837b130c164829508720eb40f98269088a08740e181bc84d30f3c0f984b5075e12d407a849303b607841c9839701421f4c0e48027033205c4134826b017213fc08282aa8393040c0e4805688931b9c1a84295875a0b240078295088a0f6463082a9195d111665f8cb518ce110e1ad826e852b10e416484c303e60a540e181af04ea08421cecca907b2328a14ac295043a0e72220c3ef051910e664a83d919350cbe0cd809d065e00ba0e1c4b5038610e410741c3896a07240e1820f004e08c40f08172877b01741de8056831b0db40c64439846221aa143c28718e10a5614a8ca888270d6c47f44118902048a1b0cc5f070a3172184c30906c2103618487d309fd065e0c7802703b6065a1b0c20309fd0b1625a81b1035a05bc0b98199094a0812151c20d05460adc1b082c48813087412e4361856e003c17c83171efa036a151c2b7058a0adc08983610545044608883ca87f705140ba8835041d0cfe1a983b31e86045215bcc73056e0cfa1d8c2ad07bd0ebe139832d01ba066c1c9816f02e2219c06784fe856731cc1598c6e86ef044417d420d841a0ddc164800f075e32d41548c66875f0f646308caf0757003c154437785920d0c00781f3096a0eac1bb8cbf18ce314400183af05622d0c13984c2875f0f841e6867508420394669835106a60ecc3d5811506de33441fc8f62875b32f41ec8cca87570ddc654839d997e0a341f78c5086ef0f64625826319290d0e64583d919090b2663c83d918e50ac60bb86950512057a143c4c3050e31da106c2b105920d0c152820d05450dae7be8312841b083465a826319250d961068cb286c308341e483ef1941) (ReplayFast.packedGroup 6 0x155c045840d09d2087e1f7821e8b773ab425e8eb08aa30d6c033454f98be12446b9440d9b4a12f46d042e3801e000a045c08b081a0b8c2a7855081171034171808b000616560068c0a8aa31544171c59505c6003422542e38b2a16ec01a8037081a0b8c25f8cbb092234f40f58e4085c70b8c2068d628b7f373c2488c728b7716542dbc00d00051656171840d01162fc425f8c2f0b2a112a2d2c03b17c51656045840d00122f34596859503d62fea2cac08b081a0b8c5f884bf185e30c425a849110f22edc0e6858b871e3d422c4ced1098238122c3c5871c0e12fc7664587898212f47014585986613045f845819cee12f473944e999ce12f467142e385c613a4206808b179915fe7218491197915ee24381248af331942488d788adf36d425e8dbc8ab312f476845579b56155625e8dae8a9f00dc6c244e98a9e0b8e274840d001e000c01b803518c21244171454f8a9e1546045840d1815153e274800f081a022c5f188b1081a022c5db849104c62fea274c00f089613a22a5ccbf09223912284cc61092235d2274c4e9001e103428486531b5d1426007840d097a194c6d544e9881a022c28384e9097a30ca283c00f089513a6206808b185d1036206808b09d22f1c0068507097a346c28184f48a0f103404584e9178e00343fa85070a060be2283c4c119de346c1b48f7089d31034274450387b23472274c4e9001a140c25e83090ca6362a281c25b001a194c6c344e987de022c12d8c0d097a22d460844819ade124462d440d8902103425f84e9001a141a274c40d097e120428384410a05103628484c1081a1104006808b179e2f4c18d83d908ae0bd2053c4b5130a13a45e2800900c2038459080fb013e21e427680a703561d1a0a5c1e101f6052c2a4c1c5004d142620684810a111506217827b0d491426045800d17e60c6c14a8bc28a0f022c2208bc289ff356c2488c5689e333b42488c40881b120427884ff06360a5428184c1081a353c282c36905ed140e3298cd689ff13fc260850307b2150c27a8d468a0711046a444ff888233da27ac36905f513c624084f106360a5418d808b178613042068bd289e3022c2788c3507b2150c5e744f1898212f45f94481801e13c424044f398a2124468644f181161104001803708962f3c25e8bd108122f4a277cd0909223132274cbab09222f12270c3690965122e60084911779120624084bd0882339c2048ce48903022c2208ce317823394238c36908bb06e4431445186ee0d4a225c31b0606023e04784b2876b0fd41b6c241018d02761b6809d069d08ae0e6820186fa04a20cec38f014b0754094408b811602940e3853f035a049c13a81cd015612440a8819d1cea34fc7b28e42833b12fc0ce8e731c362e140f4c31b0541067625f828b1c822dec7a8800906fa02d42598e4082a3071c31c819d0132040e0e481dc815702ac02b81e88157071c10081ff1e3602ac0a84057838e18e4070814b00ae02ac08181510322009a0a5c19d04561d1a052c14b014a022c52e8d63098633d41da803b071e042c03d81cd03aa0b146e743b581160bf4238844b06aa07945b6414b827a029404582fd09860ed422881a908e2112c248835502962e141588e1a829708740f28b4f02962dea228c00f011622c423b8d84876b04f404582fd076a11c4225835503ca2e721dacaf31b5e35041c78129039a07541628e4485c7361467082631ae9029625e84c108ba022c17e8e031c0a0b8c1a8834f014a0df423e83b509010b8e045852514ba0bf41aa8573035207945b6809908a20d4c1cd82e30916063222fc6a30b45117626082fd08be0184238835500ce117222fc45d098215cc22f405f80be143a26cc4b7096a16ac2c6445d897a130417e808b001e1174052835509b2114427044d9811612f426082fd014a0d5426c84e183ca2e6226cc4c105fa022c05284bd15d60d4c1cd818d06fa0c0c18b846181aa094a22ec08b097a36ac26088b108bd115e1aa846080bb0dbc1a8845d00b90cfe1be885685b3050c144c289116d0a2e0af81750d760842112c17905750456145865a811704541a7835506a60cfc22b808b098212fc16c831b044a0d542608c5106ee07945aa42d988e6352208ac11506360b6208ac08b06fa0cfc22b84c1097e338c6a48c4d07b20e6c20e83c9079635341f68421022a352c1a885f70c060d54290812503ca0734041809916a10cfe2b9833e844b0f6417a419d833a089219fc08b097e130422b8d4907b2338c03082fd083a0cfc6a6445784b6115a257c1f11c9d11261aa844888ff00043c44457811612fc26086b30a8613641ec827f06a60ddc14a831d1741081e00083ef0f11070e2ef8824811711fc1a88421040e070c04584570795022e10381c305fa022c25e857319ed081e0e18207001e0bf4257808a840f070c25e800f08fe0d3c1be82fd01160c0c18d8206838711fc0e144d986fa196a26bc3d905f511fe23f82fd0116135c030844108ae335c17e841d19fe0cfe08d833e89af110400784af9162339c672840919b51276123817284b3030c063825901a1123603d8691018d11fe25e82fd0116123424e831b071e11fa24ec2fd066e022a246c3551ee20c6c00786b3040f22c4671408b88e206a40458207097a12341a9842109ae0ddc257849c89af0d547b8448d897a0df42468303093b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32a425e8ca4818738bc25e8e2a809f013c0658d61001e08946b985251456289c51480671b2212d407a854f039a3d44001837d07220e0c0378685062a0c441e883d507c20c5c34980c701861374355824101bd032e03384b7096a045c6af8525019610841e683e107e20c4c18a8d6b03030c5c1be84dd0a3616642fb858c822f12dc25a81170a4a08940658421079a0f841f88313062a0c5c1be87b909ba3d4428d81750b3207342fb858d02de35f2012c06b069e0e4c1cb81b5011603d40f08181004906d625a820c83031084384411780ce288451280cb0842149408983d107aa0f341f883eb022e0d8c17686930f7213743558180822f019c5128a21001e218c7b881b3036e06d4191852b035e125410b827505d208ec10940cb86a60d441be83bc809f019c25a85a3081a032c25e8a3f1b32013c0958c66809f12f40338d99147e003c25a8061000600d45f4849307261054210834b079a0f841398313022e0ca40274415897a019c6cc8a3f096e12d41a88271065209141898dc307c209043ee857707a609d42fb85db1b890c261b4804c80d70d2c16e806b074909b612083d2848b0ca41fc8312809b06e402640cb8986019c25a8a331b2a032c0958c628197044c1e780671b2a28cc00784b7096a018400184930a5600d41cb821517ca032c189831705ee0d541a88421079a0fc46dc8025094a12ac2cb40cb80ce365451984b707c20f342108351031a0fe420d84191b7202e41c482410fba1a0c065420d855a1052012c4b506260d3c1cb839306a212dc106825d0a02013c21a80590abe00942c685530171083625a8313065609b425085ab09b210f42e6838882570efc1cc848e81170efc1cc82dd02560e92033c309041a345c1848067098208340458d151a36091468e43098612083473a848706b60c241068d85007e23fa243c5ed0613019c26084bf041a022c12d8124843f39b41ad826f1b15049673e8e6907fa361a033c12500ce083468d4125824a019c1068e74824b049403383ef041a19bc6c4412580ce08340458e6a80cf019c1068cef00ce08346ef808b00ce08346ee8d5d07de19ba064c0991dc6020c0d88487057a049204bc0970c561252033c0c900ce087c18483fd041a345a184c24519c1019e10f835b041a347425e80671a31087e106808b1a29032606483ab043e0c241068d848aa30fbc001865b06820f3210fc0c90aa2083410f85808cc3362c25e8d868c8b38dc25e8e3a8193032418485ed841a022c73340c98c8a003c064800f011617b42dd40c9800600dc458820d01160fbc14a83cd062e0c7407280c301922e0c604825319251916106808b1cce150c1ec808b07de1abc2064641850206c231dc355049918de71a8491195d0826104852e8c5f37ec2608ebe8c5b34dc2608cf28c4f188425f84c11a91188667b84bd19f5187667a84bf1a79186612b86668c2333cc25f8d328c0f37dc2608eb08baf175c25f84c11d71168e27484bf097a35a2274cd65098236da1c3cd61097e3682106c60709d20024006800f041a18442d18e05097e3b2c18d808b1d5e30c45cd81c7035a054465e83870605168e1ec80530b451846274800f041a162410684e9001e183412d85de8c1b33e42608d4e8b47022c2d18dfa8c0f13a4007820d1ace12fc6da831b19ca0a546d646059b7a13046b345df8bbe12fc2608ed48bbf383c25e8e0c89d3083427485df055236b22efc20d09d2022c75745598ab23b2a274c20d09d2177c12d82a919c9177e10684e90bbe0f64184805319c9177e2b7842d079a0fbc6a384bd1a9d13a62ef831b011613a2301ce39092232ca2efc08b08260f642a18d348b47022c25f8eb7063613a614a8d3488273adc25e8ebe841b13a4106803f08250836106800d0b46022c2ef84bf0c06309418d8c23052a2f2a301c5a3041a180c2efc00f011637dc1ec854319e5083610684bf0116181430385df03d62f2c2708d328bbf022c2ef8e368c0f181410684bf09d2022c24886070c1a3ab42b98cae8c1b0da426b85a28c0f22c45da4605841a180e25f808b038e14fc0d68275039a178c14586019c6e38d412d8d048bc7071c093849100ad083610684e90116178c24886010ca62fba300c5a309d2022c20485f5916232ba106c5a309d208342f1c08b0bc6179c6e645e38b46022c2048e3504c634c2106c53d05fa1244458820c8b47168c04584c1097e3ae40458eb104b634da2efc08b09c22fe22d1c08b0bbe12f475885df011612f469b81eb1c7612443598cb4830306042d145df8116177c2f185f5001e37da2fac4e9011637dc2f6c08b11620a746578179092238d22f1c08b1d59177e04585df0bc6003c12d8cf28bc7178c27445e783d633ca2f1c31b011622c414a8c4919e6124414e81791a09177e0458d3303d638dc24886b3196117561e680e5018d13a627484bf098217542f1835b0bbe09146d584b3001a2f8a2efcdb70bbe2fa22f1c5d509d212fc0458be11b42003427045d589d217541ad85e303ca09145ae81c7035a24740a88c608bc713a42ea835b0982071c29f891d035a09d463381cd09220a2c6bd45d5897e022c2ea8da08bbf003425944e9811613a46b0835b0bbd09161ec82448bbf022c6b0891d09fe07ac66b45d79bfa12f46fc44e98b8213a42a8808b0bab367c12d8cde8b830874007852a89d3) (ReplayFast.packedGroup 6 0x124407083f9165626540c980fb07d203dc2a441279dfe06b2027c05d024e013c100c3d9031712d43f183c882970da410c412780ce364445881eb19421244713412186a609c41a84111896a0f941e483e1109a0bd2050c59b07e218ca02ec057097e013c1ec84b500ba0fac0508111001a0fe404f81eb17f9028602b805d096a0fac25f804f07b2028400680090242027e04f80b3079504860db80e1133a2cbc0a580f481570df404f40a180ae017425a83eb009e0f64153837d036e028404f88b100ae12fc3298bb88143013c1ec82a706fa015c25f809f18c606fc5f2405d80ae013c1ec805d0222003400481eb097e019c0508bf716ee0df40e3812708a202aa088c04f01530f6416140a180ce38ac04fc1110431017602b84bf009e0f64033849101c2082402e80a1001a00240db89931766306c59480fb013e149408584ed015204843cd40a180ae12fc02783d900ce0a9c458818b1949017615380670316365202bc04f00ba013c2e080a114b2019c6f483d9096a07ac6e6849101ea31c40e682010d09013e02782b500ad103619287b880af13046d28ae100ce3a3c0f58e3b092203d465a81e11162015c0068c2887d3108c3a3838384621f52045c64701150ad626084b5056a0e0c1f583e9001a07ac60083f9838e049c055c0ab03590fae1cc864709250fa60f58d7b1162322a1c8c34f094e12c409b813b1e360dea1c1c2b5098212fc09e84b509220e0c006800907220f9410c837d09260d7c4bb43e586aa0bcc08dc11b06a10e4657f8c3501ea078402b4383892212d41c189d3050e331a1c1c4b50706000c1c3837d06a6018c249438784323d441aa81cd06a2018c07a4383896a13a457f82b785d2124a15ac4c100ce07240f58e2e8393019c2608d99092232a401d8003001a307c0dbc1c7024e015a0c5c3a1079610841d9412f896a06a2050c53d09860f64050812f031607ac00484b516ce06a67be8272831704bc23988b1073207ac635412f80ce04ba050c53d09860f6425a849101420ebc0c5800100122ce44ad810b032f124c07a837d036d062e45882b68143124429e84c307b2019c5298c6f058a00ec08581e103b6000c0068bed014202dc6f9869d079102865298197031637d413a842f1e49017629e84c309a60f6402e8387014207ac6ad40a18986019c25a81590922357c50a84ff01ea124c0f081db075e0e4c5ac80a10012000c01a8bd90392009c05b8d6b00eb0fc41e4405d87b2019c25a800f116a0f8408982f9062e0c4c6c8404f809e017403a81a9056a0dae0f58dcc856b29640338de9096a124407a8c71039a00ec0858f5106fa04241888231062e03b40b84291896a1ee41a5831706d506a600784d3098612d411281a90522149429588b1042a320c15a837d06221a1418b83cf069613741b3c13f07210ad67a88219077a07341b480b117f203245bc4291801e134c26184b7096a1244292852b1162270407a81cd1ea214741be85f7062a1a141f0834b0cea0f3409f8cb908420ad428641a980ce389c24888b1194101d6027805d035201d2095c23d1df903b60ba87b8812f0d4c035834e80eb12d40768075012e07ac525812b18d5025e26984b500c200ec085852503d6000c525849306fa0e4c1cb82190a5a048c0da82f30f3501d625a849100ea26b41434075896a00ec08588b1001a00244768525096a3d4410c851b091a01d40e8836706c6183c1f283eb0266025a076c06701da04be0f58dca81db019c52a84d3092231bc104803b02161494001800d00122fb45b5809d07420d4c1a7842108220d541e580ed079a1e5c43183d107aa0a441f58383025d0e861be83a1043211f408741a9835201721a5c3cf0a4a003c3dc84df028a0bb42cc821506ca142a0d4c00f09a6130c25a80df044a06a41a581130a5608541de837d0926191c4d843bd879e14947a88219039a0bb40d684dd03660e462cc850d06cb17741c4434b801e12d4089852b079e08540e78287892605a607a837d02d1083607283cc8353089403381a9041a0d2c1438b768697019c1a581cd1ea20df41a7845106aa11745fb434b80ce06b406481b317ee09e61b48862841b019c1128c808353019c24881a908e22eca02ec067096a01742eb820d03d619142488279097a2b8465a80f50076042c0e6812902120df411887b3062109e60078491116232c2106ce8f097a3a2a02ec05d00ce045c25a820d14d2124c1cc8c790076042c1a582791ba90d2e25a8a6909260e6463c82e986fa03d40e68128841b019c08b84b5097a2984249837d073231d401d810b041a374413cc23d04770754084420d821600ec25e8a6100ce045c07a81b7839a01ea08bcded097a37c202ec4b501be01740f580c3022e12f4548812b1915045e544812b190d017606f800f096a056424880c3022614ac1e783d107aa085410b821b039e124c07a837d039a148428f85270a52017426183af16861e9c01b80af828e122a02ec60f092212d425e89c9015e01743e8817502e208c410980c704f20fac1f9405d897a12440d9805d035e332413a87dc8197041c05c402581ea076c0f084b5092612f425b802506a2032c138405d892212f44e580f503b6078425a8493072e0e4c25b81b303722ee402e804b01970fe42d584d90b260fa412383648187019c06184910195037e00788b08197)) (q (ReplayFast.packedGroup 6 0x13c01280c3023200340048c27172604940a88cb2824b018473581c7036e06b40f88e388233013c01280c31b4639ac09e80671d1a18bc25a81190c0608f400188af01d2084a08cc025009e0464061c04f01860034092812f02230f64088412f835213041fc8c38824b030c004800d009e019c60e8b8d024a0544653412580c2019c72f81c7036e06b40f88e2c8187049402780c3035231941fc86531775049606181a9009e22c4001803507f22f9a061c067009e130475180c3194e12fc74d8d9707b2000c01b8c1d01620bec0e3863b1719030e02780671162365a012c04f024a00940078dfb0352003c0278c77009e00040078009018614f41ec84c3025e2dc2061c04f0c0a042c5328de1018604ac6e940c3896a065a012c1250186009412e8c711bba12441b5425d824a030c012804f1cd6180c11284770825009601281a9009e31da012c113009e06a464c804f03520eb425e8cc5044a322412e89cf000600dc5dd8025199a0fc412085d484bb06a4632418182720b6c09b82e10cad030e061804f023322c46d140c38186013c4588d668187044c092804f0186134c08c84b5155a124c6c4837d025207340ea80f51c3d030e1ec804f018615ba08cc125009e12d42618181044a037c51c8d79146e28ec24980f506fa073408c8dbf004a06fc5f3411987aa0f441f88241018e0f3408c842106a20d5417b83230c1619242b2843283030f6402780c31b6904960278067024a3a340c0804f00ce044c6f74181809e019c72f83d9009e019c6538def1d46124425e8e2d044a3a6a092c04f00ce37bc06f8d968187013c06f85de813f19c4094404f818612fc02784c104ba049404f84b7096a122410f807506820ff4737852507920f84189818106290d0625a8d8306b6053421183410431122612e80c30982013c1ec821e84bb027c0d480c30982013c1fc825d08722ec4240c00d09e90976061809f03520fe425f804f096a097417788b1001a30344c880ab09250bbe5ee82c5801a06fa12ec0c3013e06a41fc84c1009e0f646c58c11007616da0d4c4b507d5051e1e483cb07c210841898f0506a1027e033804f1b02030c2608e6107fa0f6472c84bf009e019c04f8e5c8187013c061814706b609bc6ae411b839a14941c5851e8187051c1ad826f028e003c1ad811b056a030c26984c3009e12040bc8290828f030c027811b028e377452784b507d6124c636837d1ea207340ea80f51b91051e00780c3009e051c6c1825d1c32000c01b803b1812324c0d481ad019206cc34b8b8284bb12440e4c8b11925051e06184d30986051c0dac1790245051e25a811b07d6003c02781471ade22c463f41478186046c027814705c612d41f5803b136a0a1a0a3c4b5143a0a1a08dc04f00ce376c0078d810186046c70b8003006e00ec6038c91028e06a60e688b6828f019c0d680c903661a5c5c041238696044a08dc04f00ce376c00784911162324208bc121086e10d412e40c3809e030c1ad826f1aba122433040cf819e09ca061c04f096a030c08b84c30352046c007800905de0bcc6ae8ddd149e2da42498393072e0e640da832d024631b4085878a8237013c0618117098606a41b48355096a07241ec8685023622c40a383990922377470c83c905620f841398b82828f051c5d8411b8236360a0d4c04f0186045c26184b5058a003c0048de316d20f640d442c5809e030c08b84c309ae072625a8661156239b4249839906fa326c09481cd03aa0b147104117896a14f425e86611cd22aa4249839906fa325c09481cd03aa03d470e40c3809e019c0618e6107b2045c1aa811b1cb1045e033804f1bb6122473040c380ce12f472e40af86b612d43ef404f809e0d6c05781eb0392030c1378116890f03cc0608212822f13041ad84b5022e35ec1ec84230002062a08bc4c1092206dc6338bad07b200340c540c3809e0d6c05780c3022d0726027835b015e045c0f5806703920ff46b88491018631720e4c4c100ce07247174117898212fc0338117090e09bc245415182a20322245cc63092207ac6bb4487898212fc25a803d08460f641378db688bb0734084442387920f843408314822f3a741fe8d94815f013c1ad84b503d6045c211800f015e11646ad40af809e0d6c211800f022e12d424880af18ae1166216814c815f013c1ad80c3015d108e08b80af09a6130c02781eb06b60ad413784ff0837218c148813f0a55045e02781eb06b6019c211841b007a045c0078f2b1abd108e1ad8067092209bc6b8441b86b609bc62e411780ae013a061c38b043102be027835b096a02bc06181170a7a0f641fe84c30836003c00483c907c209cc5ac441b809e0d6c0578415022f045c25e81eb04de35ea08bc1eb04de35da061c04f00ce030c007811707fa357a061c04f06b6030c20ac3d90fc1030e033826f1b3212f46ca40af809e0d6c25a80c3015e104601c800d0fbd02be0618491009e0cec0ac835b096e12d4057853d07b2130c3f0800f00120f241f083f106260c543268273065213ac251895b08b22dd2057c0af056a003c13785a280f70df403d40af882212f4057441184de318a15ac4b5054f00f43ef40c3809e056403380c307b20ff412f8d5e8187019c08b80c300bb003c02bc03d0005013e02b805d009e003400480fb03d62fe45bc8209838e0fe40a881ac81f7) (ReplayFast.packedGroup 6 0x16dc5e84119819e009469a41118272129c16d813705c212b41ef865681f7033c012860d1a6a06a406f8c4e819f009407d81110236003c00481250232188429e8ced019e2d1a092c00d035200941fc80a68233134c01284c30a7a046208dc11101f60094092811b097e22c4277411b804a046c2e088b109e1046e0d480251162046a092c11101f606a426982910a7a130c1fc8201004a341c5e6812506d211b2148c11101f6009414882a30982343450282868547134c2618025023206d60c5841b0a560d5410a81b5069d0a4608880fb004a341c143802513f10a1e25a8286836b0df41de411181f600940da83230522003c088861c85230c8c0da80fb035200942e082a3097e0a42191c1b50a7a03ec0d4802509a6130c1fc8323001a0ce45e6432381f606d4012832306730f6411d432383520ad64588c4a836b03ec01281b5056a003c31342b5804a06a414884bd04310a464588c4c836b03ec0d48025052206d426083f9056a00345e942b5804a08664588c50836b06d4007800d096a14941f282190a1e0df40d984930c72262a0dac4d3098606a401281b5054722c4620429181f606a40128c4b116200340078bcd07f233d2104ccf50982350207dc0251a62082409e862d07b20a44682818b001a002407d4291804a34c4104813d0c5a0f64308823b896a0f241f08313062a0c5c1be87b91ea207340ad85eb036108260128d3119e6003c2e08d37097a34cc14885250316106c1e782ed0a56137410a8366823713cc25e8c4c823312d4676862713c20a1a012c119004a019c08d8e5a82a300345f841198232046e0f5811a823304640128d851bbe39d41518e67007e08ec0a8800d170a082460542a3804a04646ef811b0352325425f8e731cea12d4552849306fa07b211dc03f015d07b60ea8f50819f12d406784c2832f0df43bb4151801202ba092c4bf096a0c54188834f012e105c1dd835f0671046e012811b024a00fc01e8508824b046c11d8119004a04946e78e350352321401a83f917f5049608d823b0232009424884b502a216fc4e28caf097e124c2bf81251975054601d8151097e367c6d681971b55054601d8d628237054408d81ed004a04646e78e4306b612fc720823b096a386c2928863043206cc1be850b035e0c4413a831711ee08420f6c49102a20cec11d8119004a07b42df8c95097e15fc1518cbb10c606cc3f783e9167d07b6248802503da000c00681b718620e2c3bb41ed8232009452e80f5039a0e2c0f68d628237054411d8119004a0d041b18491004a04642c4835b0b0e0ad40068585036e297408d80f482a308ec08c80250646000c006800902a2373c71a8bfb03520fe20a8c53d023200940a88491070e06dc5db438780c2009425a81b717c62cb40858193025d054625a8df702a22db2191c119004a0c8c1b1c5bf0982152a191c02502320d0411d8061000600342c28607036e0c8a1a0cdcf09823912191c5870b1212d4174ca5d050d08ee01280671c52009403381191bd62b041e38ca304760aae001803b1b2508ee0338ac1078e00340db8c1882a30ebc261411985d2046401280671cb6054401d803f192a06a47334151804a04640a88c9500ce396c0d48e67001e12d41558e7482a308ec174802502322a940338e5b096a39d40a88e6709260df4052423b8232009470d82e9004a046411d42e9823200946c241198b820462133c35b03e1097619183631ee104be0b8816f0462117208cc119001e009403384b5025e396c2c08e7504ba386c0bc826706d6399a133c0671cb606a44598c9484bb009411dce7500ce396c11d8e6702a2124464a423b804a2a940338e5b0352025c1748c94825f0464097823d044a003c0128067096a156412e838700ce009412e84b503520d0401d810b047504be08c8267075604ba209c03f06b612d40f843ad827a134c261835b001e06ec295825f027e0d2a097c3ad004a104c06f812e8827009406f8637004a06a464281a9138a05a404b43ad804a019c714802500ce037c2488ca284cf0464007802500ce12d42ac825d04ce0e1e2dd836b86b600fc3ef426780ce009412e81a904ce0d0665d84bd197d099e033802504ba0d0425e8e4515e6099a1a0ce4115d6099e174809684bb3a5c25e8e92823304640128557044a36120f8c6991ee104be75781a919790466012812f023200946d6850902a3003c1ad82b4823300946ba8119004a155208cc11902a2009400780031b3e36b40cbca2f024a025a0a8c025025f019c6c9412586fa0e1a08cc0251b5503fe21684b5032d013e000826705f500960278025023207c407f8009001a04940298c6517ce05445b0412580c2013c012811901fe049400683fd1b122f9c0f581b71af103fe09781190012003c012804f096a359c5b881250a7a130c19680fe83e30f64092c04f02320034004812509822e9c61c8e8102a2071c0db84af035904960278119001e37840f8812518ed07c60278119001e0094302842d00020e2c1a4412f8232003c012804f00ce37bc2608ea307fa365a08cc1190316019c0278119004a014c6cb4119825e130408c804f07b20eb4740849103d6393a097c12f07b2009402780531ace11dc6c4412f8232009402782a9025d065e3f48348825f359c6c48579044a15ba092c49103d6374a08cc0570049030e1c58128804b))) (q (q (ReplayFast.packedGroup 6 0xfe4177407b804a0c3c1f583f9050a00040068bb11322042c0ea807b09250a164588003006e2ec212bc257050a00640cb8cdf06b60a8c1ec8ce70cf205342158cea8547095c142801919be0d6c057428584ae065c00c80cf004a0a8c68a8d3b04f63bb469c828507b20f6c69b42dd9a2a34ec217841d04f605242a083cf0c86172410a8d371a72177429a8562854719e469b83d9050b00941a084811795095e1518019032e095c142835b05ba01a46c742dd8546006412b80250976087e79a85371b1a080c10f42a38582065a14fc535045a16a42034291838e1efa142c025061e360a12bc019032e0094187844304ae39c420e8675079e0f641f8821f1cde08b43df85350ac606cc0e385dd18120da42884257804a2a8425d8537031239b460483d90901065e1428cd7050a33bc00c819705fa051c67f842f0a8209ec20e81491f2219d40fc85cb0b920f4412b85fb0bc2088c1fb864f0cbd051e01284bb0a6e33ec1ec8146850b0a146ae823d0ce63572145c29f06290a1600c819703d609946f3867507c20c541be8399014a31b2132c025097614dc29c8de31bca080e1ec8074832f00640cb8cf306b605342168cd6832f00640cb8d6106b635740fec23d041e084c142812b029a10ac2128065018e0f140574197803207ac6ee80cf86b6116200cc0250032033c26784c71c0639041748d3c819f006401280cf0406065c1488daa832f080c0cb80cf003207f4012845504ca002416e41fd804a390415181fc8407065c0678cf51b9e358c52e83eb01ea124c1158c72832f033c00c8025032e080c6d582911ac5080e067801905160cb4012820308aa0992196c025040607f2145c0cf003200947018dcf040605bc5b6420380120daa0b7c32d033605bc27d802f0786219a067c025019e33846c2830f1ac5033e06780190516080c69e845507d62d3c6258345801222c2101c025061e080a145ccf51bbe0fac0958c72819f033c6b18d8505823382067c019019e0a2c69e8d3108aa0d6c01f8663169d0a2e01282e908aa00941a2836b00120a2a1a2c30f1ccd0ba61878e72819f00647018df706d600fc00480cf16d9065e0cb8df685bb0fac4588c85138a02d2160c025061d0a8e575802507d6124c07a818919760df40e68c2f006a023403b40918ac202442ae4291945e02d46ba428b861e2e12132c96b016a2dea0fecaeb1c8205a45cc41979d5a2b5405a8e3482d3114c43c819310fa05c40aa81fd0582099401340cf832e037205ac7f3032a05541bc81528047000c01b8a7f03122fe200cc023016a00942678019032605d42678168816b009405a8ce11b0a0c3c6ba40b5804a02d40678c0b0403003432940b58402132c05a802505222a140c48bfb001a0a2a100c0b50402080e0128aa507d606242ca8202840302d40128201004a2a141f58189041200345fd4201861e27e424983eb06fa07b462540b58402132c0128525016a345c7338e1b06b6218c0d9815302ea05841218e78816b134c01282510522341c5428e351c8e0d6c0c480b50545080629282dd0402399a16ec025040234c41878e34840300941ad803f0401008e67a8ddf03d6373c26782e91bbe33d46b181eb1b9e133c0128df706b600fc1a3834508623d041be84bb1e6a0b741d285371c120c5c1f080231c0d0afe15f85b886c7118c1bd401982aa054c0b8816f037609941608018868306240e3863880332a9400c433986b2078c07a432387163daa187c23d041e20440b042a386ea090442e429183d6048c6a1428b850e22c44e281890ca62eda143c0250732191c1df835303120d5422d82f706f60c5c24d84a904770ffc187420991623212101c8b1192905a63dc8317064a0c444b5816884031a6403f41bb82aa0e0c0b841b5956a000c01b81a98312304a0c5c27b110d05761548e6e824b177408c41239dda08fc13a820f036208540e6815d02a9046610a856281ff09ec32140cf954a062205ac52f0382080c0d640ab9bb202746eb40a79c0237fc04ec4cb1e6900960338025014e34a40338025014e349466e80ab19e2027469384bd1a560f641fe80ce813b019c01280a701fe348c05584d3098633c40078d251a26048c238817903062f242958d031696027409f849103760e8405a40ff80ce029c0128d2508863372055c067004a029c6928cdd098234ac1fe8d2307b212fc69380ab08e5033e0898d22814f00940538cdb014e009468d80a7004a345c0678d19097a34741fe8d150352311401d8124819f033c053802513d203fc68a81a9188a04641438d00824b0b8c067411982f222ca07fc413019f033c01280a719b5033e05380251a2e33bc2608d1d07fa029c0128d1719de130428184b5028e3452057c04f0845029e01280af19ca029c01280af019e338c25e85c119cd033e053813d09a6130c0078025015e33841d681b519bd029e057802519ae339425f8ce3004a02bc6708cd70982339c1ec818b0476003405385e319b102be067803f05c603fc06783fd015e0024006802519ea2f345a78025038e14fc0d68275039a0fa41458d06815f03fc06784b5015e10b445740af819e00fc05740ff819e00fc08c80ff001e02be01280af1a7d04660678025096a18341ad8459041103ee07886190421033e07d80cf004a04642e08cf8823304640d480cf004a046e627803b07f2) (ReplayFast.packedGroup 6 0x39b474382d106a2118c2e9407b804a06d4006807a828f006402f8023099e132c26380b1020e110c68a8147079610841a9837d073234640f68c44828f006401184b9098e02c401283cf0a061efc1168d190366158c29287bc820f340471183f1079200941ec8a751c4238740c487bf01d62fd203fc399077e0d4c1aa842100fe0bda058c0b100be008c26784b900320094083830f07e2090403a87dd0c6619d410783cf07b209d42cc82150cda158472a4107804a02c409180190046009405884c7099e3424292810707b2151c4088852820f00944f28d0d03121efc5e280eb836609e205cc22d101502c602f80230996133c00c8025088602c41878a951c7a0624601800d11620a1c64640b18032017c0118443098e132c26784b91a1e34e46a58525016210741e5842106a60d441be839906aa3d4428d850b03aa17dc2ee85d319a902c601184cb098e352c01280b105e60bc424240b18046132c00c805f088634e4458828718a501ee55a81a880bf008c26584cf0972006402f8cd71aba356c6b583f104823bb413a866d07a635b202fc023099e006426584b900f602e40588cdb00be0fc422440b1897202c205cc0b11b060d6c02f407b8032008c26584cf0972363403d8ce880bf336c1f88d6f04861e7c2bb81cd0a2a017a058c02500f602ae0918cd8811b0f541e883f280f700941878d7d07e201d41e783d900f501fe1e683170fd901ee18782410c6635ec10780698b321aa2011c08d00f601fc0348023003200946768dc909760fac635810b0296009405580ff0509023603d807f00d2356a03fc07f00460fac0348019011a02c40838147021602e40758de502a70fc433a40eb885e00ec075414798f631f463682411f21041e058807f0046009425d83eb00d200641328537020e042c0a3814b87e20db20a3c07f004601a453682b6820f0b2403a8c7a816301fc01284bb00d2006479a85350162379c6f180ff87b21072058c07f0032008c01284bb0a6a3cd41f58069016200ec08580b9085e03ae13d80f2817301fc011806914e20ada058c2c9083a31f2046c019004601a403f8025097633bc0468cfd028e33fc057c42f01fd023667780251e6a14d467f854119f501fe0118025097601a400c8cd71aba01fc6b6808d1ad6029e1f8826c811b285407a8493039a076c0f0837d07260e5c7a88d6502de02dc12280271e4e012c12a8107055a02e203fccd7004a3cd429b8d6b00ea01de1ec8d6880d30064011807b011a0df41f5807700d2029c22a807f07f202c401d810b116200345fe8bf50a4a3d440e681d703a206c40d682750366084c05780ea8163321c0a58bae80ff029c22a807700d201fc68440a787d601dc03483f9014e00ec1a285b7164902be28682350cc9029e59d8baf0012194a046c391092501fe012807700d201fc1be8f51039a06b40d981c710c60da45e2407f8a4a01fa034c025097601a407083eb004a12ec0b4808d06fa0e4c05381cd03c202bc7968f510b1e009c09489ca815f009425d8169011a0e4c05381cd06fa0fac7a88c4d00761cdc5a840a781ea06c40d6829905aa129c14181010ba20d42046c56b0962025a03bc07707d60fe462c82c517b501fe1888315062e0f8403f82e9079901de01284bb00ee01a605a87f3032a0b5425882e110ce01a40b8407787d600940b483f900ee029c1778c5a80ef0fac5198b5f18c62f9407a8493006a02340e6837d00ed029e0128169065a2cdc1628b2280d313e42be824e804701ec00c80a7004602bc03480250162338c05a87f3032a12c424f84ad06b2219c0b884f9073e0c542c183fe816300940b48b45065a336a057c01900f6029c0118cd900d3006403d80a70886008c034802502d234545a6832d1a6627cc05a40699a0a008e0118069004a02bc05a87f3032a129c24f8153087606ac00840af819e0d6c05783d901621efc0d981c710c610445f240b1804a05a45b18d8b065a36da034c35b088602bc1ec8d7b0cf201a46bf4023804602c401281690546360c5ad8323065b009419280ed03750a8e01283d902d206dc02382a3085e0cb405a82d505b60a0c008432d804a05a41968b831cda39a4192834d845a01f43dc432d81c20edc0128169036e0a8c13d8643065a3aec1ed8eb8865b09ec2928f910292227411882151e5206ac0ab42a3804a05a45cb8ec700121efc00181c7006e30b20dbc025097614dc19c8b95068a32d2058c075036e0a8c20e802502d22d6c05883239b4228a405a42a3804a05a45738b97016a02c475e41b7804a120479a8339036e30aa0b4c35f02d1008e0128d7305460f6471d87bf038e2fe40068022854735cc01280751c7a3cd420e8e3e850b375c29a8dd4814f029c6798cd706b6116400c40a7814e01ec00c8d611ab60d6c19c8285004a3cd425d8d6b0a6e0fc41e4832305910a160348d6c832f14d414240a78032029c0cb80cf1bba3804638825784f610bc49a40a7804a00642de84bb0a6e033c01280a7040637f20cbc07b00320ce40678dcc80f700640cb825700f60a8a174c42106aa0d32151c3eb05d20fe41518c3f037e2f02174c02509760fac1fc82a3116231145d5812306d2314c17d853507b23142151c3eb07f200340048bab130a2c840ea849308aa0df47a88bce80f7065c03d8256850b16a42b0407b80f6009418783eb18b6)) (q (ReplayFast.packedGroup 6 0x35d2068c35b0032003c15340cf843a3ac2056c249004d022e0118019015a133c26584c71a0e350c0458d3c815b008c6708019001e02b469883eb056902b60118ce1009b0064007836a806308343d540238032008c01880650099023608580c680cb0fc445a824100ea18cc107821307aa0f443098217079a10a407480e70f4e031409880d111c20c7c355861f04ba169a018c023009a006400780650972131c2048443006208fc0468eed11620b0c1078275042a02b46a481af02f222ea056c3cf003200940da8563189a17740d780ad077d0236699808b82f201ae776827504421f42018c019004601942218409098e133c026800f1a0a34240578471058634341a58d1102ea060c4f28bc51692045c19580d500610196011804d0032003c01280cf00ca08fc2048f91097601b4035853705160e6403cc8b118a901b669b85371a75019601180cf009a00640078025081202bc25d8065058601b429b828b14220df41cc8d11003202bc00783fb01ea086c10b81cd0a3e148430a85270a5217f42ff808d025a04cc4ed803b00f101b601280190046033c20484bb00ca003c035c3eb0431019669b853705b9008e0268019001e009401184b9099e131c204806b00ca0fc41208d7b00d301a403a406b801e33646738ce3036a097c1618cde8047013400c800f004601ac032c3f1047e3bb4107800304361eac3cf83cd0aee11bc03685c500c901a61078633079e01a2035c04d004608fc0358cdf07d63bf461f406b803200941ad814d04be0f147b88575062e05842cc817502f213f46714023809a159c00c800f004a12ec035853b0b7a022c12083f1116a35ec19c8075041e084c1ea802304360f342bb80030bfa17fc01e84330caa09f2045c06b19b206a4673406b804a12ec0268537011609041f8806b00ea18cc10783cf0b3208541e683d3071210846d481d306a102c622482f680d7013404583f1003205340f6842504ce00f4035408b809a00640078cd90672022c66f82c307f60f3c10a821b042e02c40e78097812e03d41be83008163284404b80f506fa0734290851f0c1e17f42ff85270a52283c046408b803207b4133803d18a901ae12087dd041e031c10d8064809b00640eb804d00d6133c2638409011602c476c82251aa902c600c81d700d6131c02684cf0812022c22180b1001e04a411e8225000622c401b8cc9186e0e6422882c7174504a600c800f1a9606d416140b19a72089475d408b8032003c6878e4d1ca611c460188b1191a110c71e80b107320d2c228818316fd01ae02681d70032003c01284bb019e01ac045853702520fac458840919a104a601284bb0032003c0eb804d019e01ac045853708123b12045c08b07d60484458818b19a904864588c528117071c69c406b83ae0064035808b0812394a045c1d7009a033c0358121011606a458a8cd1092603d41158d54824338f40d48ec480d7013406780250976075c00c800f0a6e01ac1f581211a1e395c12b8c8c824301340eb8019001e22c409040f3825202cc079412187d6009425d85370032003c4eb849301ea0df41cb8393039a219c7a88cc902de09fc1ff8313062e14145df82710ad901ae71e8339116232da026c1d7003233a402684cf098e35f41128db8809b075c674804d00d6369c09583eb18d101ae02681d719d20d6c0fe404d83ae35f411a8da7009a06a46e1404d804a12ec29b8019011631a4521849301ea0df41c981cd10ce3d446dc816f16ca09fc026806b0ada0c245f5404d94860d440908355009a2faa13fc3290b6213da11acd7d0032003c1ad8339054e31a20ebc019004a132c25d85390a6a075c067823508120064007827f050a0fac458818b18a10a161f588b119a509fe69b818b1d8d08d62658019001e08d4132c3d90fc622d211ac4cb03ae033c01284bb0a6a14e400c800f046a0b0c26583eb0a6a0064007826511620d0a132c3cf09960fac29a8019027a00940c0849301ea0df40e680b704ca04a47a88d4884cb3d4413f40b781ea07840ed84cb09260e4c1cb80b6846b38ec69b8ec7067210bc13d89351969075e01284cb097614d429c801903ae08d42048da507d6319c0958ce6846b00640f684091b89075e01284cb097614d429c801903ae07b411a80cb04ab0f6408940cb804a132c25d85350032003c6bd82c3004a132c25d8535003204f41e78181092603d41be8397072607340ed81e11ea236dc05bc0b7048a05bc79380270096095406542359ae606a46d241ed885605320ebcdc5035235fa0a6c35b029907461ec8d7a838f062c76441b582f20d2a0d4c01902ff003c0a5c21d07f5051e13d893480f71ef42b1405f9ea20734345402387b2319a00cc07b00be008c26584cf0032051c6778de507e2372412180750f560f342bb879f01ca14540e68003035a0bcc0bf414780f6017c01184c70996133c25c8019004a051c0a581a903570fc412082130f56039c1e641a987e209046e880750142083c31983cf00d237520a5ccf70a4a110c6798ced1dda205413a827b042a33fc0a583cb08420d4c19f85da829700941e783d919f615842b185990bba1374176850a828f375c0f58cfc820f282c0c48bd481630b0c03a8e3c80f702c402f8023098e132c2678019020e110c0a3807b07e2090c33a83cd0aee10842fb8075048612e401283d90172) (ReplayFast.packedGroup 6 0x3c0bf8ce706723ccc61f8ceb0a5608540728cdf022607cc04b40e5807a03ca055cf331c7501a61f8824100d1028603980ab025a046c050823d099e094400c813307e201d43d583cd08420d4c185830d0732216409882f101ca000a099c025161a06246df82011875028609684cf0032046c0398e51098e392c09e80a11af1046e03980ab0032354467280af003201cc0128a010236354c0c48399077e0d4c22d843706f612a41dd823a825f0064685412d81560fac039812d003204bc09883f90266042c01d8003001a1eac61d413384022eea098c12b18c904be096807301560fac00c81171ca232246bc824107e20232096c0ab07d6006408dc11b19c9045e039802502d20384427811701ea0784094c58f0a31045e24f84ad07fe1402062c23f1df902861f8824100ea02843ee8633041e0f4413b859d079a088c07480e70cbe1cdc40780c4816f1ffc15d40ab816e0b0405540b7816e045c00c8e38822f02ac05b8073003235e472883f10cdd02ae03980b7003200940558d3902463412055c025015609bc1ae8d0b0246041a07ec2f3000502ae0558ce8816f009403984cf109e006405b8db500f23ada05bc02500e6133c05b8169003203f46d18ec1014202bc0db8ec281fb006407e83f1014219bc1e68dbd085619e46e040fd803201e46df40b780e6133c00c8ce51aa202bc6a98679016d03c601f803b195d01ce01284cb01fa3cd40788073003236b4769827b07d632f408b8e05019e221c721411795de02b408b40fd81fa002400780f100e6132c00c80251c0a2e6c0b48117861e390a07ec0fd01e200641548eae815b03842c780ac81fb03c407cc0191b5903c60788025099612ec29a8539003203e4006800f01fa03fc7078b09031230e207ecb111c26062461e40f9804a132c25d85350a7201cc00c80f907d6000c01b803b199e2eec66583f902ca31da07cc019004a01e47618add1d7e09ec217816501f237ec01b8189184d03e624383cc815b025479680ac80f310b401f807881e303e4004800f099603c403940f980e603e401284cb097614d4161801907b236f207cc019000603f42658025097614d413280f881fb368c01e8c6481f30ce40f58d7a81e710ac03c40f1803200946b38b6102d20c3c6bc407980f20f32039c073001e003400c802519f20356500818917a103466868cfb02d22d5204ec00f001a00041098f0b079608cc1ea80f10cce084203cc3e1052501ce00c8d3f0996009402f809d097614d403983eb00f210bc065c8b11e163142039c019019609ec2178f0b1a6e281c13785c9007e01ca065cd3b07fa355a05bc0191a9e0ff469a409d80be132c01284bb0a6a02740548ce6813b33ac045ccdf19ce10ac785407f85aa129c16d828302cd01ce1ae80f901e1017e012809c809b05e416c4023847a0904723401980460064007804d00e6017c70d807f1cce22c464a839907d60d3c26383551ce60a24431407f8756006202fc05f098e132c011804d00e6022c05b8019001e0b0c45880cb00fe10e40da8c9680ff0064007807e819731fc711839903de24f202fc0b707d6009425d8023009a022c00c800f058622c421c853500bd02de045804d088601cc0118e190032110c05b84cb098e39bc3ec8e68816f110c00c800f004a12ec05b8e71085e24f4457815d0a6a39b205bc0251e6a14dc73782031cd9022e026844300e6008c00c800f1a02345416188b10a0606d404584c71a31022e1f58c4480e701340118019099e0ce40398d17192a03440678e6680e70064026808b0046110c05b80cf004a0ce403980cb00bd033e267803b021604bc0ba87d1036606b40d781cd04ea03ca02fcc9d00ea24f421c842f00bd032e0268023088602dc00c800f116200940398535067200640078439058502de19c8019001e0722045c023009a110c68a802500e6133c00c800f0116347c16185030a6e0a2c6908397085e025c2fc85170c86129c09b813504ea10f407e408b8046110c68a802500e6006400785350a060b0a02fc537193d013601180191b0a336c0268d6f00be132c2638d8d048605840bc8d8680bf008c66d8019001e009425d805f07d6316c0ea82c307b21e7c6c685351b15017e01180250976336c6c181ed043e363a026c02319b6361400c800f004a133c25d833918b603446c1804d1b1a0fc403a83d9079a10841a983b306a20df41cb835505ee0c5c18983ff095a106407a8097039a219c6c78f5109ee14dc6db404d8046133c00c833918b6003c0688d8302b2361405480ca8047013400c80230116133c26584c700be003c1d581eb1c6a391c72082090fba0efc13a835504c206ba02fcd75044a36aa026c05f004a12ec04580230032003c05b804d019e0fac06a823d0316083c458811681ab0fac10440cf9c6a08f40c58eb5041e14dc067404d809a017a05bc025097600640078339009a035445880b704823e4410781179986087429b8cbe816f0ce401284bb138a330424980f50a6a0df40e68f51197602dc12283b081ab0ce42fa405f8116008c06a8d9f07d6318402f812b1ae9017e011801901aa367c007808b004a045c2b38241042609d40d881af03b607840d9814302ea05c412782e104d6124c1be87d300be13e46d54117804600640078025097636c429a83fb043a36ba06ac08b00460344630833903d6)))) (q (q (q (ReplayFast.packedGroup 6 0x4077853d013a09ec21783cb04260f5407d405b81de032c057805a81df03fc0658111013b01ec02d800f02ca027403880af885e09ec0fc80250796084c1e78121116208c425c85350cb2314a04ec42f04f607e40388d55099a084c45882310cb2314202dc05b00f602bc038827b085e00940fc80f51a1d016e02d807b015e01c429e827b085e027400183cb042622c401b83d5046608e410886750b92199c1f3828f01de088c08f864b0cbd016e007807b085e09ec77480af00e2009400183cb116200dc1e78121042219d42e48535042a17746298389009a352c2d9800f0cba2f54081805b16ad02be057842f01963c2c088c02519f62814100818917a5032e03d8071885e01c2057c16500f610bc0388d0d00f60594007813d04f610bc08880af0426032c6aa82310402172c33a8bd30bee0f8402685911a9216bc0818b5500b70c740f2835500b5040e04c8103019103f626480b481eb14d409283ca81bb14d42d4855a819f301c0c48dda80f327b403c8cf080f710bc039802501ba033c6ed8e5f1a2624f473180f51cba149478583cb1cc20f3c3df822d0a6a06cc03d40f580e6344c49e8e63004a3c2c1e5829f1cc1033e06e80f504f601cc2178643019e045c07e4125879e04860928210822f009400b8df31d4a2b343df8189036609e461040fd80e610bc13d8643004a10741ec811701f9033e039842f04f6190c0128f0b07960f3c10880cf0b9208542ee85630a6a34b40f58e3081fb37c456480ad1d5103d613d80dd085e01cc012864301ea03f400b8df31d3e046e264884e81fb03740398025083a0f646f88e9d15923aa426280b481eb0374039811b00e6009420e83d91be234ac1878e2e81bb01cc217802501ba397c689893d1cc603d472e8f0b079639840da80171c2d03d6039842f1a2624f47318073085e167c7858e6081bb01cc07a80fd085e09ec321802501ba005c752812103c60f2c109834b046204ce0ba816a81fb059421780fd079503760b2827b001e01cc217802501ba0f2c1e780fd0a5614d4092c1250b9104be694812d8886348a07ac073085e09ec321802501ea046c00b8e9f0242132407241219a5a24d465540178a6a005a08dc0dd0b3e349c0c58e2a81eb059421780731d3a3a8c695806503163aa471784c501ca03d420e40e583c60a6407240fd84f610bc03980f5022e03f208cc05103c60a640d68283036622fc07b411784f634ac05788871d52133471741098cb21a6c25286e081fb34ac443821310ea38ba07ac39d1cc2051c69540dd885e09ec06e86431a590396028865905720a0a06ec27b085e07ac3218e30819f398471788871a55030e1788294816f10b401f83cb01fa0d1a052c3851ded01e60c48bc880e701ac03c84cf00e6132c26380191a36378473d8e830fb2387a050c031000501ce0398019004a2ab40c48201181d025e035807280f301ac04b806b003201e47418d1b00e6006455683f1055239ac1f5849319320df4085803b014a123470f4097801e003400c8025181e3784556818880f301ac00c80251e6a3a146c4841d07b20f6c740407380323622035c079012e01ac263801900e602841128eca814301ac03c84cf0032390a039c01900f236b40128201018501ae03580a1001e006403c88b1000632f401f83eb1d5d01ae05080b700e601e404b8db1044a01ac6d5817502ee2d7406e8273052e120c3da40c395de38140c48c308143006403c80b7012e08f40508e04816f039405b802500e601e404b80c30046083c109821d04f639147998e488187039400780b7004a01e404b8339018609041078213043a22c413d8cbf1e66330a061c33900f201cc57b8cc101ea033c0e680c31d65039600c80791c86006403c81171c0902de00c80791b59028601280b6812f006469f8079812e028403c84c701ca07ac03581790032351a072c073012e028403c84c70032046c1128ed680630fc4018407980f2025c055c23f03b23bb203cc09700e602840f5800f19d201e469c83eb0241028604b80a100e60064072812d0356359a04bc097014201cc08480ab0972046409787af026200647274131804a01a2097c0191ca102ae0848097014201cc0128119025e09041f887af015604cc79981310cea02346474131804a025c084807301420464097824107e21ebc05581331e6604c2099cd7b011a322a055c3eb015604c433a80791c7d04c61e98d7e81570fac01284bb0a6e02ac03c8d7a825f00946be85c11ca63ccc72b827b085e04bc49a8c8c825f0fac03c8e3c823300646e94109812e04ba079c00f004a0b0c29583cf0231025e2678097003203cc0bf8109067204c412083f10cea0234667824107e2023419c8025099e12ec00c85371995039e1f88241079a031c07387dc8263133c0bf8073026209ec21789350672006466641318672003c2678025116233447998cd4821304240538073003236fa084c0191b82133c079817f0032009425d85371b7903ce050807301e6042413d8153085e0ce449a8c7a8213028400c8e1300e6028407984cf004a12ec29b8339022203d40e6812d0482006463b867f00760422096c0191c2103ce00c8d66812f03cc08d80730142025c00c80af1aa503ce26780f302fe009426784bb0a6e00646a7411b803201cc6a840f38142039600c8cf8812f133c0128ce919ae) (ReplayFast.packedGroup 6 0x10a034c31d05290196220803080a7150c018404383d638da018c043006201a40328053002e01cc01283d91bb6398411380e1153a0272034c0730086005c012806900a60f647308f33099239740078e5f08e20d2c603818311622e0464881e30191014e03a8053008601cc7314069808600c4032c0731c2d014e0218031002e01cc01285451c2d010e018801700e60094021800d001e014c2a280a700ea0f6403b80170a6e04c2029cdcb14f206245fb40438062014c021801700e6009403283d90152029c1f88241011a01a46f88ac9073a038403d8050815338c471780698a6e01a2032c065014e0fc412087dd011a09d40d8805103b607844dd812918dd029e5668df31e5a038404ec4ed00f70a04094406580ea38c2021c01700e6009479a8043099a372c53c8e2d0312110c5fb8e2706d20b0c43183d903661efc717405380a6029c04e84d300e6009400b807b1e66134403280170a6e01cc75284430a4a3a44054834a80a7029c04e84d300e6009400b807b1e661344029806587e209043ee8065011a09d40288ca680a7014c053807305863a4203dc07b014f0274018801700e6009429c8f35099a11dc71780a71c5a110c1a585251c4e02a629580f3027e1ef2053c025002e3cd426680730062014c1618e26813b00c400b8073004a010c04e807b806201cc23b807a813b0094039801700863ccc04e80a70992019474d40a780e60194716409d9c62132474f407b9c5e3aa41f882410fba023413a80511951010e26a8f35099a38aa018c031001e0034039802503d6010a027c243017100c601883d900e6013c001803703d639840128043036a397a03bcdf11592062460f404f804a01cc00b81eb009e0284731404f89aa3972018c003006e00fc039802500620b0c55e8c17031237a4112804e80872a740674031800600fc00b8073004a0b0c74584d500e60bec1aa8030808307740d8403180a60f241e583f108420d4474840178062010467580310082363c03b8207008200c400b8d6d00ee0fbc03d8d7f0d5e010401880251b76132408d80430b3e11146e2407b808200c400b82c11ad9005e020803103d635fc007807707de009403d83d907a2371400b86af1b8e09041f78003041e18cc10b85a70cb6031c2bb86a300de168430b407b8a8601da021c16912fe010a03bc073008200c46ce404180ee00c4020807319ba022c03d8ce881170fb423f407b804a00c4020800f001201cc66e8ce5168a335c03d8ce306360c0c1be8485070a0d541a78cde80f700940cf859f02aa339c10a81c280ef00940398031008200340078077040e010203bcd5f06822f7a02dc24903ce05ca027c0730226000c0278e588083016c0188025013a01ec03b8cd7008233a41f6808b0d3e048c5a28cd906be064c22980e1044e028e07b8026808300c403b80250082336400b808a8083159c018807719ca027402d80030ce608cc045853d0b3e338c35784b309c20f8c1ad831b0ae61494020845f09b9022e0188ce70152022a03bc09d00b600c4053809d00f600940518017099a016c1f78031004a1abc1e483d900ee0a540dd8169063a06545d040a3813a016c1f780310d5e07ac6bb859f03a20f2204ec05b0062336c04e80af1b190276018805b19b60fbc3578d870b3e22d46c5407b80b600c4012809d015a01ea04ec0a3013902be1f783d300ea241c357893d046e0f641ea83d10c26169c21386ab060a19ac18c8692815b14ac10a80ad19d20fb41e985f9120e0f2410585c70b320f3c1b240ad802e167c66c804d19c5028e02d80310146029e1f785510cb60f341be842106a609b46d340a380b6009400b84cd07de00c42a8814b0cb60f340598da4813b016c1f7803103d6154408a8d7280e333746c087dd1b35016e039803119ba360402d8d5f00e600c404e8d71004a01c42668a23015901c6039803119ba01c46c0409d80e600c466e82c11b0101ee045825519cd016e039803103d635c4018807300b601c60538d9a80b701cc01284cd002e052c6cc4043816a05a45d2403180b600940388031001a003c057403180e200c402d88b118aa078c028811905320a0c15e80cb01ee022404180430772028c0c98cfe80e301ec103807080f701c4018807b07de016c3578e7f116213240728c9e80f70fbc02d8025000600fc1e483d9079a196c21080e906fa0d4c76387dd002e3b22018c07100b60094018807b001a081c057407b806201c404e807b00b6000c01b80cb804a02be67f8a1103122f5a04ec05b004a2ae46f38003006e062460a407b87de016c012807b1bb22a643298189180900c6038805b00623484038803100b63444007805b0ce614ac026823f043a35346ac859f1aad00c6007805b07de1abc04e8e251cfe000c1e4803107b23a242cf8e86813b0fbc007805b00f602dc08a8e3e80f7000c11e8467042501c602d807315a200940388df51d4e01ec71980e10252078407b87f302ea064c750840d171d01ee02d807300e237d473282c11a5d01c602d80731a5e003c02d807300e238cc4588cad1cca039402884cd04ea1f74755407180b601cc0f58e6480b7027403d807100b601ec2178025079619d428183ed002e347a04ec05b00f60274012807113d233bc1008189178d0276038800f085e34047858d1d0cea0fb40268d1f0b3e346202dc05b001a)) (q (ReplayFast.packedGroup 6 0x1a60558065804a005c018803300d2013c0388065006600c401280b700ea34cc18d834d1a6901d60278065006600c405b8d391a6e34cc33988b5063608c41f08d350a4a1ee404684dc80e301c40198031002e0094034c0b700d101c6019803100e202dc679407180ca003c0198031016e013469940699a7215146824065806600c4012801709aa34e401884431aa1014e18d808b011e006a019c04f0062009402983ed00ca00cc0348071044e010c357869f16a101c60348025002e019479980530ace01cc26840698066009400b80651e6614dc027805301560fb42b380310992022c4588c43079a10841a883b306a60e6c3188275050208442dc82150ba6055c2f781008067009400b80651e66013c02980ab07da00cc0188ced099233dc045806e80cb013c02983ed00ca1abc1f68031116a3522032c033009e014c1f680690ace0094032811b00ea014c1ec80ab006200941a084811789019602980ab006600c400b80251a1a0194264800901a101a601888b519f5014e019804f0062005c012807100d201dc67e81071a1e00341b4807b07b2014c79984c90966352a03dc025006200cc027807100ee33f40838017090201a203bc025002e00c403484d50a8a3424676831b00f61ee402981750ad101c6019804f0062005c03b802500e202840518201020d028e01284d50145029e22b848481470094116829102aa05d423c8201179d02860128cfd09aa33dc292831b0d5e1ee433983e109ba08c4046c15b0b3214742fb859080ef013c0198031004a01d403b83d909020234050810680f70f6403d40a1804a005c26a83d900623c2c210835106aa0bd418d809d979e27f40c4408d87b200c400b802519fa135467b831b00f73c2c210810f05e901de018811080eb00cc0188071804a33e410080d48067003c0278031002e01cc01280330ace01d479980771162134403c8071189901e60f18051035a09d40d98213046204cc3e84077804a005c03a8f330a6e013c01980ab07da003c01884c9058603cc458852b079e17bc1e6869f18860854210856107660d4c27285b10736012c31a895e80eb013c01980ab001e095401880171a1a01946a4807187da003c037c44909650196264800300763144020c35903c6014434d81ad050206641024033809e00c403780330a0e352a019c06f009e044c1e78025002e01947998537001e00c400188b101e600dc629852b0be217bc10a85610b66139c27285b100820df41ca839b0606012c18e813912f600cc4d2406f809e044c1e78025002e019429b800f006201cc26a806f0be217bc2838003007600dc626852b042a15842d685ab00e201061a980630b9e0102038c37d072a0e6c181833300960c7409c899d04a625ba037c0170a6e03ca034cd510a8a342a032c2550062005c01280531aaa13546a4831b02f21ee46a740539a1a15146aa404f806201cc694812d00e600c4032804f1a5a0094039803100f234a40068cf1002e0b0c1ec8d2b02463ccc68184c900a6349a032c073006204bc012801700e600c400782551a563ccc29b80651a0613246938d290a4a03cc16185dd0a560d2c09f850c80cb009400b80730062003c12a8d2b1e6614dc027815909a203cc16188b10be214ac1e782150ac216cc4f68d2d188e3bb40ee8326809f01cc018812f00e600c4012804f001a003c03c404f80e600c401280170a8a340c02780730062009400b84d51a4e0b0c1ec8d2b1a52014e67882910f7e03ac5e4404f80e600c4012801709aa349c16183d91a5606d4694404388a60d7c0c9887d0382028a018c043040e010c1f78031002e16f42a883c900060f541e8866b079a196c14a846b07460c7421986890c4a18fc0a0860904b20b2c037811c808700c40398d8100e600c402980730062005c021804f1abd010e0398031004a010c00b40539b360fc4120801700e622d46cc85371b361a0c038404f804a15141608d70808713542a28d95044a35c2018c031040e00c40278065008601da027c06500ea010c034805307b200c400b802500f6081c027407b89921edc08d8de2809f0aa46ee8e6f1c32013c736407580a600c40618075002e010c01284d5006201de1f782a90d5e39a203ac031040e010c0188003007600dc012801709aa01ea021c06900a600c40738075008601dc03280c3002e00c41f782a9011901de01883d901ce081c0328025055237fc71e8ec5045a055411e8804808701d40188017004a1514032820700620fbc35782a9008501d602980e700d20f6400b802509aa01d4264811b0f6e385203ac0e7002e00c401284d500ed01a602983d90062005c012800f00ea0aa403480a7013a009400b803107b2003c05080a78a8a13243db80030076042464d40a1801e000c01d803700f70a5418e8295063601ea034c07500d2003c15480651c32028473740698062003c1548075002e009426a8069013b096c7344069806201a4018825b0062003c0128017000600dc01d84d500f7196c1be8353170e325c1bb8c0c80eb005c03a803101ce0fbc337807b00ca023601285450d5e3aea03dc025002e1514018800f01ce0fbc337805307b213243db8ec500f6066c5d4831d016101ee0b8869b04620234668407580ea00c4073807787de19bc22081eb1c7901d603a825b006101d6012801709aa00c41f7866f00ca) (ReplayFast.packedGroup 6 0x2a600781508137003c0048b6c8023004401c8073813601ca053c3f50d5d028e1c2863c802b0e6c00a408b802e377a041c08906fa18f2025c09900960af4041405981160162044c35301120b5c028405586b61f8417b83cf062e0152050c4bd032d027e26483d680db01b404f8e3107de391a04fc3f107ea38a204acd43047e345a03dc017195d01a6227807a80ab01a4291805481170924123801080df005c683404b813201ca00dc4b509721582002c005001e002400d400d802e2cfa002c009001a02540028b2900d62c9a002c08b000a12fc2718f2d009500160068095001201bc599808b000a2cd45988b2f0636166c29284dc811700240068095087e2cc459781ad039a078c2c58b1e800b0384004800d1662022c0e681e103c6001458f84bf0b162cba045c1c501c22c8404580110492029c597831b052a2cb2045c4cd0322091c0b6406f8012003404a822d00de022c0ba8b2f08f22cc204acfa301c207840128004804f07fc16f82d3004d023e29b85b507ba08a2046c35b09650216152830280ff37ac10e8e9680f70e9c2f4401b96d22db400d8b5880db340c68783ed1a0d018e23e8372800b00140944053800a014a030c005031901660028094809700142764039800a0772013c00506fd0056002804a802300140134007870a19da002c007000a0234256849f0962129c03d837a800f0dc4002c005001a0b8416d82e505aa0bac02c400580fe001c1a8834f000a10841be8011002e2712008c01500220b5416d82e105ca005c4144011813e24d2003c0110072001c4c340398022000c01c8a288023080403f8005002200540038995130624d42168998802309d400880630005016600b882a800f04ec09b80068053002c001401593d2277c00d89f8800f01640468638800b001c002813b026a0d5c17082e5027200ac04781a4800f001400384b9027604e4016814f0055001e3db8005095a04ec253813907be06040cf802a800b04ec09a8357016600543238083039a001c002802902be188c0b184db016d00a60028f650052028c0b1402989b61d6c527400594ea29fc09d81370052292c78d8005131d00a617082d50496131c3db8a9113ca0b6c09e821d045e02bc1208a95004a1352003c13b026a0054041808506fa191c0598357005201845258a7f000e000c01f8a1880c304ec09a8357016600543238083010a0df401480a1039a057a014c1cd00522a247a88a8c805304ec09b8f1b039a00a456c899d000b00e40028002805305f40af4015816604ec09a835705c20b6c25882e505aa02d405880ad13ca00540d38841064205f47aa80290f8d005609d813506ae02b44f28943015202c405a80b300c20b8416d84b1094e0b9409c80b909b6167c31181a3140a17cc18e8a010da21be43af87b10f92179405d8531002a1f1c23a81fb00d902b605a80b3063a02b200ac13b02721b6438180150f8902b605880b9015a02ee24f81bc817304ec09a835705c20b5412540b1895a12c419a40a9816a04ec09a80a9016102de50589e5047e27a2054c65d015227e205ac13b026a0d5c53c89ed153a08f40b181cd010502ce4aa813b026a0d5c4af80b3002209d44438960816725ac24f84a708762554323896507de04ec09a80b185ce0c1a050c0b101422a22058c17702fa2982057c007027604e437d86d3002a051203fc49f00fd02b609a8139015a1bf437a80c10e0502b60568859017a1dc2056c0bf01761e32054c3ef07ea2bda053c195099205b2051c23d04862ad2046c3550962129c080808d0146005c552800f002e01ac4b5840f1581028e00b8a5c811b005c0468a5c8143060c0be8a4a811f12b409d84b10272005c016802b15de067c00c8332811b04ec09c8464811706547ac40878c161924219407b8c72012c0c6810480ef31846578431198501d671c836917f1011e023843d08b60d3a039c0830af6021a038c00f03ed01be11688da80db0abc0864031897a00c2034c4bd01b9016e45e824c806713340f18359093a00ca029c4bf01f9013e264819b02e10106264804080671a6c0f1805b06fd00c629a861a802f005c029804f006600c466f80a519d1005e00b8053009e00cc0188cdf19c601961c286a0802f009426a801680a700cc018807319b9013e02780310066336a021cf2d0085013e018803300e6337400b8025009e335c0328cd90a8a33a403483d919ce3ccc264805280d301cc019803119ba009400b854519d20fb41e44065806200cc672807319ba005c0128065024633a2032c02509aa338c18d80a6809f00c4019807319ba005c012825519ce3ccc0278cd90a8a1324674805380a6338a027c04f015633a2027c02509aa141c671403380ca00cc012801b006201b2019c031003601a40198025002e013c2a28d1f07da0b0c2818f33099201bc68c404f809e0196032801b0062110c68a404f8066006c01880251a02013c036c071001a01b2038c0250ca601b61a08bc6809f009400b8031003601a4677828d009a013a034c00f19dd019600d80311a35013e1f68d1909aa347a019c0730062344c00dc069009e0194019801b014a0fb42b38031004a341408d86af1a65006e0278065006601a405b80311a0a33cc00783ed0062005c2de8025116a0f2469b806d079e14ac7998215099215846998599063615c426e85130035))) (q (q (ReplayFast.packedGroup 6 0x361201ac017061e2f3467080370b6e2f32017c01719c100b600c8dce801b04f40064019805e0062013c69f173100660208001001b003c0168047005a003402080350096006400b8caf01e201dc013404b802e3184661827b042608c4027844b197500d601680410b7a005c65e8477197e100465d80ad063601c423c852b09ba086c09f840b00d21432016c00d0082005c001803b006a0e3c19b80670d420c5c0328daa801b003c020800d003200b400b8b5c801b000c006801701e100360208003007600b40064041808202bc00b8e5a808f005c64a4041808201ac00b8dea808301ac020800f00d6005c1554041802e328a01ac0350b4900be19c8017005e011c0f181ad0366014414082990082012c02f8e730d2e2e12025c04b0396077c03940618b863b7c1e2825e808f0ce4023405f802e01e40174047802e0464017c0011bd5006e1cc817b005e011a000c0170036017c00080171bee001c705405f802e006c0308cf48037005c6ef801b00be018c00b8025006631cc1c786a100f6380c328830316da0c5c032c09f03360cbc433854c8037005c6ef8e0900360194705401b802e377c005801b19e901ee05481bf17e1019667a83f504d9000601285450001001e003801880c707ac6e740018002373a030ce09014637da00dce091b9e358c041801b18e5017e00b8cf48047008c04a8d0680bb0b8c6ef40399c7e059471d402f88f6018a014c13d00510006000800b0052005c6fb4001802e00e401480011bd6017c0558e08800300a4017800111fe0d6c70240398052022a017c029001600bc2f38ddc8053003c01c8029001600bc00b8eac807300e400b800b005e34c201cc225001e005c0058e67005f002c001803f003100a6007800b00320aa4012800b002e13547598039001608fc09381b3002e00a434a8b908053002c00b8029001e000c6cf8037005d00e600580171ccd00be6118011831e026400880d3019100a60058029003100ae36e88f307920f2c2348447080a0ea404340298016003c15480df00f5009e1c283488037042c1da400b8016005c0ac80391c0a00a400d8deb005e380c01381e916d9009e701805d1c0a02640138317083e03b4015402f80ba01845b6809b0059006e00b800b005200e402e8e05005e006c7018b6d064a0a82014c0170016358c0148c73025633d201cc0170016358c1008bf0801700e4005801703d6338201cc00b002e3612017c4c707d500a6045800b80ca00a401c80170016063c02e8507005e01fc5cc80250022023c2e08ecc80ff00bc02e806103d62d3a032c0290072005c005805d0a0e00bc5c28e7300c30cc4230405d80ba0d3c1a9843700c101761cd801500c20b3201cc039002e003c45881eb189500f66a0859f1a8500e600b800b1a2e067464a40298052005c01c81eb179900e600b8029181500be007802d863a0212013c02d005e035c01381a480370e6424c82b28017005c057800a8023004401c86408017396c005803d1d2d002e032805d0036002c21a84b500fe3a4c0bc800f069e025c0a1407f898a02ac74c401b8036019660c8029806e00a200dc00b06aa10dc030801b1d2605e425a800f086e01840a181b3031e22c40d68ca3011e00e200dc4c50b623a6411f86dd041e0f3c10a801a80170d4403f8c1900ca3a4c74a800b0372029203fc4b506de0d4c007807f1d26025c052c1790285025e00781b3031e22c40d68ca30072023c00a407f8972131474c823f1162084c65182cf04ea0e6c2994065876612e426280b306f617642e98497057d017602e87b7004a3cd40328e971d3202d472d406587d601ac06f8c9480bb01747498179004a12ec29b8e5b00fe20ba02ec3eb004a12ec29b805d192a09a465f405d9e6a075445b8ecf018a39ca01ec2631a49006605c801900ca005c07c8d928033006400b8daa8033006405c84c9098a131c01e8d7d1ae202946ba403d8172006426284c700ba025c05e80bb007a02f626380171b2502ee0618db0812f131c26280b9012e02ec6d880cb19d102ee26284c7012e00f405c40978972366c6c98d81047e084c13a80bf0cd901766b58d5f014a358a01ec3851dbe18f41f68ce08033005c01e80191ac602e4019805d18c100f600c80b9007a358c6d5800f012e02f46c940979b5a0ce405d403d803202e4060803d1b62364c6d98dad06b6079448e8b5d0336027c34d81cd06c2159201ec0c11ac6006405c8db11b6636b41ad81f11ee200f418b8c6101b6025c32c40c1803202e40608d931b5a0e140208c61007a1dda060cd63003202e46d680410177318401e8266812f0f8411883d2803300646ad8097001e02e405d80c11ae1025e00c8d77012e356c05c800f1aea033c00780b900aa35e2067cd7b082a35e2065c3850cb5006600b80b90196358c6d58dad001e023400c8d92819702e404b8d631b5a003c6c280551b5e098c67040c9834200aa02dc05b0eb1030e6e38dbf08560d6c2e18f7105fe21ea05fc3f119b902ee00c8d78812f02e404b80bb1b3635ac0078db10aa233a205dc097017202ec05f8d70818302346bc40bf9ab6003c6ba855119b102ee00b80ba817b02346d640bb8156361205cc0171b3d02de18e88f2816b08fc3b340b386a20ecc1b140b1870a0f02057c017003201ac73a40818536020200ac395002902b665e85251975) (ReplayFast.packedGroup 4 0x1254305862b0c7e18a40088185030e000c00980cd0039004e02280928023002417b82f9081a007c0108049008a004a006c0351a0a065426480d9169a0c7434d83371891001e011800700660032003c04700d6008c00880070062389c5408a7d0a7216f400780390b8238ec2d484bd1c6a14ac10a8561079e00ac36e88f3016e22c41aa8075062e2de402d8c828073180471340318082008c027859f001e00c4295401180220102018c21d006100460038011009e38fc71c80b9007238dc0288148809f141c0274051842a149418d8071053a13741e78366809f005c7204011800e008c00780110a56087471d80319c8a110468640118a6a16a425e852b042a024401880a1010206ba003c023000e01041c2800f0ca2013c02b852b043a014404680111a12196c72040519a16196c7214011801e01545be80111915013e058838517f601845ff404b8d420cf42594007800e010600b8e28800f003c0038d110aa23922003c13d0676001a011c0af027a006402080231c32385c680813d0032028c711402380d604f400c80231c6204f400c80411c7a391c0658d0e808304f400c8041008f005c70d404180d604f400c80231c62391c2208d0e8047005c09e8019001e341c011806d0fba000c06380e31ae900d60128341004a005c01a8c0b0402)) (q (ReplayFast.packedGroup 3 0x3a4c00e800480171abc35083f5071e3302002c3f50d5e009a000c001005d000e02580028003004401a806f00160044000801d000a00345a64005800a0aa200ec0250085006e012858f01c20162008c001002e34c4008803f005d00460018017001e33d2000c02f0002002e00b8d1700d63492000c00105fa0094100801100162f12008c201002e009400c8011000a07d45e640118032014c100802508960272005c00706820042000c0171a2e005c01a800b1a8a00d4000827b1dda003c772804d007a34f2009c01b07321142008c0011b950036004800d1a660c6c4fa89f105ee0be432886af089a0e041c6838f0806) (q (ReplayFast.packedGroup 2 0x302c64a80131cb60ac40428b85062e1184228805b06de0052002c0031c3600d402e40038032000c266801a800702bc00c8001004a00140018e5b1d32090400e820f1d2a2e2c10a807d0819000e00c801d000200140068b9f00121a84001800b06fa0224759400d800a029c0004005815e006402980011d9e) (ReplayFast.packedGroup 1 0xb8005000607ac0004003800600946ba8007005a0d041008bfa800b000c70d80351bbe00a40078d85000a00fc01b803b1cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31718 : (runProg 6 (evenMask 217) (s31718,get4 s31718 0) p31718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h17 h34 h50 h51 h53 h55 h57 h69 h73 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s31718 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1235 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2240 u75 75),Z6968,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3234,Z7545,Z3234,Z3234⟩⟩,⟨⟨Z346,Z5706,Z346,Z346⟩,⟨(R u85 Z1507 85),Z6419,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2431 112),Z7098,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3722,(R (R Z7724 u89 89) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R Z697 u10 10),Z5828,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6664,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨Z2680,(R (R Z7321 u75 75) u89 89),Z2680,Z2680⟩,Z5007⟩,⟨⟨Z1004,Z6028,Z1004,Z1004⟩,⟨(R u55 Z1983 55),(R Z6830 u89 89),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z3032,(R (R Z7435 u77 77) u89 89),Z3032,Z3032⟩,Z5263⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u132 132),Z5556,(R (R Z165 u3 3) u132 132),(R (R Z165 u3 3) u132 132)⟩,⟨(R Z1330 u10 10),(R Z6313 u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2295,Z7007,Z2295,Z2295⟩,⟨Z3333,(R Z7585 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z404,Z5745,Z404,Z404⟩,⟨(R u96 Z1559 96),(R Z6502 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2477 112),Z7137,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3832,Z7786,Z3832,Z3832⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5856,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1828,(R Z6715 u75 75),Z1828,Z1828⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R Z7352 u75 75) u89 89),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z5072⟩,⟨⟨Z1035,(R Z6084 u118 118),Z1035,Z1035⟩,⟨(R Z2028 u119 119),Z6871,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3074,(R Z7462 u77 77),Z3074,Z3074⟩,Z5303⟩⟩,⟨⟨⟨(R Z218 u21 21),Z5630,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1376,(R Z6340 u77 77),Z1376,Z1376⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7054 u75 75),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3452,(R Z7612 u105 105),Z3452,Z3452⟩⟩,⟨⟨Z531,Z5779,Z531,Z531⟩,⟨(R u96 Z1603 96),(R Z6574 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2557 113),(R Z7156 u105 105),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z4751,(R Z7810 u118 118),Z4751,Z4751⟩⟩,⟨⟨Z897,Z5872,Z897,Z897⟩,⟨Z1886,(R Z6743 u118 118),Z1886,Z1886⟩,⟨Z2959,(R (R Z7380 u75 75) u105 105),Z2959,Z2959⟩,Z5144⟩,⟨⟨(R u85 Z1122 85),Z6138,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2074 112),(R (R Z6917 u75 75) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R (R Z7482 u77 77) u118 118),Z3109,Z3109⟩,Z5374⟩⟩,⟨⟨⟨Z300,Z5679,Z300,Z300⟩,⟨(R u32 Z1431 32),Z6378,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2386 112),(R (R Z7075 u77 77) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3572,(R Z7702 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z628,Z5806,Z628,Z628⟩,⟨(R u96 Z1653 96),Z6618,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z7300 u75 75) u77 77) u105 105),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4893⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z5986 u89 89),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1934,(R (R Z6788 u77 77) u118 118),Z1934,Z1934⟩,⟨Z2996,(R Z7403 u77 77),Z2996,Z2996⟩,Z5203⟩,⟨⟨(R u85 Z1185 85),(R Z6238 u75 75),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2189,(R Z6938 u77 77),Z2189,Z2189⟩,⟨Z3167,(R (R Z7517 u89 89) u118 118),Z3167,Z3167⟩,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5503,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u96 Z1242 96),(R Z6284 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2249 48),(R Z6984 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3261 u119 119),(R Z7550 u105 105),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5720,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z6426,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2457 48),(R Z7102 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3741,(R Z7732 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R Z721 u77 77),Z5835,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1796,(R Z6678 u118 118),Z1796,Z1796⟩,⟨Z2754,(R Z7326 u75 75),Z2754,Z2754⟩,Z5056⟩,⟨⟨Z1010,(R Z6044 u77 77),Z1010,Z1010⟩,⟨(R u55 Z1991 55),(R Z6836 u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z3042,(R (R (R Z7439 u77 77) u89 89) u118 118),Z3042,Z3042⟩,Z5267⟩⟩,⟨⟨⟨Z187,Z5573,Z187,Z187⟩,⟨(R u74 Z1349 74),(R Z6318 u77 77),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2308,Z7013,Z2308,Z2308⟩,⟨Z3361,(R Z7598 u105 105),Z3361,Z3361⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5757,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1574 32),(R Z6510 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2481 112),Z7142,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3861,Z7794,Z3861,Z3861⟩⟩,⟨⟨(R Z775 u75 75),Z5860,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1852,Z6722,Z1852,Z1852⟩,⟨(R u55 Z2844 55),(R (R Z7365 u75 75) u118 118),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z5097⟩,⟨⟨Z1041,(R Z6108 u75 75),Z1041,Z1041⟩,⟨(R u48 Z2041 48),Z6881,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3080,(R Z7467 u77 77),Z3080,Z3080⟩,Z5307⟩⟩,⟨⟨⟨Z262,Z5645,Z262,Z262⟩,⟨Z1404,(R Z6348 u77 77),Z1404,Z1404⟩,⟨(R u48 Z2351 48),(R Z7060 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R Z7617 u105 105),Z3460,Z3460⟩⟩,⟨⟨Z565,Z5787,Z565,Z565⟩,⟨(R u32 Z1629 32),Z6590,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2605 113),Z7161,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4776,Z7817,Z4776,Z4776⟩⟩,⟨⟨Z920,(R Z5934 u118 118),Z920,Z920⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),(R Z6766 u75 75),(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7385 u75 75),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5152⟩,⟨⟨(R u85 Z1129 85),Z6145,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6923 u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7490 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5380⟩⟩,⟨⟨⟨Z309,Z5686,Z309,Z309⟩,⟨(R u96 Z1445 96),Z6390,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2402 48),(R Z7080 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,(R Z7706 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z638,Z5811,Z638,Z638⟩,⟨(R u96 Z1657 96),Z6628,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2664,(R (R Z7305 u75 75) u77 77),Z2664,Z2664⟩,Z4901⟩,⟨⟨Z980,Z6000,Z980,Z980⟩,⟨(R u34 Z1943 34),(R Z6795 u89 89),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z3005,(R Z7408 u77 77),Z3005,Z3005⟩,Z5230⟩,⟨⟨(R Z1199 u119 119),(R (R Z6250 u75 75) u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2201,(R Z6943 u77 77),Z2201,Z2201⟩,⟨Z3181,Z7531,Z3181,Z3181⟩,Z5414⟩⟩⟩,⟨⟨⟨⟨Z141,Z5508,Z141,Z141⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6290 u75 75),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2260 48),(R Z6989 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7559 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z374,Z5727,Z374,Z374⟩,⟨(R u32 Z1533 32),Z6438,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2466 48),(R Z7119 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3761,Z7774,Z3761,Z3761⟩⟩,⟨⟨Z738,Z5845,Z738,Z738⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6686 u118 118),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7331 u75 75),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z5062⟩,⟨⟨Z1017,(R Z6058 u89 89),Z1017,Z1017⟩,⟨(R u55 Z1997 55),(R Z6856 u105 105),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z3048,(R Z7453 u77 77),Z3048,Z3048⟩,Z5283⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5584,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,(R (R Z6324 u77 77) u105 105),Z1360,Z1360⟩,⟨Z2315,(R (R Z7017 u105 105) u118 118),Z2315,Z2315⟩,⟨Z3397,Z7603,Z3397,Z3397⟩⟩,⟨⟨(R u74 Z497 74),Z5764,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1579 32),(R Z6522 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2485 112),Z7146,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3875,(R Z7800 u105 105),Z3875,Z3875⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5864,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1864,(R Z6726 u118 118),Z1864,Z1864⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7370 u75 75) u105 105),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5127⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6118,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),(R Z6890 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3092,(R (R Z7472 u77 77) u105 105),Z3092,Z3092⟩,Z5353⟩⟩,⟨⟨⟨Z288,Z5651,Z288,Z288⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z6360 u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7065 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3512,(R Z7625 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R Z591 u10 10),Z5793,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1644 96),Z6598,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2626 u119 119),Z7170,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z4789,(R (R Z7824 u105 105) u118 118),Z4789,Z4789⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5956,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6773 u75 75),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2985,(R (R Z7390 u75 75) u118 118),Z2985,Z2985⟩,Z5184⟩,⟨⟨(R u55 Z1158 55),(R Z6152 u118 118),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u34 Z2138 34),(R (R Z6927 u75 75) u118 118),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3150,Z7495,Z3150,Z3150⟩,Z5389⟩⟩,⟨⟨⟨Z316,Z5695,Z316,Z316⟩,⟨(R u96 Z1452 96),Z6398,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2406 48),Z7087,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3620,(R Z7711 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5815,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u34 Z1727 34),(R (R Z6636 u105 105) u118 118),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨Z2672,(R Z7311 u75 75),Z2672,Z2672⟩,Z4916⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6008,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6801 u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7414 u77 77),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5248⟩,⟨⟨(R u32 Z1212 32),(R Z6261 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,(R Z6952 u105 105),Z2205,Z2205⟩,⟨Z3191,Z7536,Z3191,Z3191⟩,Z5459⟩⟩⟩,⟨⟨⟨⟨Z160,Z5540,Z160,Z160⟩,⟨Z1311,(R Z6298 u77 77),Z1311,Z1311⟩,⟨(R u112 Z2274 112),(R Z7002 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7580 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z380,Z5741,Z380,Z380⟩,⟨(R u96 Z1547 96),Z6446,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2473 112),(R (R Z7123 u89 89) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3827,(R Z7780 u105 105),Z3827,Z3827⟩⟩,⟨⟨Z742,Z5849,Z742,Z742⟩,⟨(R u34 Z1819 34),Z6708,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u55 Z2807 55),(R (R Z7347 u75 75) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z5068⟩,⟨⟨Z1024,(R Z6074 u105 105),Z1024,Z1024⟩,⟨Z2016,(R Z6863 u105 105),Z2016,Z2016⟩,⟨Z3052,(R Z7458 u77 77),Z3052,Z3052⟩,Z5293⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5603,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R (R Z6330 u77 77) u118 118),Z1371,Z1371⟩,⟨(R Z2342 u105 105),(R Z7028 u118 118),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3434,(R Z7607 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5771,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1599 96),(R Z6530 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2512 113),Z7151,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3880,Z7805,Z3880,Z3880⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5868,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1870 u98 98),Z6734,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2930 113),(R Z7375 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5138⟩,⟨⟨Z1114,Z6133,Z1114,Z1114⟩,⟨(R u112 Z2065 112),Z6895,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3103,(R Z7477 u77 77),Z3103,Z3103⟩,Z5365⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5666,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z6370,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),(R Z7069 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3536,(R Z7697 u89 89),Z3536,Z3536⟩⟩,⟨⟨(R Z616 u75 75),Z5799,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1649 96),Z6606,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,(R (R Z7294 u75 75) u77 77),Z2647,Z2647⟩,⟨Z4862,Z7840,Z4862,Z4862⟩⟩,⟨⟨Z936,(R Z5970 u77 77),Z936,Z936⟩,⟨Z1927,(R Z6779 u77 77),Z1927,Z1927⟩,⟨Z2990,(R Z7397 u75 75),Z2990,Z2990⟩,Z5191⟩,⟨⟨(R Z1169 u21 21),Z6164,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u34 Z2144 34),(R Z6932 u77 77),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3156 u117 117),Z7500,(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z5395⟩⟩,⟨⟨⟨(R Z324 u135 135),Z5700,(R Z324 u135 135),(R Z324 u135 135)⟩,⟨Z1478,Z6414,Z1478,Z1478⟩,⟨(R u48 Z2411 48),Z7092,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3672,(R (R Z7716 u89 89) u105 105),Z3672,Z3672⟩⟩,⟨⟨Z680,Z5824,Z680,Z680⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),(R Z6648 u105 105),(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162)⟩,⟨Z2676,(R (R Z7315 u75 75) u118 118),Z2676,Z2676⟩,Z4942⟩,⟨⟨Z993,Z6020,Z993,Z993⟩,⟨(R (R Z1975 u98 98) u118 118),Z6810,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z3026,(R (R Z7418 u77 77) u118 118),Z3026,Z3026⟩,Z5258⟩,⟨⟨(R u32 Z1219 32),(R (R Z6266 u75 75) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2223,Z6963,Z2223,Z2223⟩,⟨(R u55 Z3222 55),Z7540,(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z5490,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u96 Z1236 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),Z6969,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3250,(R Z7546 u105 105),Z3250,Z3250⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5707,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1515 u77 77) u89 89),Z6420,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2432 112),Z7099,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3733,(R (R Z7725 u89 89) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u74 Z714 74),Z5832,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6668,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2748,(R Z7323 u75 75),Z2748,Z2748⟩,Z5015⟩,⟨⟨Z1005,Z6030,Z1005,Z1005⟩,⟨(R u55 Z1987 55),(R Z6831 u89 89),(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨Z3035,(R (R Z7436 u77 77) u89 89),Z3035,Z3035⟩,Z5264⟩⟩,⟨⟨⟨Z184,Z5557,Z184,Z184⟩,⟨(R Z1333 u10 10),(R Z6314 u77 77),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2303,(R Z7009 u105 105),Z2303,Z2303⟩,⟨Z3335,(R Z7586 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z405,Z5746,Z405,Z405⟩,⟨(R u96 Z1560 96),(R Z6504 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2478 112),(R Z7138 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3858,(R Z7788 u118 118),Z3858,Z3858⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5857,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u34 Z1830 34),(R Z6716 u77 77),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2840,(R Z7362 u75 75),Z2840,Z2840⟩,Z5077⟩,⟨⟨Z1036,Z6092,Z1036,Z1036⟩,⟨(R u48 Z2035 48),Z6872,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R (R Z7463 u77 77) u118 118),Z3075,Z3075⟩,Z5304⟩⟩,⟨⟨⟨Z247,Z5634,Z247,Z247⟩,⟨Z1380,(R Z6342 u77 77),Z1380,Z1380⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7055 u75 75),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3454,(R (R Z7613 u105 105) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5783,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1606 96),(R Z6576 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z7157 u105 105),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z4757,(R Z7811 u118 118),Z4757,Z4757⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),(R Z5891 u75 75),(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6745,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2962,(R (R Z7381 u75 75) u105 105),Z2962,Z2962⟩,Z5145⟩,⟨⟨(R u85 Z1124 85),Z6140,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2076 112),(R Z6918 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R Z7486 u77 77),Z3115,Z3115⟩,Z5375⟩⟩,⟨⟨⟨Z303,Z5681,Z303,Z303⟩,⟨(R u32 Z1432 32),Z6380,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2388 112),(R Z7076 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3595,(R Z7703 u89 89),Z3595,Z3595⟩⟩,⟨⟨Z632,Z5807,Z632,Z632⟩,⟨(R u96 Z1654 96),Z6620,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7301 u75 75) u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4897⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5988 u89 89),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1936 34),(R Z6790 u77 77),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2997,(R (R Z7404 u77 77) u105 105),Z2997,Z2997⟩,Z5211⟩,⟨⟨(R u85 Z1186 85),(R Z6240 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2191,(R (R Z6939 u77 77) u105 105),Z2191,Z2191⟩,⟨Z3175,(R Z7519 u89 89),Z3175,Z3175⟩,Z5408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1255,(R Z6286 u75 75),Z1255,Z1255⟩,⟨(R u48 Z2254 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3262 u119 119),(R Z7551 u105 105),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z353,Z5723,Z353,Z353⟩,⟨(R u32 Z1523 32),Z6428,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2461 48),Z7104,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3758,Z7770,Z3758,Z3758⟩⟩,⟨⟨Z735,Z5836,Z735,Z735⟩,⟨Z1797,(R Z6680 u118 118),Z1797,Z1797⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7327 u75 75) u118 118),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5058⟩,⟨⟨Z1014,Z6046,Z1014,Z1014⟩,⟨(R u55 Z1993 55),(R Z6849 u105 105),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3043,(R (R Z7441 u77 77) u89 89),Z3043,Z3043⟩,Z5270⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5574,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),(R Z6319 u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2312,Z7014,Z2312,Z2312⟩,⟨Z3393,Z7599,Z3393,Z3393⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5758,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u32 Z1575 32),(R Z6512 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2482 112),Z7143,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3863,Z7796,Z3863,Z3863⟩⟩,⟨⟨Z777,Z5861,Z777,Z777⟩,⟨Z1853,Z6723,Z1853,Z1853⟩,⟨Z2866,(R Z7367 u75 75),Z2866,Z2866⟩,Z5101⟩,⟨⟨(R u85 Z1070 85),(R Z6110 u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2044 48),(R Z6885 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3081,(R (R Z7468 u77 77) u105 105),Z3081,Z3081⟩,Z5309⟩⟩,⟨⟨⟨Z263,Z5646,Z263,Z263⟩,⟨(R (R Z1407 u75 75) u89 89),Z6350,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z7061 u75 75) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z7618 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z573,Z5788,Z573,Z573⟩,⟨(R u32 Z1631 32),Z6592,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2615 113),(R Z7164 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4778,(R (R Z7818 u105 105) u118 118),Z4778,Z4778⟩⟩,⟨⟨Z922,Z5942,Z922,Z922⟩,⟨Z1899,(R Z6770 u75 75),Z1899,Z1899⟩,⟨Z2978,(R Z7386 u75 75),Z2978,Z2978⟩,Z5156⟩,⟨⟨(R Z1147 u118 118),Z6146,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6924 u75 75),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7492,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5381⟩⟩,⟨⟨⟨Z310,Z5692,Z310,Z310⟩,⟨(R u96 Z1446 96),Z6392,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2403 48),Z7082,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3617,(R (R Z7707 u89 89) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5812,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u96 Z1658 96),(R Z6630 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2668,(R (R Z7306 u75 75) u77 77),Z2668,Z2668⟩,Z4903⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6002 u105 105),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1948,Z6797,Z1948,Z1948⟩,⟨Z3006,(R Z7409 u77 77),Z3006,Z3006⟩,Z5236⟩,⟨⟨(R u32 Z1203 32),(R (R Z6252 u75 75) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2202,(R Z6944 u77 77),Z2202,Z2202⟩,⟨Z3182,(R Z7532 u105 105),Z3182,Z3182⟩,Z5416⟩⟩⟩,⟨⟨⟨⟨Z152,Z5526,Z152,Z152⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6292 u75 75),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2261 48),(R Z6990 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7560 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z377,Z5729,Z377,Z377⟩,⟨(R u32 Z1534 32),Z6440,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2467 48),(R Z7120 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3762,(R Z7776 u105 105),Z3762,Z3762⟩⟩,⟨⟨Z739,Z5846,Z739,Z739⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6688 u118 118),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u55 Z2795 55),(R (R Z7344 u75 75) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z5063⟩,⟨⟨Z1018,Z6066,Z1018,Z1018⟩,⟨Z2004,(R Z6858 u118 118),Z2004,Z2004⟩,⟨Z3049,(R (R Z7454 u77 77) u105 105),Z3049,Z3049⟩,Z5284⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5585,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1362,(R Z6326 u77 77),Z1362,Z1362⟩,⟨Z2319,(R Z7019 u105 105),Z2319,Z2319⟩,⟨Z3399,Z7604,Z3399,Z3399⟩⟩,⟨⟨(R u74 Z498 74),Z5765,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1580 32),(R Z6524 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2487 112),(R Z7147 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3876,(R Z7801 u105 105),Z3876,Z3876⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5865,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1865 u98 98),Z6728,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2892 u118 118),(R Z7371 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5132⟩,⟨⟨Z1095,Z6120,Z1095,Z1095⟩,⟨(R u112 Z2058 112),Z6892,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3093,(R (R Z7473 u77 77) u105 105),Z3093,Z3093⟩,Z5357⟩⟩,⟨⟨⟨Z289,Z5652,Z289,Z289⟩,⟨(R Z1411 u75 75),Z6366,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2362 48),(R Z7066 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3514,Z7630,Z3514,Z3514⟩⟩,⟨⟨(R u74 Z605 74),Z5794,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1645 96),Z6600,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,Z7171,Z2628,Z2628⟩,⟨Z4826,(R (R Z7826 u105 105) u118 118),Z4826,Z4826⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5958,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6774 u75 75) u118 118),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2987,(R (R Z7391 u75 75) u118 118),Z2987,Z2987⟩,Z5185⟩,⟨⟨(R u55 Z1166 55),Z6158,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2139,(R Z6929 u75 75),Z2139,Z2139⟩,⟨(R Z3152 u117 117),(R Z7496 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z5391⟩⟩,⟨⟨⟨Z320,Z5696,Z320,Z320⟩,⟨(R u96 Z1457 96),Z6400,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2407 48),(R Z7088 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3654,(R (R Z7712 u89 89) u105 105),Z3654,Z3654⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5816,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u34 Z1730 34),(R Z6642 u105 105),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨Z2673,(R Z7312 u75 75),Z2673,Z2673⟩,Z4926⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6010 u118 118),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1972 u98 98),Z6803,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7415 u77 77),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5252⟩,⟨⟨(R u32 Z1215 32),(R Z6262 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2208,Z6953,Z2208,Z2208⟩,⟨(R Z3208 u118 118),Z7537,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5463⟩⟩⟩,⟨⟨⟨⟨Z161,Z5541,Z161,Z161⟩,⟨Z1312,(R Z6300 u77 77),Z1312,Z1312⟩,⟨(R u112 Z2275 112),Z7003,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7581 u89 89) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z385,Z5742,Z385,Z385⟩,⟨(R u96 Z1549 96),Z6448,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2474 112),(R Z7125 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3828,(R Z7782 u118 118),Z3828,Z3828⟩⟩,⟨⟨Z743,Z5851,Z743,Z743⟩,⟨(R u34 Z1821 34),Z6710,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R (R Z7348 u75 75) u89 89) u118 118),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z5069⟩,⟨⟨Z1025,(R Z6076 u105 105),Z1025,Z1025⟩,⟨Z2018,(R (R Z6864 u105 105) u118 118),Z2018,Z2018⟩,⟨Z3054,(R Z7459 u77 77),Z3054,Z3054⟩,Z5294⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5613,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1372,(R (R Z6331 u77 77) u118 118),Z1372,Z1372⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7029 u118 118),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3436,Z7609,Z3436,Z3436⟩⟩,⟨⟨Z518,Z5775,Z518,Z518⟩,⟨(R u96 Z1600 96),(R Z6532 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7152 u105 105),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3881,Z7806,Z3881,Z3881⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5869,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z6735,Z1871,Z1871⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7376 u75 75),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z5141⟩,⟨⟨(R Z1116 u21 21),Z6134,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2067 112),(R Z6896 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3104,(R Z7478 u77 77),Z3104,Z3104⟩,Z5368⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5671,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1425 32),Z6372,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2376 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3564,(R (R Z7698 u89 89) u105 105),Z3564,Z3564⟩⟩,⟨⟨Z621,Z5801,Z621,Z621⟩,⟨(R u96 Z1650 96),Z6608,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2648,(R (R (R Z7296 u75 75) u77 77) u89 89),Z2648,Z2648⟩,Z4874⟩,⟨⟨Z941,Z5974,Z941,Z941⟩,⟨(R u34 Z1930 34),(R Z6785 u77 77),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2993,(R Z7398 u77 77),Z2993,Z2993⟩,Z5192⟩,⟨⟨(R u85 Z1175 85),Z6165,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2159 u10 10),(R Z6933 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3157 u117 117),(R Z7513 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z5400⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z5702,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨Z1485,Z6416,Z1485,Z1485⟩,⟨(R u112 Z2428 112),Z7093,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3708,(R (R Z7718 u89 89) u118 118),Z3708,Z3708⟩⟩,⟨⟨(R Z692 u10 10),Z5825,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),(R Z6652 u105 105),(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162)⟩,⟨Z2677,(R Z7317 u75 75),Z2677,Z2677⟩,Z4979⟩,⟨⟨Z996,Z6022,Z996,Z996⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6811 u105 105),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z3028,(R Z7420 u77 77),Z3028,Z3028⟩,Z5259⟩,⟨⟨(R u32 Z1221 32),(R (R Z6268 u75 75) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2236 u105 105),(R Z6964 u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u55 Z3225 55),(R Z7541 u118 118),(R u55 Z3225 55),(R u55 Z3225 55)⟩,Z5479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1238 96),(R Z6282 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2247 48),Z6970,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3258 u119 119),(R (R Z7547 u105 105) u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5712,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),(R Z6422 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2435 112),(R Z7100 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3735,(R (R Z7726 u89 89) u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u74 Z715 74),Z5833,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6670,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2749,(R Z7324 u75 75),Z2749,Z2749⟩,Z5028⟩,⟨⟨Z1008,(R Z6038 u75 75),Z1008,Z1008⟩,⟨(R u55 Z1989 55),(R (R Z6832 u89 89) u105 105),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3037,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3037,Z3037⟩,Z5265⟩⟩,⟨⟨⟨Z185,Z5560,Z185,Z185⟩,⟨(R u74 Z1347 74),(R Z6315 u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2306,Z7010,Z2306,Z2306⟩,⟨Z3337,(R Z7587 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5747,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1561 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2479 112),Z7139,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3859,(R Z7789 u118 118),Z3859,Z3859⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5858,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u34 Z1834 34),Z6718,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u55 Z2841 55),(R (R Z7363 u75 75) u105 105),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z5083⟩,⟨⟨Z1037,Z6094,Z1037,Z1037⟩,⟨(R u48 Z2038 48),Z6873,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R Z7465 u77 77),Z3077,Z3077⟩,Z5305⟩⟩,⟨⟨⟨Z251,Z5643,Z251,Z251⟩,⟨Z1385,(R Z6344 u77 77),Z1385,Z1385⟩,⟨(R u48 Z2349 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R Z7615 u105 105),Z3455,Z3455⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5784,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u96 Z1607 96),Z6580,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2603 113),(R Z7158 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z4763,Z7815,Z4763,Z4763⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5922,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R Z6764 u75 75) u77 77),(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨Z2965,(R (R Z7382 u75 75) u105 105),Z2965,Z2965⟩,Z5146⟩,⟨⟨(R u85 Z1126 85),(R Z6142 u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2084,(R Z6919 u75 75),Z2084,Z2084⟩,⟨Z3121,(R Z7487 u77 77),Z3121,Z3121⟩,Z5376⟩⟩,⟨⟨⟨Z304,Z5683,Z304,Z304⟩,⟨(R u96 Z1440 96),(R Z6382 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2389 112),(R (R Z7077 u77 77) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3614,(R Z7704 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z633,Z5809,Z633,Z633⟩,⟨(R u96 Z1655 96),Z6624,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2662,(R (R (R Z7302 u75 75) u77 77) u118 118),Z2662,Z2662⟩,Z4898⟩,⟨⟨Z967,Z5994,Z967,Z967⟩,⟨(R u34 Z1937 34),(R Z6791 u77 77),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2998,(R Z7405 u77 77),Z2998,Z2998⟩,Z5217⟩,⟨⟨(R u85 Z1188 85),(R Z6242 u75 75),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2193,(R Z6940 u77 77),Z2193,Z2193⟩,⟨Z3176,(R Z7520 u89 89),Z3176,Z3176⟩,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5506,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6288 u75 75),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2255 48),(R Z6986 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,(R Z7552 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z354,Z5724,Z354,Z354⟩,⟨(R u32 Z1531 32),(R Z6430 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2462 48),Z7105,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3759,(R Z7771 u118 118),Z3759,Z3759⟩⟩,⟨⟨Z736,Z5837,Z736,Z736⟩,⟨Z1808,(R Z6682 u118 118),Z1808,Z1808⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7329 u75 75),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5060⟩,⟨⟨Z1015,Z6048,Z1015,Z1015⟩,⟨(R u55 Z1994 55),(R Z6851 u118 118),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z3046,(R (R Z7442 u77 77) u89 89),Z3046,Z3046⟩,Z5271⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5576,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),(R Z6320 u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2313,Z7015,Z2313,Z2313⟩,⟨Z3394,(R Z7600 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5759,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u32 Z1576 32),(R (R Z6514 u89 89) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2483 112),Z7144,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3864,(R Z7797 u105 105),Z3864,Z3864⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5862,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1854,(R Z6724 u105 105),Z1854,Z1854⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7368 u75 75),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z5104⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6114,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R Z6886 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3082,(R (R (R Z7469 u77 77) u105 105) u118 118),Z3082,Z3082⟩,Z5310⟩⟩,⟨⟨⟨(R Z270 u134 134),Z5648,(R Z270 u134 134),(R Z270 u134 134)⟩,⟨(R Z1408 u89 89),Z6352,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2359 48),(R Z7062 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,Z7621,Z3467,Z3467⟩⟩,⟨⟨(R Z588 u10 10),Z5789,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1642 32),Z6594,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2616 113),(R Z7165 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4779,(R Z7820 u105 105),Z4779,Z4779⟩⟩,⟨⟨Z924,Z5946,Z924,Z924⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6771 u75 75),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2982,(R Z7387 u75 75),Z2982,Z2982⟩,Z5164⟩,⟨⟨Z1148,Z6148,Z1148,Z1148⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6925 u75 75) u105 105),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3134,Z7493,Z3134,Z3134⟩,Z5386⟩⟩,⟨⟨⟨Z314,Z5693,Z314,Z314⟩,⟨(R u96 Z1450 96),Z6394,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2404 48),(R Z7084 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3618,(R Z7709 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5813,(R (R Z640 u9 9) u141 141),(R (R Z640 u9 9) u141 141)⟩,⟨(R u34 Z1723 34),(R Z6632 u105 105),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2670,(R Z7307 u75 75),Z2670,Z2670⟩,Z4904⟩,⟨⟨(R Z984 u81 81),(R Z6004 u105 105),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1954,(R Z6799 u105 105),Z1954,Z1954⟩,⟨Z3009,(R Z7410 u77 77),Z3009,Z3009⟩,Z5242⟩,⟨⟨(R u32 Z1209 32),(R Z6258 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2203,Z6950,Z2203,Z2203⟩,⟨Z3184,Z7533,Z3184,Z3184⟩,Z5417⟩⟩⟩,⟨⟨⟨⟨Z158,Z5529,Z158,Z158⟩,⟨Z1307,(R Z6294 u77 77),Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R Z6991 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7564,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z378,Z5733,Z378,Z378⟩,⟨(R u32 Z1535 32),Z6442,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2471 48),(R (R Z7121 u89 89) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3763,(R (R Z7777 u105 105) u118 118),Z3763,Z3763⟩⟩,⟨⟨Z740,Z5847,Z740,Z740⟩,⟨(R (R Z1817 u67 67) u97 97),Z6702,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u55 Z2796 55),(R (R Z7345 u75 75) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z5066⟩,⟨⟨Z1019,Z6070,Z1019,Z1019⟩,⟨Z2007,Z6860,Z2007,Z2007⟩,⟨Z3050,(R Z7455 u77 77),Z3050,Z3050⟩,Z5286⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5586,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1363,(R Z6328 u77 77),Z1363,Z1363⟩,⟨Z2329,Z7024,Z2329,Z2329⟩,⟨Z3432,(R Z7605 u105 105),Z3432,Z3432⟩⟩,⟨⟨(R u74 Z501 74),Z5766,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1581 32),(R Z6526 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2506 113),Z7149,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3878,(R Z7802 u105 105),Z3878,Z3878⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5866,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1866 u98 98),Z6729,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2921 113),(R (R Z7372 u75 75) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5133⟩,⟨⟨Z1108,(R Z6126 u89 89),Z1108,Z1108⟩,⟨(R u112 Z2061 112),Z6893,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3094,(R (R Z7474 u77 77) u118 118),Z3094,Z3094⟩,Z5362⟩⟩,⟨⟨⟨Z293,Z5658,Z293,Z293⟩,⟨(R (R Z1412 u75 75) u89 89),Z6367,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2363 48),(R Z7067 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3515,Z7631,Z3515,Z3515⟩⟩,⟨⟨(R u74 Z606 74),Z5797,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1646 96),(R Z6602 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,Z7172,Z2645,Z2645⟩,⟨Z4848,(R Z7834 u118 118),Z4848,Z4848⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z5966 u75 75),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1924,(R Z6776 u75 75),Z1924,Z1924⟩,⟨Z2988,(R Z7395 u75 75),Z2988,Z2988⟩,Z5186⟩,⟨⟨(R u55 Z1167 55),Z6160,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u34 Z2141 34),(R Z6930 u75 75),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3153 u117 117),Z7498,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z5393⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u135 135),Z5697,(R (R Z322 u3 3) u135 135),(R (R Z322 u3 3) u135 135)⟩,⟨Z1466,(R Z6406 u89 89),Z1466,Z1466⟩,⟨(R u48 Z2408 48),Z7089,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3656,(R (R (R Z7713 u89 89) u105 105) u118 118),Z3656,Z3656⟩⟩,⟨⟨Z671,Z5820,Z671,Z671⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R Z6644 u105 105),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨Z2674,(R (R Z7313 u75 75) u105 105),Z2674,Z2674⟩,Z4927⟩,⟨⟨Z989,(R Z6012 u118 118),Z989,Z989⟩,⟨(R (R Z1973 u98 98) u118 118),Z6804,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7416 u77 77) u105 105),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5253⟩,⟨⟨(R u32 Z1216 32),(R Z6263 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2209,(R Z6960 u89 89),Z2209,Z2209⟩,⟨(R Z3210 u118 118),Z7538,(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5473⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u132 132),Z5551,(R (R Z163 u3 3) u132 132),(R (R Z163 u3 3) u132 132)⟩,⟨Z1316,(R (R Z6306 u77 77) u89 89),Z1316,Z1316⟩,⟨(R u112 Z2279 112),(R Z7004 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7582 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z392,Z5743,Z392,Z392⟩,⟨(R u96 Z1556 96),(R Z6498 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2475 112),(R Z7126 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3829,Z7784,Z3829,Z3829⟩⟩,⟨⟨Z748,Z5852,Z748,Z748⟩,⟨(R u34 Z1822 34),Z6712,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R Z7350 u75 75) u89 89),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z5070⟩,⟨⟨Z1029,Z6078,Z1029,Z1029⟩,⟨(R Z2024 u119 119),(R Z6866 u105 105),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3061,(R Z7460 u77 77),Z3061,Z3061⟩,Z5298⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5621,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,(R (R Z6332 u77 77) u118 118),Z1374,Z1374⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7030 u118 118),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3437,Z7610,Z3437,Z3437⟩⟩,⟨⟨Z519,Z5776,Z519,Z519⟩,⟨(R u96 Z1601 96),Z6570,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2550 113),(R (R Z7153 u105 105) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3885,Z7807,Z3885,Z3885⟩⟩,⟨⟨Z883,Z5870,Z883,Z883⟩,⟨Z1875,Z6739,Z1875,Z1875⟩,⟨Z2946,(R (R Z7377 u75 75) u105 105),Z2946,Z2946⟩,Z5142⟩,⟨⟨(R Z1120 u21 21),Z6135,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u112 Z2071 112),Z6898,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3105,(R (R Z7480 u77 77) u118 118),Z3105,Z3105⟩,Z5369⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5676,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),(R Z6374 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2378 112),(R Z7073 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,(R Z7699 u89 89),Z3566,Z3566⟩⟩,⟨⟨Z622,Z5803,Z622,Z622⟩,⟨(R u96 Z1651 96),(R Z6610 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7298 u75 75) u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4875⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5976,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1931 34),(R (R Z6786 u77 77) u105 105),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2994,(R (R Z7400 u77 77) u89 89),Z2994,Z2994⟩,Z5197⟩,⟨⟨(R u85 Z1177 85),Z6168,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u74 Z2178 74),(R (R Z6935 u77 77) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3158,(R Z7514 u89 89),Z3158,Z3158⟩,Z5404⟩⟩,⟨⟨⟨Z335,Z5703,Z335,Z335⟩,⟨(R Z1490 u21 21),Z6417,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2429 112),Z7094,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3710,(R Z7720 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R Z694 u10 10),Z5826,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1765,(R Z6656 u118 118),Z1765,Z1765⟩,⟨Z2678,(R Z7318 u75 75),Z2678,Z2678⟩,Z4992⟩,⟨⟨Z999,Z6024,Z999,Z999⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,⟨Z3029,(R Z7421 u77 77),Z3029,Z3029⟩,Z5261⟩,⟨⟨(R u96 Z1229 96),(R Z6270 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6965,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u55 Z3228 55),Z7543,(R u55 Z3228 55),(R u55 Z3228 55)⟩,Z5480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1241 96),(R Z6283 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z6983 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3260,(R Z7549 u105 105),Z3260,Z3260⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5713,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R Z6424 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2436 112),Z7101,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3739,(R Z7731 u89 89),Z3739,Z3739⟩⟩,⟨⟨(R u74 Z716 74),Z5834,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6672,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2750,(R (R Z7325 u75 75) u105 105),Z2750,Z2750⟩,Z5053⟩,⟨⟨Z1009,(R Z6042 u77 77),Z1009,Z1009⟩,⟨Z1990,(R Z6833 u89 89),Z1990,Z1990⟩,⟨Z3041,(R (R Z7438 u77 77) u89 89),Z3041,Z3041⟩,Z5266⟩⟩,⟨⟨⟨Z186,Z5569,Z186,Z186⟩,⟨Z1348,(R Z6317 u77 77),Z1348,Z1348⟩,⟨Z2307,(R Z7011 u118 118),Z2307,Z2307⟩,⟨Z3339,Z7597,Z3339,Z3339⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5749,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1573 32),(R (R Z6508 u89 89) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2480 112),(R Z7140 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3860,(R Z7790 u118 118),Z3860,Z3860⟩⟩,⟨⟨(R Z774 u77 77),Z5859,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1843,(R Z6720 u89 89),Z1843,Z1843⟩,⟨(R u55 Z2843 55),(R Z7364 u75 75),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z5087⟩,⟨⟨Z1040,Z6100,Z1040,Z1040⟩,⟨(R u48 Z2039 48),(R Z6875 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R Z7466 u77 77),Z3078,Z3078⟩,Z5306⟩⟩,⟨⟨⟨Z261,Z5644,Z261,Z261⟩,⟨Z1395,(R Z6346 u77 77),Z1395,Z1395⟩,⟨(R u48 Z2350 48),(R Z7059 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R Z7616 u105 105),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5785,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1628 32),(R Z6584 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4773,Z7816,Z4773,Z4773⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5930,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),(R Z6765 u75 75),(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7383 u75 75) u118 118),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5147⟩,⟨⟨(R u85 Z1127 85),(R Z6144 u105 105),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6921 u75 75) u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7488 u77 77),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5378⟩⟩,⟨⟨⟨Z308,Z5684,Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z6384 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2390 112),(R Z7079 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3615,(R (R Z7705 u89 89) u105 105),Z3615,Z3615⟩⟩,⟨⟨Z634,Z5810,Z634,Z634⟩,⟨(R u96 Z1656 96),Z6626,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2663,(R (R Z7304 u75 75) u77 77),Z2663,Z2663⟩,Z4900⟩,⟨⟨Z969,Z5996,Z969,Z969⟩,⟨(R u34 Z1941 34),Z6793,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2999,(R (R Z7406 u77 77) u118 118),Z2999,Z2999⟩,Z5221⟩,⟨⟨Z1191,(R Z6244 u75 75),Z1191,Z1191⟩,⟨Z2200,(R (R Z6941 u77 77) u118 118),Z2200,Z2200⟩,⟨Z3180,(R Z7521 u89 89),Z3180,Z3180⟩,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5507,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6289 u75 75),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2259 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7558 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z366,Z5726,Z366,Z366⟩,⟨(R u32 Z1532 32),(R Z6432 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2465 48),Z7106,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3760,Z7773,Z3760,Z3760⟩⟩,⟨⟨Z737,Z5843,Z737,Z737⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6684 u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7330 u75 75),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5061⟩,⟨⟨Z1016,Z6050,Z1016,Z1016⟩,⟨(R u55 Z1996 55),Z6855,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3047,(R (R Z7443 u77 77) u89 89),Z3047,Z3047⟩,Z5272⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5583,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1355 u89 89),(R (R Z6322 u77 77) u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2314,(R Z7016 u105 105),Z2314,Z2314⟩,⟨Z3395,Z7602,Z3395,Z3395⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5760,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u32 Z1578 32),(R (R Z6516 u89 89) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2484 112),(R Z7145 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3874,(R (R Z7798 u105 105) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5863,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1863,Z6725,Z1863,Z1863⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7369 u75 75),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z5122⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6116,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),Z6888,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3087,(R (R Z7471 u77 77) u105 105),Z3087,Z3087⟩,Z5312⟩⟩,⟨⟨⟨Z287,Z5649,Z287,Z287⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6358 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z7063 u75 75) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3510,(R Z7624 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z590,Z5792,Z590,Z590⟩,⟨(R u96 Z1643 96),Z6596,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),(R Z7166 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4780,(R Z7821 u105 105),Z4780,Z4780⟩⟩,⟨⟨Z927,Z5950,Z927,Z927⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6772 u75 75) u105 105),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2984,(R (R Z7389 u75 75) u118 118),Z2984,Z2984⟩,Z5183⟩,⟨⟨(R u55 Z1155 55),(R Z6150 u118 118),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2136,(R Z6926 u75 75),Z2136,Z2136⟩,⟨Z3141,(R Z7494 u105 105),Z3141,Z3141⟩,Z5388⟩⟩,⟨⟨⟨Z315,Z5694,Z315,Z315⟩,⟨(R u96 Z1451 96),Z6396,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2405 48),Z7086,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3619,(R Z7710 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z641 u9 9) u141 141),Z5814,(R (R Z641 u9 9) u141 141),(R (R Z641 u9 9) u141 141)⟩,⟨(R u34 Z1725 34),(R (R Z6634 u105 105) u118 118),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨Z2671,(R (R Z7309 u75 75) u89 89),Z2671,Z2671⟩,Z4910⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6006,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1959,Z6800,Z1959,Z1959⟩,⟨Z3018,(R (R Z7412 u77 77) u89 89),Z3018,Z3018⟩,Z5247⟩,⟨⟨(R u32 Z1210 32),(R Z6260 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2204,Z6951,Z2204,Z2204⟩,⟨Z3190,(R Z7534 u118 118),Z3190,Z3190⟩,Z5453⟩⟩⟩,⟨⟨⟨⟨Z159,Z5537,Z159,Z159⟩,⟨Z1309,(R Z6296 u77 77),Z1309,Z1309⟩,⟨(R u112 Z2273 112),Z7001,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7579 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z379,Z5738,Z379,Z379⟩,⟨(R u96 Z1546 96),Z6444,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2472 112),(R Z7122 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3764,(R Z7779 u105 105),Z3764,Z3764⟩⟩,⟨⟨Z741,Z5848,Z741,Z741⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,⟨(R u55 Z2797 55),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z5067⟩,⟨⟨Z1022,Z6072,Z1022,Z1022⟩,⟨Z2014,Z6862,Z2014,Z2014⟩,⟨Z3051,(R (R Z7456 u77 77) u118 118),Z3051,Z3051⟩,Z5288⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5597,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1370,(R (R Z6329 u77 77) u118 118),Z1370,Z1370⟩,⟨Z2335,Z7025,Z2335,Z2335⟩,⟨Z3433,Z7606,Z3433,Z3433⟩⟩,⟨⟨(R u74 Z504 74),Z5770,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1582 32),(R Z6528 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2508 113),Z7150,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3879,(R Z7803 u118 118),Z3879,Z3879⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5867,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1869,(R Z6733 u77 77),Z1869,Z1869⟩,⟨(R u113 Z2924 113),(R Z7374 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5137⟩,⟨⟨Z1113,(R Z6128 u89 89),Z1113,Z1113⟩,⟨(R u112 Z2064 112),(R Z6894 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,(R Z7476 u77 77),Z3101,Z3101⟩,Z5363⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5661,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z6368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2364 48),(R Z7068 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩,⟨⟨Z611,Z5798,Z611,Z611⟩,⟨(R u96 Z1647 96),(R Z6604 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,(R (R Z7293 u75 75) u77 77),Z2646,Z2646⟩,⟨Z4854,(R Z7835 u118 118),Z4854,Z4854⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z5968 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u34 Z1925 34),(R Z6777 u75 75),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2989,(R Z7396 u75 75),Z2989,Z2989⟩,Z5189⟩,⟨⟨(R u55 Z1168 55),Z6162,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2142,(R Z6931 u75 75),Z2142,Z2142⟩,⟨(R Z3155 u117 117),Z7499,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5394⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z5698,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨Z1472,(R Z6408 u89 89),Z1472,Z1472⟩,⟨(R u48 Z2409 48),(R Z7090 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3660,(R (R Z7715 u89 89) u105 105),Z3660,Z3660⟩⟩,⟨⟨Z679,Z5823,Z679,Z679⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),(R Z6646 u105 105),(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162)⟩,⟨Z2675,(R Z7314 u75 75),Z2675,Z2675⟩,Z4932⟩,⟨⟨Z992,Z6018,Z992,Z992⟩,⟨(R Z1974 u118 118),Z6809,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7417 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5257⟩,⟨⟨(R u32 Z1218 32),(R Z6264 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2214,Z6962,Z2214,Z2214⟩,⟨Z3211,(R Z7539 u105 105),Z3211,Z3211⟩,Z5476⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u132 132),Z5554,(R (R Z164 u3 3) u132 132),(R (R Z164 u3 3) u132 132)⟩,⟨Z1329,(R (R Z6308 u77 77) u89 89),Z1329,Z1329⟩,⟨(R u112 Z2286 112),Z7006,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,(R (R Z7583 u89 89) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z403,Z5744,Z403,Z403⟩,⟨(R u96 Z1557 96),(R Z6500 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2476 112),(R Z7127 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3830,Z7785,Z3830,Z3830⟩⟩,⟨⟨Z749,Z5855,Z749,Z749⟩,⟨Z1824,Z6713,Z1824,Z1824⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R Z7351 u75 75) u89 89),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z5071⟩,⟨⟨Z1031,Z6080,Z1031,Z1031⟩,⟨(R Z2027 u119 119),(R Z6867 u105 105),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3073,(R (R Z7461 u77 77) u105 105),Z3073,Z3073⟩,Z5302⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5624,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1375,(R Z6338 u77 77),Z1375,Z1375⟩,⟨(R Z2345 u77 77),(R (R Z7053 u75 75) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3439,Z7611,Z3439,Z3439⟩⟩,⟨⟨Z522,Z5778,Z522,Z522⟩,⟨(R u96 Z1602 96),Z6572,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2552 113),(R Z7155 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3886,(R Z7809 u118 118),Z3886,Z3886⟩⟩,⟨⟨Z894,Z5871,Z894,Z894⟩,⟨Z1880,(R Z6741 u105 105),Z1880,Z1880⟩,⟨Z2958,(R (R (R Z7378 u75 75) u105 105) u118 118),Z2958,Z2958⟩,Z5143⟩,⟨⟨Z1121,Z6136,Z1121,Z1121⟩,⟨(R u112 Z2073 112),Z6899,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R (R Z7481 u77 77) u118 118),Z3108,Z3108⟩,Z5370⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5677,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1430 32),(R Z6376 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2385 112),(R Z7074 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3569,(R (R Z7700 u89 89) u118 118),Z3569,Z3569⟩⟩,⟨⟨Z627,Z5805,Z627,Z627⟩,⟨(R u96 Z1652 96),(R Z6612 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7299 u75 75) u77 77),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4877⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5978,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1932,(R Z6787 u77 77),Z1932,Z1932⟩,⟨Z2995,(R Z7402 u77 77),Z2995,Z2995⟩,Z5198⟩,⟨⟨Z1180,(R (R Z6234 u75 75) u77 77),Z1180,Z1180⟩,⟨(R (R Z2183 u98 98) u105 105),(R Z6937 u77 77),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3163,(R (R Z7515 u89 89) u105 105),Z3163,Z3163⟩,Z5405⟩⟩,⟨⟨⟨Z336,Z5704,Z336,Z336⟩,⟨(R u85 Z1501 85),Z6418,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2430 112),(R Z7096 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3716,(R Z7722 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z695,Z5827,Z695,Z695⟩,⟨Z1770,Z6662,Z1770,Z1770⟩,⟨Z2679,(R Z7319 u75 75),Z2679,Z2679⟩,Z5001⟩,⟨⟨Z1002,Z6026,Z1002,Z1002⟩,⟨(R u55 Z1980 55),Z6816,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z3031,(R Z7422 u77 77),Z3031,Z3031⟩,Z5262⟩,⟨⟨(R u96 Z1232 96),(R Z6272 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6966 u118 118),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R u55 Z3229 55),Z7544,(R u55 Z3229 55),(R u55 Z3229 55)⟩,Z5482⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31718 ok31718)
