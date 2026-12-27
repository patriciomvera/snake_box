import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s23874 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 6862891436130552741904) (lf 286731) (lf 286731)) (node (lf 1396180759832100919) (lf 9150666041026793046100) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 138003676356819) (lf 1125977980356378638) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 7674638256168252850316) (lf 8043591149838238384156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 1157522971104264218) (lf 12685107357) (lf 12685107357)) (node (lf 2105553) (lf 9076843009546522525732) (lf 2105553) (lf 2105553)) (lf 3440955)) (node (node (lf 1318945) (lf 7896134297435675148328) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 141300801060938) (lf 7047028807) (lf 7047028807)) (lf 62129856913457) (lf 3482023)) (node (node (lf 61027123585039) (lf 8855337977568157040698) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948497) (lf 7748542315054057996300) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216) (lf 963857187447529502))) (node (node (node (lf 5033271307) (lf 8855220860888101011472) (lf 5033271307) (lf 5033271307)) (node (lf 3825655833) (lf 88521021857818) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 9002812833374113513498) (lf 6241869853) (lf 6241869853)) (lf 3326217)) (node (node (lf 14429905049) (lf 9372080982320913285148) (lf 14429905049) (lf 14429905049)) (node (lf 12819325111) (lf 1157562553523453978) (lf 12819325111) (lf 12819325111)) (node (lf 15638257863) (lf 909824988646293554) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 1315079681447600162) (lf 8043618180232095678508) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1486237360156401674) (lf 137449758998638) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9224480056519836713138) (lf 3244411)) (node (node (lf 7583703081) (lf 9371927876426256826426) (lf 7583703081) (lf 7583703081)) (node (lf 7852433491) (lf 9224470992137856385036) (lf 7852433491) (lf 7852433491)) (lf 1702429936701104186) (lf 1144013269854748707))) (node (node (node (lf 112709673787525) (lf 9372080975723843518480) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 1044923633632083980) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 945840591525789722) (lf 6376087583) (lf 6376087583)) (lf 3391773)) (node (node (lf 50031738724379) (lf 8043681222930297585694) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 1157562554194542628) (lf 2105535) (lf 2105535)) (node (lf 128108474212521) (lf 1126010965705211978) (lf 128108474212521) (lf 128108474212521)) (lf 3277139)) (node (node (lf 15503646895) (lf 7600959373956556062766) (lf 15503646895) (lf 15503646895)) (node (lf 990906280989769868) (lf 9224011624975863758860) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104664461493) (lf 112163272884259)) (node (node (lf 1378131176279400482) (lf 9372026963314640552008) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 135804653068487) (lf 9076536752677232869390) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672658288700) (lf 954875276826345507))) (node (node (node (lf 43433863667727) (lf 6715326497336932417564) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550824091) (lf 1157536164438687758) (lf 12550824091) (lf 12550824091)) (node (lf 761945) (lf 7453376408669798318116) (lf 761945) (lf 761945)) (lf 3457327)) (node (node (lf 10537361549) (lf 9150368779262130241576) (lf 10537361549) (lf 10537361549)) (node (lf 178126521466952) (lf 909835987185123398) (lf 178126521466952) (lf 178126521466952)) (lf 200119438671916) (lf 3178857)) (node (node (lf 12550791341) (lf 9150512901047276126260) (lf 12550791341) (lf 12550791341)) (node (lf 8191291231262545068174) (lf 9076536751577721241612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672183) (lf 1143993478645309456)) (node (node (lf 11363716799950966136868) (lf 9298276018015710412876) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 9224263827654508593166) (lf 16711885013) (lf 16711885013)) (lf 1153061709118619838) (lf 981902372551442467)))) (node (node (node (node (lf 1155205) (lf 8043483056850111528976) (lf 1155205) (lf 1155205)) (node (lf 16577405111) (lf 9298140915524447191126) (lf 16577405111) (lf 16577405111)) (node (lf 120410684874907) (lf 7305649328194964455450) (lf 120410684874907) (lf 120410684874907)) (lf 3285391)) (node (node (lf 12147990681) (lf 8043618171436002656284) (lf 12147990681) (lf 12147990681)) (node (lf 16980091061) (lf 1157536165243994138) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 9076897052742051069988) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 270353) (lf 9371873823335123632168) (lf 270353) (lf 270353)) (node (lf 128107132035271) (lf 1157552661676752978) (lf 128107132035271) (lf 128107132035271)) (lf 140753663295664) (lf 3309941)) (node (node (lf 11879702671) (lf 7896134307331279798330) (lf 11879702671) (lf 11879702671)) (node (lf 185823237144659) (lf 9076707888363561631756) (lf 185823237144659) (lf 185823237144659)) (lf 136905641238745) (lf 918826688060915747))) (node (node (node (lf 1155085) (lf 7379535378184181071888) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 1157509776025010188) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 8560181047596826542106) (lf 8389369885) (lf 8389369885)) (lf 3211535)) (node (node (lf 117659959279768) (lf 7895990176750040891422) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292335) (lf 1157522971775352868) (lf 12819292335) (lf 12819292335)) (node (lf 1892551) (lf 8560235103986494619698) (lf 1892551) (lf 1892551)) (lf 3293511)) (node (node (lf 99517145063557) (lf 9371864818334892130348) (lf 99517145063557) (lf 99517145063557)) (node (lf 113263389532354) (lf 1126035157578367094) (lf 113263389532354) (lf 113263389532354)) (lf 66528305913909) (lf 3416479)) (node (node (lf 11879702697) (lf 9298077857433082495048) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 7748326143371455447054) (lf 1761367) (lf 1761367)) (lf 140204578660539) (lf 1080963973643681827))) (node (node (node (lf 774704907479523460) (lf 8043483061248158040088) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11584834534455804051482) (lf 1157560353560641548) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8523603999) (lf 9003056027753991962650) (lf 8523603999) (lf 8523603999)) (lf 3359007)) (node (node (lf 120409073885339) (lf 9371873817837565493278) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105533) (lf 1157536166854606898) (lf 2105533) (lf 2105533)) (lf 136904835670185) (lf 3375457)) (node (node (lf 15436529832) (lf 9298077843139431333934) (lf 15436529832) (lf 15436529832)) (node (lf 61028331806795) (lf 7748326142271943819276) (lf 61028331806795) (lf 61028331806795)) (lf 9150688575524852891828) (lf 711647908310794256)) (node (node (lf 133603213631667) (lf 8855365009061525962828) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401685) (lf 7748434229762512535566) (lf 5973401685) (lf 5973401685)) (lf 1153060609204125884) (lf 1135019264605519907))) (node (node (node (lf 9961593105864873598986) (lf 7895918118056491204636) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548349) (lf 1157552657113350158) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 9002902910864219226148) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 14832607389) (lf 7379535391378320605224) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 1044943976006484038) (lf 1630279) (lf 1630279)) (lf 69826572574767) (lf 3178861)) (node (node (lf 1523886) (lf 9298239976024551850036) (lf 1523886) (lf 1523886)) (node (lf 999912930287337614) (lf 7748434228663000907788) (lf 999912930287337614) (lf 999912930287337614)) (lf 140204310323415) (lf 1080947480969109528)) (node (node (lf 103915996995749) (lf 8855401038958056620110) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 9002920913168100835342) (lf 1794139) (lf 1794139)) (lf 2105473) (lf 1080983770423492698)))) (node (node (node (node (lf 4899151889) (lf 7600770206279531741200) (lf 4899151889) (lf 4899151889)) (node (lf 1499315) (lf 9372062999808240975958) (lf 1499315) (lf 1499315)) (node (lf 8191345281055680184474) (lf 738675008666370074) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3350935)) (node (node (lf 14295670917) (lf 9371783744745506291740) (lf 14295670917) (lf 14295670917)) (node (lf 4228341815) (lf 1157552657918656538) (lf 4228341815) (lf 4228341815)) (node (lf 1892547) (lf 7748524321546269409330) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 1319057) (lf 9371909852132142661672) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 1157562557281550418) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16443662547) (lf 3375481)) (node (node (lf 12819226767) (lf 9371873833230728282170) (lf 12819226767) (lf 12819226767)) (node (lf 133605361377491) (lf 9076743917160580661260) (lf 133605361377491) (lf 133605361377491)) (lf 9445854497302006923448) (lf 918828887084204067))) (node (node (node (lf 24740957921293) (lf 7527172381168909221904) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 1157522970164740108) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 9224263834251578359834) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 1261056277933719577) (lf 8043591150937750011934) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325167) (lf 945846092506480676) (lf 17114325167) (lf 17114325167)) (node (lf 62129453998121) (lf 7748542346939895201862) (lf 62129453998121) (lf 62129453998121)) (lf 3244363)) (node (node (lf 125906229436549) (lf 8855419034664868462636) (lf 125906229436549) (lf 125906229436549)) (node (lf 630859) (lf 6567680478356856487948) (lf 630859) (lf 630859)) (lf 1675405039931916340) (lf 3359103)) (node (node (lf 11879686289) (lf 9298086864632337252424) (lf 11879686289) (lf 11879686289)) (node (lf 14564384979) (lf 9076491716680959082510) (lf 14564384979) (lf 14564384979)) (lf 1144052860663316666) (lf 963872580610506787))) (node (node (node (lf 918828892453707908) (lf 8043618169236979400728) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685107379) (lf 738678859104550926) (lf 12685107379) (lf 12685107379)) (node (lf 14967070879) (lf 7305712384087305895972) (lf 14967070879) (lf 14967070879)) (lf 3178789)) (node (node (lf 981886983952629915) (lf 8855419026968287068190) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450145) (lf 97867340300338) (lf 1450145) (lf 1450145)) (lf 9150634525732254580904) (lf 3514795)) (node (node (lf 7046766629) (lf 9150512897748741242926) (lf 7046766629) (lf 7046766629)) (node (lf 61028197523471) (lf 9224065668171392303116) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511255) (lf 819734300642795536)) (node (node (lf 133053390684339) (lf 8855401037858544992332) (lf 133053390684339) (lf 133053390684339)) (node (lf 5973385241) (lf 9076599803072016171022) (lf 5973385241) (lf 5973385241)) (lf 69827243663455) (lf 981897974504865827))) (node (node (node (lf 113260302041231) (lf 9297870667660967264284) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107771) (lf 1107963581577830414) (lf 8389107771) (lf 8389107771)) (node (lf 1826977) (lf 8560199067492894195748) (lf 1826977) (lf 1826977)) (lf 3391797)) (node (node (lf 52231030431771) (lf 9150422822457658785832) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167328839) (lf 1157559257941311558) (lf 179226167328839) (lf 179226167328839)) (lf 1648386740367253550) (lf 3342701)) (node (node (lf 3020201997) (lf 9371864823832450269238) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 9224173754562449391628) (lf 7583965201) (lf 7583965201)) (lf 9372063017957968363702) (lf 918820090991108124)) (node (node (lf 134702322573477) (lf 8855419053356566134862) (lf 134702322573477) (lf 134702322573477)) (node (lf 67626072629275) (lf 945833994456023054) (lf 67626072629275) (lf 67626072629275)) (lf 1056881) (lf 1144034165206794330)))) (node (node (node (node (lf 145140367032336) (lf 7379454313390888255504) (lf 145140367032336) (lf 145140367032336)) (node (lf 16577454263) (lf 9372081016405773746266) (lf 16577454263) (lf 16577454263)) (node (lf 9224371956382669815962) (lf 7305712378589747757082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567)) (node (node (lf 116560313385092) (lf 8855419025868775440412) (lf 116560313385092) (lf 116560313385092)) (node (lf 4228309023) (lf 1157559254988521498) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 9076689894855773044786) (lf 15638241445) (lf 15638241445)) (lf 3227973)) (node (node (lf 29140078370853) (lf 9298275998224501112872) (lf 29140078370853) (lf 29140078370853)) (node (lf 50032947060747) (lf 1126027460996972648) (lf 50032947060747) (lf 50032947060747)) (lf 16577880243) (lf 3539321)) (node (node (lf 3288703017) (lf 9371909862027747311674) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954113218) (lf 9224416948942327840780) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 69827377979451) (lf 981880382318559267))) (node (node (node (lf 9887797121270329483274) (lf 7896134284241535614992) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16711622837) (lf 909815644810723340) (lf 16711622837) (lf 16711622837)) (node (lf 16980353181) (lf 9002920919765170602010) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 32437673631771) (lf 8855274911780210950174) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 1098968479837356068) (lf 1564861) (lf 1564861)) (node (lf 1621357445551554600) (lf 945864780781600838) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490127)) (node (node (lf 1026919682631049348) (lf 9372080991117006307372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6241755149) (lf 8559928838321111941132) (lf 6241755149) (lf 6241755149)) (lf 139104933028021) (lf 3506559)) (node (node (lf 16174686353) (lf 9150548940839411433544) (lf 16174686353) (lf 16174686353)) (node (lf 14967038163) (lf 7748371179367729233934) (lf 14967038163) (lf 14967038163)) (lf 8389615733) (lf 918844280247222307))) (node (node (node (lf 43431850270731) (lf 9372026936926361485336) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819325107) (lf 891801246435426318) (lf 12819325107) (lf 12819325107)) (node (lf 17114587343) (lf 801730901007810596) (lf 17114587343) (lf 17114587343)) (lf 3457321)) (node (node (lf 10478020867438799962124) (lf 9298239963929923944478) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630403) (lf 1107983375673507890) (lf 1630403) (lf 1630403)) (lf 8389533741) (lf 3228003)) (node (node (lf 15637749925) (lf 9150666020136072118318) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 7748371178268217606156) (lf 122609439695047) (lf 122609439695047)) (lf 1684412239320891446) (lf 963849490866135056)) (node (node (lf 33538661834789) (lf 9371927886321861476428) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384969) (lf 8560181040999756775438) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186634747966) (lf 1135020368882270286))) (node (node (node (lf 1187857) (lf 8043537106642709839900) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 1157562552718147598) (lf 8389107757) (lf 8389107757)) (node (lf 1810593) (lf 9224281854147646013476) (lf 1810593) (lf 1810593)) (lf 3424567)) (node (node (lf 12819095707) (lf 9371846801737359360040) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278210) (lf 1157562556476244038) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7584211049) (lf 3260783)) (node (node (lf 11611185293) (lf 9298239977124063477814) (lf 11611185293) (lf 11611185293)) (node (lf 14027448465) (lf 891789699415851020) (lf 14027448465) (lf 14027448465)) (lf 9372058511608756486326) (lf 1134992876326117404)) (node (node (lf 16443154597) (lf 9150666037728258162766) (lf 16443154597) (lf 16443154597)) (node (lf 138003542139083) (lf 9003056021156922195982) (lf 138003542139083) (lf 138003542139083)) (lf 2105585) (lf 1144046259834699888))))) (node (node (node (node (node (lf 17314365450) (lf 7379400270195359711248) (lf 17314365450) (lf 17314365450)) (node (lf 12416639155) (lf 9298239993616737894484) (lf 12416639155) (lf 12416639155)) (node (lf 122610245066907) (lf 9076897040647423164430) (lf 122610245066907) (lf 122610245066907)) (lf 3227907)) (node (node (lf 936845490254913678) (lf 6863008536317934354460) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091067) (lf 891801247240732698) (lf 16980091067) (lf 16980091067)) (node (lf 1712289) (lf 1098968476817408036) (lf 1712289) (lf 1712289)) (lf 3506491)) (node (node (lf 270367) (lf 8855364989270316662824) (lf 270367) (lf 270367)) (node (lf 598087) (lf 1157559258209747018) (lf 598087) (lf 598087)) (lf 111225898279995991730552880) (lf 3506545)) (node (node (lf 1360121175547961358) (lf 9150485882748046737466) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1728595) (lf 8560199054298754662412) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848) (lf 981871586225446942))) (node (node (node (lf 1812062219) (lf 9371729694952907980816) (lf 1812062219) (lf 1812062219)) (node (lf 3825639449) (lf 141303619682337) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 9076599809669085937690) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 14429905055) (lf 7379454321087469649950) (lf 14429905055) (lf 14429905055)) (node (lf 12819325103) (lf 801730896981164065) (lf 12819325103) (lf 12819325103)) (node (lf 1908967) (lf 9002920932959310135346) (lf 1908967) (lf 1908967)) (lf 3211591)) (node (node (lf 99517413531813) (lf 7600977387255553949740) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290619402) (lf 141304022384750) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2007157) (lf 3277179)) (node (node (lf 7583703057) (lf 9150666026733141884986) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 6051225688587089690638) (lf 14564368595) (lf 14564368595)) (lf 1702428837122097210) (lf 927841584031383587))) (node (node (node (lf 112711552868493) (lf 5829873772398985314328) (lf 112711552868493) (lf 112711552868493)) (node (lf 67624059232307) (lf 1157552656979132428) (lf 67624059232307) (lf 67624059232307)) (node (lf 8523604055) (lf 9076743924857162055706) (lf 8523604055) (lf 8523604055)) (lf 3440925)) (node (node (lf 50031738740763) (lf 9150485867354883948574) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 891810593559330866) (lf 1548473) (lf 1548473)) (node (lf 136905372803273) (lf 1126034055449444462) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 12215238824) (lf 8855337970971087274030) (lf 12215238824) (lf 12215238824)) (node (lf 990906280989769868) (lf 6051225687487578062860) (lf 990906280989769868) (lf 990906280989769868)) (lf 9298276040563618513108) (lf 113262784528419)) (node (node (lf 1378133375302656034) (lf 9372062992111659581512) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14967038151) (lf 9224110705267177717774) (lf 14967038151) (lf 14967038151)) (lf 139105067245757) (lf 981896874993221667))) (node (node (node (lf 9961448981879765196810) (lf 6862900449926877265948) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16845856947) (lf 945844441963970574) (lf 16845856947) (lf 16845856947)) (node (lf 1056857) (lf 7748524313849688014884) (lf 1056857) (lf 1056857)) (lf 3506479)) (node (node (lf 12684861595) (lf 7379517376979811090472) (lf 12684861595) (lf 12684861595)) (node (lf 21743894600) (lf 1157536168196784198) (lf 21743894600) (lf 21743894600)) (lf 200118633070636) (lf 3211625)) (node (node (lf 12483674284) (lf 9298086853637220974644) (lf 12483674284) (lf 12483674284)) (node (lf 936862535504150670) (lf 9224110704167666089996) (lf 936862535504150670) (lf 936862535504150670)) (lf 136905775308983) (lf 837753097467224088)) (node (node (lf 101716973740197) (lf 9372062994310682837068) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885001) (lf 7748542316153569624078) (lf 16711885001) (lf 16711885001)) (lf 9445881521099733975230) (lf 1080981565829988387)))) (node (node (node (node (lf 11074117765) (lf 9371648630159615164432) (lf 11074117765) (lf 11074117765)) (node (lf 16577405111) (lf 9371927891819419615318) (lf 16577405111) (lf 16577405111)) (node (lf 138003407855771) (lf 7453223280784909303834) (lf 138003407855771) (lf 138003407855771)) (lf 3293443)) (node (node (lf 12147957893) (lf 8855274910680699322396) (lf 12147957893) (lf 12147957893)) (node (lf 12684992669) (lf 945844442769276954) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 9224471005331995918372) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 1319071) (lf 9298113868637915480104) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 141301337931858) (lf 128107668906183) (lf 128107668906183)) (lf 1153054011328954544) (lf 3211639)) (node (node (lf 11879702671) (lf 8043708259921224646714) (lf 11879702671) (lf 11879702671)) (node (lf 185823505580115) (lf 9224281840953506480140) (lf 185823505580115) (lf 185823505580115)) (lf 136905641238713) (lf 927833887449874467))) (node (node (node (lf 15944059559947) (lf 7527109330774125920272) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120639513) (lf 738678858970333196) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 891797395997245466) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 14362787992) (lf 8043564129339985739806) (lf 14362787992) (lf 14362787992)) (node (lf 12819292319) (lf 1157533966891794468) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 945853785665323058) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 125905424130181) (lf 7896134299634698403884) (lf 125905424130181) (lf 125905424130181)) (node (lf 119860459299010) (lf 1157562559697469558) (lf 119860459299010) (lf 119860459299010)) (lf 68727329169461) (lf 3473789)) (node (node (lf 11879702673) (lf 9371864833728054919240) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907539) (lf 8559982882616152113166) (lf 65427317907539) (lf 65427317907539)) (lf 138005018534075) (lf 1144014369366392867))) (node (node (node (lf 918820095555379332) (lf 6862900447727854010392) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11585104751533025091634) (lf 1157562552583929868) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070935) (lf 9076843004048964386842) (lf 14967070935) (lf 14967070935)) (lf 3408159)) (node (node (lf 120409073901723) (lf 8043735266125826129950) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 945853789087875122) (lf 1515697) (lf 1515697)) (lf 9150666052579048063176) (lf 3408225)) (node (node (lf 15436529838) (lf 7896134300734210031662) (lf 15436529838) (lf 15436529838)) (node (lf 61028197556295) (lf 693631315811188748) (lf 61028197556295) (lf 61028197556295)) (lf 9298262528114529304756) (lf 774698303698001936)) (node (node (lf 102266796671155) (lf 9150512914241415659596) (lf 102266796671155) (lf 102266796671155)) (node (lf 8120901719) (lf 8560090969007209201678) (lf 8120901719) (lf 8120901719)) (lf 2089087) (lf 1144026463994478627))) (node (node (node (lf 113811198713999) (lf 8043492070646436053020) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 88520216395790) (lf 4094124085) (lf 4094124085)) (node (lf 1827033) (lf 9076689887159191650340) (lf 1827033) (lf 1827033)) (lf 3277107)) (node (node (lf 8117414157133615939724) (lf 7600896320263237877800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762757857351) (lf 1157552660871446598) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 62129856700463) (lf 3195245)) (node (node (lf 1417261) (lf 8043618185729653817398) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 8560090967907697573900) (lf 7583965263) (lf 7583965263)) (lf 140204310323383) (lf 878288799225069596)) (node (node (lf 12685058227) (lf 9150548944137946316878) (lf 12685058227) (lf 12685058227)) (node (lf 67626072694859) (lf 9076707889463073259534) (lf 67626072694859) (lf 67626072694859)) (lf 1056895) (lf 1117012562409111587)))) (node (node (node (node (lf 4899282961) (lf 7895918111459421437968) (lf 4899282961) (lf 4899282961)) (node (lf 16577388723) (lf 9150666044325327929434) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956933029675162) (lf 9002749782979330211866) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3416479)) (node (node (lf 98966516727940) (lf 7527172387765978988572) (lf 98966516727940) (lf 98966516727940)) (node (lf 4228341807) (lf 88521021702170) (lf 4228341807) (lf 4228341807)) (node (lf 1990851) (lf 8560181060790966075442) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 303139) (lf 8855419032465845207080) (lf 303139) (lf 303139)) (node (lf 127557846040777) (lf 141302814326888) (lf 127557846040777) (lf 127557846040777)) (lf 16443662515) (lf 3408249)) (node (node (lf 1450033) (lf 8043735281518988918842) (lf 1450033) (lf 1450033)) (node (lf 981902380739748034) (lf 9224317869750525509644) (lf 981902380739748034) (lf 981902380739748034)) (lf 9445854496202495295672) (lf 927836086473162787))) (node (node (node (lf 42333143965709) (lf 7822320286348798918672) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 891801246301208588) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 7748542322750639390746) (lf 16980353237) (lf 16980353237)) (lf 3490065)) (node (node (lf 1515673) (lf 7379517371482252951582) (lf 1515673) (lf 1515673)) (node (lf 17114325151) (lf 1157540563961659428) (lf 17114325151) (lf 17114325151)) (node (lf 66527500509225) (lf 8560199086184591867974) (lf 66527500509225) (lf 66527500509225)) (lf 3260747)) (node (node (lf 810742502202318980) (lf 9298140892434703007788) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5167996941) (lf 7305550241306580729868) (lf 5167996941) (lf 5167996941)) (lf 1675407238955171892) (lf 3383707)) (node (node (lf 16174686381) (lf 9371873840927309676616) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 6567779558648170446862) (lf 135804250415303) (lf 135804250415303)) (lf 1135045111048782010) (lf 981886979388424227))) (node (node (node (lf 1171471) (lf 8043681219631762702360) (lf 1171471) (lf 1171471)) (node (lf 12685107355) (lf 801729253887852558) (lf 12685107355) (lf 12685107355)) (node (lf 14967038159) (lf 7453286336677250744356) (lf 14967038159) (lf 14967038159)) (lf 3195173)) (node (node (lf 119859250954395) (lf 9150566932148176764958) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105521) (lf 141299190448178) (lf 2105521) (lf 2105521)) (lf 9150666052579047833768) (lf 3539297)) (node (node (lf 10920940896786848227364) (lf 9298086850338686091310) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 100949364644900102929432590) (lf 6567779557548658819084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827109511223) (lf 837748699420712976)) (node (node (lf 133053390700723) (lf 9298122895628379537484) (lf 133053390700723) (lf 133053390700723)) (node (lf 5973286937) (lf 9224173755661961019406) (lf 5973286937) (lf 5973286937)) (lf 69827243663423) (lf 981897981551394894))) (node (node (node (lf 113261375783055) (lf 9371657643955939688476) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074925) (lf 1107974028549603342) (lf 4094074925) (lf 4094074925)) (node (lf 1810649) (lf 909817292064899108) (lf 1810649) (lf 1810649)) (lf 3506485)) (node (node (lf 10551960982613844549658) (lf 7600959370658021179432) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 118211393167559) (lf 1107994370789785670) (lf 118211393167559) (lf 118211393167559)) (lf 1648379043718479918) (lf 3162479)) (node (node (lf 11879686309) (lf 7896134305132256542774) (lf 11879686309) (lf 11879686309)) (node (lf 14027448525) (lf 7453376395475658784780) (lf 14027448525) (lf 14027448525)) (lf 9372063017957968232630) (lf 963856087935901724)) (node (node (lf 16443154611) (lf 9150566958536455831630) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439179) (lf 9076743918260092289038) (lf 121510733439179) (lf 121510733439179)) (lf 2105599) (lf 1117024657037197347)))) (node (node (node (node (lf 145140367032344) (lf 7379472327789397770256) (lf 145140367032344) (lf 145140367032344)) (node (lf 2023607) (lf 9298276037806919712880) (lf 2023607) (lf 2023607)) (node (lf 6241869909) (lf 7453286331179692605466) (lf 6241869909) (lf 6241869909)) (lf 3178761)) (node (node (lf 116560313417860) (lf 9150566931048665137180) (lf 116560313417860) (lf 116560313417860)) (node (lf 4228243487) (lf 1107974029354909722) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 9224263847445717893170) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 10773132750418941878306) (lf 9372062974519473537064) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1486237360290627659) (lf 1157562558757945448) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16846315731) (lf 3187075)) (node (node (lf 3288702993) (lf 8855419042361449857082) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 1098955282677874700) (lf 1744981) (lf 1744981)) (lf 68727731871803) (lf 1080959575597105187))) (node (node (node (lf 9887797121271134789642) (lf 8043708236831480463376) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416524441) (lf 1157536164304470028) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 9076707896060143026202) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 50029859676187) (lf 9150422816960100646942) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1157559255659610148) (lf 1564857) (lf 1564857)) (node (lf 1621361843598065704) (lf 945866979804856394) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162451)) (node (node (lf 12282355881) (lf 8043618181331607306286) (lf 12282355881) (lf 12282355881)) (node (lf 630797) (lf 639588120282644492) (lf 630797) (lf 630797)) (lf 136905641205973) (lf 3539327)) (node (node (lf 1466419) (lf 8855419050058031251528) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 8560027918612425900046) (lf 135804116164807) (lf 135804116164807)) (lf 8389615677) (lf 1080973869248479267))) (node (node (node (lf 25840603766799) (lf 9372080980121890029592) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325083) (lf 891790800202547214) (lf 12819325083) (lf 12819325083)) (node (lf 14966972575) (lf 9002812838871671652388) (lf 14966972575) (lf 14966972575)) (lf 3359023)) (node (node (lf 10478164998020239958042) (lf 9372080983420424912926) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 1157560356110778418) (lf 1663171) (lf 1663171)) (lf 7583932461) (lf 3260771)) (node (node (lf 15637815465) (lf 8043618184630142189620) (lf 15637815465) (lf 15637815465)) (node (lf 113813078204559) (lf 8560027917512914272268) (lf 113813078204559) (lf 113813078204559)) (lf 1684415537855774774) (lf 981863889644052496)) (node (node (lf 64324987412517) (lf 9150666036628746534988) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 891790798927478798) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634616894) (lf 1144027563506122787))) (node (node (node (lf 1140973581) (lf 8043555121041219354652) (lf 1140973581) (lf 1140973581)) (node (lf 8389107741) (lf 738678859909857306) (lf 8389107741) (lf 8389107741)) (node (lf 1777873) (lf 945846089083928612) (lf 1777873) (lf 1777873)) (lf 3473719)) (node (node (lf 14966579355) (lf 8855355982071061905448) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575462789314) (lf 1157540566511796298) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7584211025) (lf 3285391)) (node (node (lf 12684992653) (lf 9372026953419035902006) (lf 12684992653) (lf 12684992653)) (node (lf 14027432137) (lf 9002902897670079692812) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 1144000075715076124)) (node (node (lf 9002857885867424759972) (lf 9298239990318203011150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 9076842997451894620174) (lf 121510733373595) (lf 121510733373595)) (lf 3162371) (lf 1135043453861691427))))) (node (node (node (node (node (lf 1597573) (lf 7526974222785304559632) (lf 1597573) (lf 1597573)) (node (lf 12416639155) (lf 9298276022413756923988) (lf 12416639155) (lf 12416639155)) (node (lf 138003676356811) (lf 9224470993237368012814) (lf 138003676356811) (lf 138003676356811)) (lf 3252619)) (node (node (lf 936845490254913676) (lf 7379535384781250838556) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685058221) (lf 1157533966220705818) (lf 12685058221) (lf 12685058221)) (node (lf 9445732885817342951584) (lf 1107975676206366756) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3350935)) (node (node (lf 270365) (lf 9150512894450206359592) (lf 270365) (lf 270365)) (node (lf 7047028807) (lf 1157560357721391178) (lf 7047028807) (lf 7047028807)) (lf 140753663492304) (lf 3539313)) (node (node (lf 1360147564766560303) (lf 8043699252721969889338) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 50033618231379) (lf 909804097925365772) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955257345633878072) (lf 1144001175226703902))) (node (node (node (lf 5033287691) (lf 7379508356586416799760) (lf 5033287691) (lf 5033287691)) (node (lf 8120639541) (lf 725157614727577612) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 7453376403172240179226) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 12215107736) (lf 8043537107742221467678) (lf 12215107736) (lf 12215107736)) (node (lf 12819325087) (lf 801730904430362660) (lf 12819325087) (lf 12819325087)) (node (lf 16577781959) (lf 9076707909254282559538) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 95119098552453) (lf 8043699245025388494892) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410416455883) (lf 1157560360539963508) (lf 120410416455883) (lf 120410416455883)) (lf 68727597867093) (lf 3309947)) (node (node (lf 91882494582086001678942224) (lf 9372080998813587701818) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443416787) (lf 6567734522651896659982) (lf 16443416787) (lf 16443416787)) (lf 1702429936633724986) (lf 963870381587218467))) (node (node (node (lf 112711552835717) (lf 6862891440528599253016) (lf 112711552835717) (lf 112711552835717)) (node (lf 67624193450035) (lf 141296640311308) (lf 67624193450035) (lf 67624193450035)) (node (lf 6376054815) (lf 9224317877447106904090) (lf 6376054815) (lf 6376054815)) (lf 3473693)) (node (node (lf 10404369013426501148682) (lf 9298077834343338311710) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548465) (lf 1157533967831318578) (lf 1548465) (lf 1548465)) (lf 136905372803241) (lf 3342675)) (node (node (lf 126456052433064) (lf 9150485876150976970798) (lf 126456052433064) (lf 126456052433064)) (node (lf 120960239378572) (lf 7305604284502109274124) (lf 120960239378572) (lf 120960239378572)) (lf 9298276040563618513076) (lf 684626310546522128)) (node (node (lf 1378133375436873762) (lf 9372081006510169096264) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16577650887) (lf 7305712371992677990414) (lf 16577650887) (lf 16577650887)) (lf 139104664395965) (lf 1080976068271767587))) (node (node (node (lf 9961593097067841052682) (lf 7379409283991684235292) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16845856923) (lf 1157540562485264398) (lf 16845856923) (lf 16845856923)) (node (lf 729121) (lf 8560181053094384680996) (lf 729121) (lf 729121)) (lf 3178801)) (node (node (lf 14832345243) (lf 8855256902879259574312) (lf 14832345243) (lf 14832345243)) (node (lf 21743960136) (lf 945864784204152902) (lf 21743960136) (lf 21743960136)) (lf 200119438377004) (lf 3228009)) (node (node (lf 1425580) (lf 9371873829932193398836) (lf 1425580) (lf 1425580)) (node (lf 999913480378728590) (lf 7305712370893166362636) (lf 999913480378728590) (lf 999913480378728590)) (lf 140204310421719) (lf 918817891967852568)) (node (node (lf 12416622771) (lf 9372081008709192351820) (lf 12416622771) (lf 12416622771)) (node (lf 14564270233) (lf 8560199055398266290190) (lf 14564270233) (lf 14564270233)) (lf 1153061709118423230) (lf 1144031961552699427)))) (node (node (node (node (lf 1351813) (lf 6198817656675055681552) (lf 1351813) (lf 1351813)) (node (lf 12819292339) (lf 9150666042126304673878) (lf 12819292339) (lf 12819292339)) (node (lf 138003407790235) (lf 7748371185964799000602) (lf 138003407790235) (lf 138003407790235)) (lf 3318163)) (node (node (lf 14295441541) (lf 9150422815860589019164) (lf 14295441541) (lf 14295441541)) (node (lf 16980091053) (lf 1157540563290570778) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 9224480012531250675748) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 1319069) (lf 8855401018067335692328) (lf 1319069) (lf 1319069)) (node (lf 1044953874766045382) (lf 1157559258746617938) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16577896691) (lf 3252619)) (node (node (lf 1564847) (lf 9150512904345811009594) (lf 1564847) (lf 1564847)) (node (lf 185823505596499) (lf 945832894944395276) (lf 185823505596499) (lf 185823505596499)) (lf 136905641107641) (lf 981877083783626787))) (node (node (node (lf 42332338626571) (lf 8043618164838932889616) (lf 42332338626571) (lf 42332338626571)) (node (lf 12416639157) (lf 1157515273583230988) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 9002902905366661087258) (lf 14832853197) (lf 14832853197)) (lf 3260687)) (node (node (lf 14362787998) (lf 8855220868584682405918) (lf 14362787998) (lf 14362787998)) (node (lf 17114325175) (lf 909817295487451172) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642313) (lf 9003056040948131495986) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 125906229502117) (lf 8043708252224643252268) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593516738) (lf 5682236762817187397644) (lf 119860593516738) (lf 119860593516738)) (lf 1675407239156768852) (lf 3506557)) (node (node (lf 16174686383) (lf 8855365006862502707272) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 693632415322816526) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663513306) (lf 1144021519950659638))) (node (node (node (lf 918828891648401540) (lf 7379409281792660979736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104751533025091610) (lf 725164211931660302) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070927) (lf 1107970178648227866) (lf 14967070927) (lf 14967070927)) (lf 3490079)) (node (node (lf 102265185861787) (lf 8855392005370522796062) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515681) (lf 1157540564901183538) (lf 1515681) (lf 1515681)) (lf 9150666052579048063144) (lf 3440993)) (node (node (lf 1384489) (lf 8043708253324154880046) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 9002704739286475030540) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040562678857908) (lf 783705503086960656)) (node (node (lf 1089973376620331187) (lf 9298086866831360507980) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5973401625) (lf 801718806379905038) (lf 5973401625) (lf 5973401625)) (lf 69827243729007) (lf 1144026468625399884))) (node (node (node (lf 113811198828687) (lf 8855148809891132719132) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124077) (lf 141296774529038) (lf 4094124077) (lf 4094124077)) (node (lf 1827025) (lf 9224263839749136498724) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 1302559) (lf 8043618178033072422952) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 108862456578118) (lf 179225630408775) (lf 179225630408775)) (lf 69826438094895) (lf 3244397)) (node (node (lf 3288702989) (lf 8855337975369133785142) (lf 3288702989) (lf 3288702989)) (node (lf 5436465169) (lf 801717706868277260) (lf 5436465169) (lf 5436465169)) (lf 140204310192311) (lf 774704900767768604)) (node (node (lf 134702859460787) (lf 9298122896727891165262) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033349713947) (lf 9224281842053018107918) (lf 50033349713947) (lf 50033349713947)) (lf 1056893) (lf 1135026961187029027)))) (node (node (node (node (lf 4899282969) (lf 8043492064049366286352) (lf 4899282969) (lf 4899282969)) (node (lf 16577388723) (lf 9298239996915272777818) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956933029609626) (lf 9076536759274302636058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3482023)) (node (node (lf 116558702772356) (lf 8043681221830785957916) (lf 116558702772356) (lf 116558702772356)) (node (lf 4228341791) (lf 141297579835418) (lf 4228341791) (lf 4228341791)) (node (lf 133056343867586) (lf 891810590136778802) (lf 133056343867586) (lf 133056343867586)) (lf 3178821)) (node (node (lf 417827) (lf 9298239969427482083368) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1157559260223012968) (lf 1663051) (lf 1663051)) (lf 16846348531) (lf 3449251)) (node (node (lf 3288719377) (lf 8043744288718243676218) (lf 3288719377) (lf 3288719377)) (node (lf 1089988771796639938) (lf 1044912086746726412) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 2056315) (lf 981879282806915107))) (node (node (node (lf 42334217707533) (lf 9150485859658302554128) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 891789700690919436) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 8560199061995336056858) (lf 16980353229) (lf 16980353229)) (lf 3375385)) (node (node (lf 1777817) (lf 8043600158137004769310) (lf 1777817) (lf 1777817)) (node (lf 516153) (lf 1157552658589745188) (lf 516153) (lf 516153)) (node (lf 1621361844068098120) (lf 9002920943954426413126) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293515)) (node (node (lf 1026915284316102788) (lf 9150666019036560490540) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5167996941) (lf 7453124193896525578252) (lf 5167996941) (lf 5167996941)) (lf 139104664576213) (lf 3408255)) (node (node (lf 11879653521) (lf 7896161336625625464904) (lf 11879653521) (lf 11879653521)) (node (lf 14564384967) (lf 7305649321597894688782) (lf 14564384967) (lf 14564384967)) (lf 1144052310303523002) (lf 981891933633462330))) (node (node (node (lf 17043571204107) (lf 9298077831044803428376) (lf 17043571204107) (lf 17043571204107)) (node (lf 16845873339) (lf 1157522970298957838) (lf 16845873339) (lf 16845873339)) (node (lf 17114587351) (lf 7748434241857140441124) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 119859250970779) (lf 9298140884738121613342) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105505) (lf 1098976176418750514) (lf 2105505) (lf 2105505)) (lf 9150666052578913616040) (lf 3162467)) (node (node (lf 11879653541) (lf 9371873826633658515502) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 7305649320498383061004) (lf 114912858300615) (lf 114912858300615)) (lf 66528440148023) (lf 918813493921341456)) (node (node (lf 1482805) (lf 8855419052257054507084) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 7453376396575170412558) (lf 8120901657) (lf 8120901657)) (lf 69826975227999) (lf 1080977167783411747))) (node (node (node (lf 927837191354318991) (lf 6862945485923151052828) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 1157560353694859278) (lf 4094074909) (lf 4094074909)) (node (lf 1810641) (lf 9002920925262728740900) (lf 1810641) (lf 1810641)) (lf 3359031)) (node (node (lf 10551960982613844549646) (lf 7896107275837910876200) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 127008023109831) (lf 1157560357452955718) (lf 127008023109831) (lf 127008023109831)) (lf 1648386740299874350) (lf 3211631)) (node (node (lf 11879686285) (lf 9150512902146787754038) (lf 11879686285) (lf 11879686285)) (node (lf 14027448521) (lf 7748524300655548481548) (lf 14027448521) (lf 14027448521)) (lf 9150697582724241866934) (lf 981870486713819164)) (node (node (lf 12416622757) (lf 9298140911126400680014) (lf 12416622757) (lf 12416622757)) (node (lf 138003542139091) (lf 9224317870850037137422) (lf 138003542139091) (lf 138003542139091)) (lf 2105597) (lf 1135039055815114787)))) (node (node (node (node (lf 1006739467) (lf 7527046280379342618640) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 9372081028500401651824) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 8560090975604278968346) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 12282224793) (lf 9298140883638609985564) (lf 12282224793) (lf 12282224793)) (node (lf 8523341871) (lf 1157560354500165658) (lf 8523341871) (lf 8523341871)) (node (lf 134155989721252) (lf 7748542335944778924082) (lf 134155989721252) (lf 134155989721252)) (lf 3293509)) (node (node (lf 1315075283132653602) (lf 9372080988917983051816) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12175256455500821782538) (lf 141303619682414) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16846315699) (lf 3195259)) (node (node (lf 7583703085) (lf 9150566947541339553850) (lf 7583703085) (lf 7583703085)) (node (lf 5973385299) (lf 1125976880844750860) (lf 5973385299) (lf 5973385299)) (lf 69827243499579) (lf 1144009971319816227))) (node (node (node (lf 86321394720901) (lf 9371873810140984098832) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622825) (lf 945844441829752844) (lf 16711622825) (lf 16711622825)) (node (lf 6376087639) (lf 9224281848650087874586) (lf 6376087639) (lf 6376087639)) (lf 3277083)) (node (node (lf 32437539397643) (lf 9297996769550045495326) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564849) (lf 1157560355171254308) (lf 1564849) (lf 1564849)) (node (lf 136904835899593) (lf 1098989367538335818) (lf 136904835899593) (lf 136904835899593)) (lf 3195219)) (node (node (lf 15503581353) (lf 9297996778346138517550) (lf 15503581353) (lf 15503581353)) (node (lf 121509793849485) (lf 9002650696090946486284) (lf 121509793849485) (lf 121509793849485)) (lf 136905641074869) (lf 107212047671312)) (node (node (lf 32439284441139) (lf 9150666034429723279432) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 738668411596603406) (lf 14430134471) (lf 14430134471)) (lf 8389566557) (lf 1135017065582231587))) (node (node (node (lf 43432789811215) (lf 6198817663272125448220) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845889723) (lf 1157533965415399438) (lf 16845889723) (lf 16845889723)) (node (lf 17114587295) (lf 9076599815166644076580) (lf 17114587295) (lf 17114587295)) (lf 3408175)) (node (node (lf 85837127663781805736280076) (lf 7379481348182792060968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1125997774183022642) (lf 1728707) (lf 1728707)) (lf 8389238829) (lf 3309923)) (node (node (lf 15637881001) (lf 9150503893848021368884) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 738667312084975628) (lf 122609439694991) (lf 122609439694991)) (lf 136905775538391) (lf 1080943082922598416)) (node (node (lf 11363464596172608782372) (lf 9298239989218691383372) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564384921) (lf 9002902898769591320590) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186097745982) (lf 1144027568137027662))) (node (node (node (lf 82209907429036952849072140) (lf 6862972507520915324956) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107381) (lf 1157515274522755098) (lf 12685107381) (lf 12685107381)) (node (lf 2105561) (lf 9224317882944665042980) (lf 2105561) (lf 2105561)) (lf 3359035)) (node (node (lf 14966579343) (lf 9150503887250951602216) (lf 14966579343) (lf 14966579343)) (node (lf 1035945575865442498) (lf 1157552661139882058) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7584210993) (lf 3309935)) (node (node (lf 846773498580074636) (lf 9372080996614564446262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 9076689873965052117004) (lf 14027432081) (lf 14027432081)) (lf 66528440393833) (lf 783713199668355102)) (node (node (lf 1499191) (lf 9298276019115222040654) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 9224416950041839468558) (lf 138003542139035) (lf 138003542139035)) (lf 3187075) (lf 1144052856904466556))))) (node (node (node (node (node (lf 1589380) (lf 7600761199080276983824) (lf 1589380) (lf 1589380)) (node (lf 1515703) (lf 9150566962934502342742) (lf 1515703) (lf 1515703)) (node (lf 138003407855819) (lf 6567779565245240213530) (lf 138003407855819) (lf 138003407855819)) (lf 3260675)) (node (node (lf 10537345157) (lf 7822257242551085383708) (lf 10537345157) (lf 10537345157)) (node (lf 12685058205) (lf 909815645750247450) (lf 12685058205) (lf 12685058205)) (node (lf 2900002) (lf 1125990074984284196) (lf 2900002) (lf 2900002)) (lf 3375425)) (node (node (lf 270361) (lf 9298086847040151207976) (lf 270361) (lf 270361)) (node (lf 860233) (lf 1157562556744679498) (lf 860233) (lf 860233)) (lf 140753663492272) (lf 3277173)) (node (node (lf 1450159) (lf 9371864826031473524794) (lf 1450159) (lf 1450159)) (node (lf 1522266157846528083) (lf 9002920912068589207564) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775554793) (lf 837761893560287267))) (node (node (node (lf 5033385995) (lf 7379517363785671557136) (lf 5033385995) (lf 5033385995)) (node (lf 3825541145) (lf 725164211797442572) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 7748524308352129875994) (lf 6241755165) (lf 6241755165)) (lf 3162383)) (node (node (lf 14362591384) (lf 7379481342685233922078) (lf 14362591384) (lf 14362591384)) (node (lf 17114325179) (lf 801730902282879012) (lf 17114325179) (lf 17114325179)) (node (lf 2023655) (lf 9224281861844227407922) (lf 2023655) (lf 2023655)) (lf 3260743)) (node (node (lf 125905692598437) (lf 9150503889449974857772) (lf 125905692598437) (lf 125905692598437)) (node (lf 981897982156300482) (lf 1157562559563251828) (lf 981897982156300482) (lf 981897982156300482)) (lf 68727597867061) (lf 3391869)) (node (node (lf 11879702701) (lf 8855355999663247949896) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 7305604285601620901902) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 139105067032763) (lf 981884780365135907))) (node (node (node (lf 112711552966797) (lf 7379400274593406222360) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949019) (lf 1157559254048997388) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604047) (lf 1044919783328120858) (lf 8523604047) (lf 8523604047)) (lf 3490077)) (node (node (lf 120407194837147) (lf 7896134291938117009438) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 909824992068845618) (lf 1548449) (lf 1548449)) (lf 132506789159081) (lf 3318163)) (node (node (lf 15436464296) (lf 7600977388355065577518) (lf 15436464296) (lf 15436464296)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 9298276040563618382004) (lf 702640709056036880)) (node (node (lf 102816619602099) (lf 7822347340931912024140) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571270) (lf 7453286324582622838798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606779068) (lf 1117004865827602467))) (node (node (node (lf 9961593105863934074890) (lf 7822131141761518780444) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9224227824150620029082) (lf 1044923633766301710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194915959185433296928) (lf 891802893555384356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162419)) (node (node (lf 121508719730843) (lf 9150404808059149271080) (lf 121508719730843) (lf 121508719730843)) (node (lf 21743960140) (lf 1157540566243360838) (lf 21743960140) (lf 21743960140)) (lf 69826572574799) (lf 3309929)) (node (node (lf 1523884) (lf 8855392017465150701620) (lf 1523884) (lf 1523884)) (node (lf 999913480378695822) (lf 7453286323483111211020) (lf 999913480378695822) (lf 999913480378695822)) (lf 135805995245751) (lf 981868287690563608)) (node (node (lf 134702591025331) (lf 8043744299713359953998) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711884953) (lf 909805197436993550) (lf 16711884953) (lf 16711884953)) (lf 1153061708849987774) (lf 1080983764853276707)))) (node (node (node (node (lf 2751668241) (lf 7379409277394614468624) (lf 2751668241) (lf 2751668241)) (node (lf 12819292339) (lf 9298239994716249522262) (lf 12819292339) (lf 12819292339)) (node (lf 9224371956933029675210) (lf 8560027925209495666714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326211)) (node (node (lf 14295474309) (lf 9297996768450533867548) (lf 14295474309) (lf 14295474309)) (node (lf 16980091037) (lf 1044923634571608090) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 7453376416366379712562) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 1319065) (lf 9150548923247225389096) (lf 1319065) (lf 1319065)) (node (lf 118761216090310) (lf 1157560358258262098) (lf 118761216090310) (lf 118761216090310)) (lf 16846332147) (lf 3277175)) (node (node (lf 1433743) (lf 9298086856935755857978) (lf 1433743) (lf 1433743)) (node (lf 120410953392339) (lf 9002956940865608237068) (lf 120410953392339) (lf 120410953392339)) (lf 9445854497302812229816) (lf 1080956277062172707))) (node (node (node (lf 42333143932939) (lf 9371783738148436525072) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416639145) (lf 801729253753634828) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 9076689881661633511450) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 1253401) (lf 9371729702649489375262) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1157536165915082788) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 9076843017243103920178) (lf 66528037642281) (lf 66528037642281)) (lf 3195211)) (node (node (lf 125905692565637) (lf 8855392013067104190508) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 6051171644292049518604) (lf 1679437) (lf 1679437)) (lf 1675407239156768820) (lf 3539325)) (node (node (lf 11879686313) (lf 9150512912042392404040) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 9002704740385986658318) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663513274) (lf 927843783054671907))) (node (node (node (lf 918828892453732493) (lf 8043492068447412797464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11585104751532957909018) (lf 1157509776159227918) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587355) (lf 1125984577426145306) (lf 17114587355) (lf 17114587355)) (lf 3522847)) (node (node (lf 119857371906203) (lf 8043744273325080887326) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105529) (lf 1157552659529269298) (lf 2105529) (lf 2105529)) (lf 8855486620552901755048) (lf 3490145)) (node (node (lf 3288670245) (lf 8855364992568851546158) (lf 3288670245) (lf 3288670245)) (node (lf 61028197556239) (lf 9076491715581447454732) (lf 61028197556239) (lf 61028197556239)) (lf 2023543) (lf 810727101253836816)) (node (node (lf 133053122248883) (lf 8855392030659290234956) (lf 133053122248883) (lf 133053122248883)) (node (lf 8120901717) (lf 9002812826777043746830) (lf 8120901717) (lf 8120901717)) (lf 69827243728959) (lf 963883575726948387))) (node (node (node (lf 95668115996815) (lf 9150296715071022415900) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124061) (lf 1098966829294845966) (lf 4094124061) (lf 4094124061)) (node (lf 2105567) (lf 7748542328248197529636) (lf 2105567) (lf 2105567)) (lf 3326259)) (node (node (lf 34636696870927) (lf 8855274917277769089064) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 141300532625478) (lf 179226167279687) (lf 179226167279687)) (lf 1648386740367253582) (lf 3309933)) (node (node (lf 4094009381) (lf 9150485880549023481910) (lf 4094009381) (lf 4094009381)) (node (lf 5436416017) (lf 9076599801972504543244) (lf 5436416017) (lf 5436416017)) (lf 9372063017957968363734) (lf 878304192388087836)) (node (node (lf 12148170917) (lf 9371909873022863589454) (lf 12148170917) (lf 12148170917)) (node (lf 67626072694811) (lf 8560235084195285319694) (lf 67626072694811) (lf 67626072694811)) (lf 1056889) (lf 1144034160575987747)))) (node (node (node (node (lf 145138219417616) (lf 8855148803294062952464) (lf 145138219417616) (lf 145138219417616)) (node (lf 1564855) (lf 9372026973210245202010) (lf 1564855) (lf 1564855)) (node (lf 9224362949183415074970) (lf 9224110711864247484442) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3514795)) (node (node (lf 116560313417880) (lf 8043735265026314502172) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341883) (lf 1098966830100152346) (lf 8523341883) (lf 8523341883)) (node (lf 16443580645) (lf 9002902918560800620594) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 1351717) (lf 9372026945722454507560) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1157560359734657128) (lf 50033081294923) (lf 50033081294923)) (lf 16577880275) (lf 3506553)) (node (node (lf 7583703087) (lf 9298122885732774887482) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895490) (lf 9076842996352382992396) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 69827377979483) (lf 927837185984806947))) (node (node (node (lf 42334217805837) (lf 9298077826646756917264) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 909804095509110796) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 909811794506760218) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 1269787) (lf 8043618172535514284062) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 141298250924068) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098088) (lf 8560235114981610897478) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342667)) (node (node (lf 1026919682362613892) (lf 9372026947921477763116) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 663629) (lf 7748272099076415275020) (lf 663629) (lf 663629)) (lf 139104933028053) (lf 3473791)) (node (node (lf 16174686377) (lf 8855401035659521736776) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631495) (lf 7453223274187839537166) (lf 122609976631495) (lf 122609976631495)) (lf 2072701) (lf 1144016568389681187))) (node (node (node (lf 25839664226315) (lf 9298239960631389061144) (lf 25839664226315) (lf 25839664226315)) (node (lf 138001394393243) (lf 891790796242821134) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038111) (lf 8560090981101837107236) (lf 14967038111) (lf 14967038111)) (lf 3326245)) (node (node (lf 1286173) (lf 9371927861033094037534) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1157559256599134258) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8389533773) (lf 3195235)) (node (node (lf 12416524453) (lf 9371927869829187059758) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 7453223273088327909388) (lf 114912858300559) (lf 114912858300559)) (lf 69826975031351) (lf 927820693310300176)) (node (node (lf 31339638579237) (lf 9298140910026889052236) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384981) (lf 7748524301755060109326) (lf 14564384981) (lf 14564384981)) (lf 69826975227967) (lf 1117005965339246627))) (node (node (node (lf 113261375897743) (lf 7379454319987958022172) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009373) (lf 1125988427059118094) (lf 4094009373) (lf 4094009373)) (node (lf 2105565) (lf 9076707901557701165092) (lf 2105565) (lf 2105565)) (lf 3408183)) (node (node (lf 10671579279) (lf 9298059825442386935848) (lf 10671579279) (lf 10671579279)) (node (lf 963883583378350274) (lf 1126008769299300422) (lf 963883583378350274) (lf 963883583378350274)) (lf 1974385) (lf 3244399)) (node (node (lf 12684992677) (lf 9150666024534118629430) (lf 12684992677) (lf 12684992677)) (node (lf 16174948559) (lf 8560181039900245147660) (lf 16174948559) (lf 16174948559)) (lf 9372063017957162926262) (lf 981891931620196380)) (node (node (lf 12685058213) (lf 9371927887421373104206) (lf 12685058213) (lf 12685058213)) (node (lf 121510733439131) (lf 1044913186258354190) (lf 121510733439131) (lf 121510733439131)) (lf 2105593) (lf 1144046255204073507)))) (node (node (node (node (lf 1812045835) (lf 7895990169053459496976) (lf 1812045835) (lf 1812045835)) (node (lf 3825655861) (lf 9372081032898448162936) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 801725403449671706) (lf 8389369947) (lf 8389369947)) (lf 3293449)) (node (node (lf 14429708441) (lf 9371927859933582409756) (lf 14429708441) (lf 14429708441)) (node (lf 8523341855) (lf 1125988427864424474) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 8560199075189475590194) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 1315079681179164706) (lf 9371765739143089799212) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1486230763086635018) (lf 141303753916526) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16309182643) (lf 3219847)) (node (node (lf 3288670225) (lf 9298140900131284402234) (lf 3288670225) (lf 3288670225)) (node (lf 6241820755) (lf 9076897039547911536652) (lf 6241820755) (lf 6241820755)) (lf 1702429936701104218) (lf 981883680853491747))) (node (node (node (lf 95117487743109) (lf 9371927853336512643088) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622809) (lf 1157540562351046668) (lf 16711622809) (lf 16711622809)) (node (lf 8523604059) (lf 8560235090792355086362) (lf 8523604059) (lf 8523604059)) (lf 3293467)) (node (node (lf 50029725442059) (lf 9371783745845017919518) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564833) (lf 1125990077601628196) (lf 1564833) (lf 1564833)) (node (lf 136904835899561) (lf 1107996566927294538) (lf 136904835899561) (lf 136904835899561)) (lf 3227987)) (node (node (lf 15503646889) (lf 9371783754641110941742) (lf 15503646889) (lf 15503646889)) (node (lf 120960239378634) (lf 9076437672385918910476) (lf 120960239378634) (lf 120960239378634)) (lf 139104664461525) (lf 107212852977692)) (node (node (lf 11289668611578937106466) (lf 9298239987019668127816) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16577650899) (lf 9002749776382260445198) (lf 16577650899) (lf 16577650899)) (lf 8389566525) (lf 927853678659469347))) (node (node (node (lf 43433863553039) (lf 6641539521041959993372) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001528610971) (lf 909815644944941070) (lf 138001528610971) (lf 138001528610971)) (node (lf 778329) (lf 9224173767756588924964) (lf 778329) (lf 778329)) (lf 3440943)) (node (node (lf 10478164998020239958028) (lf 8855220874082240544808) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 5704884297) (lf 1157562555134066738) (lf 5704884297) (lf 5704884297)) (lf 200119438671948) (lf 3342691)) (node (node (lf 1044936280432255140) (lf 9371864822732938641460) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 999913480378728646) (lf 9002749775282748817420) (lf 999913480378728646) (lf 999913480378728646)) (lf 140204444672215) (lf 1134986279256350736)) (node (node (lf 93091568025198314593337380) (lf 9372026965513663807564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368585) (lf 9076689875064563744782) (lf 14564368585) (lf 14564368585)) (lf 115457138711701987074490430) (lf 1080980466318344227))) (node (node (node (lf 792721505079378060) (lf 7379481341585722294300) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12685107373) (lf 801729254693158938) (lf 12685107373) (lf 12685107373)) (node (lf 1777825) (lf 1044925280886259748) (lf 1777825) (lf 1777825)) (lf 3391803)) (node (node (lf 8191210140627843104910) (lf 9298077839840896450600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 111061479833674) (lf 1646665) (lf 1646665)) (lf 62129856913489) (lf 3457393)) (node (node (lf 1433647) (lf 8043681238323460374586) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 9224263826554996965388) (lf 16174948553) (lf 16174948553)) (lf 66528440393817) (lf 927828389891694622)) (node (node (lf 1396149973103861810) (lf 9372062995410194464846) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 122610245066955) (lf 1098956382189502478) (lf 122610245066955) (lf 122610245066955)) (lf 3195139) (lf 5829873768000938803216))))))
set_option maxRecDepth 524288 in
private def p23874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bf41a58b1291f3086c2b8485b8bf217cc47c84ad10b523e62fc85f311f22702366c2d3059e35ea318c6370e2a1b3230ac6150c61192639986488e171c7c385469d82260454554460d8bee17cc30646078c0e000a306c3c50add00560f080150d3a247c23e8481061e183248fc30712f51a7624b89708c1b17e42fa85f312fa271200ac5f90bee0b6400a849709421334265814d05fe183434e491d8bf217d42f989371272287248bc5451a5a150a306c1e10c1a07e46d682d3059205f449b89868f9b00240be460d829a17dc2fa8547073604540f085f90bea17cc19d860d1b5a3424516469d8f9a078419d869d1462247c55447cd8bee17d43e6469d822607842fc85f50be6245c1cd860d85ca1a743068655023a136c26e8a1c922f17dc2fa854703e60cec6d68a30802b0b640f08015122e022e0458006922f17dc2fa8cd90a8d216e259891690b3126c09b401585b20b4c16780151a12057a00ac48108fa0c4c2fa85f310b2135c4e2885b002a24724d5c331160923e625788f8930f17d42f985f9143a0b4c164817d1273136c49c49378bf217cc49b497d89ae27024bdc30315d521662fc85f310b2245c00a89c0926f135c26e893692e317e42fb848108fa0c3c25184ca92bf086c2b947cd8a26335a36ac18f028d07860f085f30daa0b24169817d0f9a36b2494c2d3059e057a0f0c1e10bee17cc4f185f913be12b44d584ab1b1d1b562f985f913be17d436a89e48f97120416a82d301091c4e29285fd8bfa121a36ac4d9125119c624c85f90bee128c0ac84cc8bfb1b542fe869505c107860f085f30f96128c24386d50bfa1a542fb81e1093217e426582ff05c507862fb85f313c617d44f285f913be136449481e1093604b458a852712bd07862f985f513ca1f2c2fb89e303c22c5429385b90a4a2c6c338851b0a3a14545848acf162e341c33586c1038215541c446718bea17cc2d7824104c6121c67d8ace83c317d42fb81e11b41184e36a848683c3148c2f985f513ca045c2fb89e30a1e144458d81f90b76257c2a3839b044a2c242f482e703c21a5433885fd0c261aec38983890796161237fc48719fa0c7a2a6c6150dfd13564c3859b13b1134e26a848909a5151e2a6848b0a8d247e00580068f5b17cc2fc897b0bea25f43d684d712e11eb62f985f912f617d44be87ad090211dc26c891f068a36be02280069b5b00240034dab85ca36a666e86a09b4f0fc457d47278e521c9a6d2c6551b471b1c34e4da183f215126cfc2e31b3b121c34a8d9b8e361b526ccc48b03a5365e012831e9b2b2be41a58b2283e3126c28981f09b270e3400186c10df6181a6c8c0f7019d363e240847d0625186e38d861a9b1b0ef417ec2d905f9362e160846f01fd362623385db0e621b226c2c10d085e36126c3c10d05020a8416b4d7f9afe10426c2c44d0909142e2fc837f0a15360e2fc850a8d131a2415b4d8189f213ca6bfc393072a146c20a4d7d82be128c0a54d779aee0ada6bdc12302bd15de28685708ae715cc24785769af3124c0034d618c321b4a320c4670c821ca436540d99ac20362367c10d086e011c07546178c2e1b3c2334d778d0e1cc6399873098fb31f41f68c789aeb1ca4338463b8e1a18ea6b9c18d02d135c62648592945728b451582d69adf0a840b44d6d957e2b0416b4d6b8a2a12526b4c50f0929359e091828503f5359625184949ac70a140d782d69ac3191c15b86170d1d357e21a85c89abb07d40ab81369ab712a40a54d5983de024a6abc51d092918a6314871f0d5d355635886be8e4b1b1c392462b8e1a18aa6a9c2db06593546197804a8cfb1ccc33e4d4f84c605a22efc5eb088e177a6a6c5eb0bbd352e35f8d498e1a1c82478c17900911ba638d86e891df0fbc69d404389020b541698043010123a62fc85f711e223a425688ee9a1f145c68746a98d8e1aa26a3c1fd015928362fc85f714193516001860b8c1a182a6a1c6a305e1350638f86289a7f0d3467549778bf217dc25884b312ed283625884b3141934f618282ec9a770eb469cc2f1071a1a8c38f86bc8d631c343584d378d2a17f42fdc5fb000534d656483ed1501195e67c8ada8c23184432b4d338a3a34c613185ae9a5f337435d4d219a420e3266ac00319aa0482696c091000d34ae1d68d149a53149c29281c31a27344c1c54d278d8e1b0a690cd21090d34962958d23890e0e2c690c6db1a3f1bec3604d1d801a04e268dcd170c031a8c3008d198dae121a68bc30505dd182668286090d820e841c54d15871a0714689c6c30d8e19b2688c3a1164933e62438cf90389343e2fb85f31a1b0efc2b74d0b8bfa0c1c34a82e49a1300340034d078c12341636d84869a07199c680c71b0ca133fe0ed81c28c471c6c3114cfd99921ac267dc1c319f31b6c67bc6fb0cd533d600482d3059233ce006817c8c07180c0014cf18662338a677c55719db15544ff41f18bee17d40f8854499d3009c6744ceb99c20c8a674c48706961b741918ce78d8e1ad2672c3310641338e1908ce18c0a1ac266fcccf0d5d1ab63568cdd8e361a5266dc5f70be60eec2b74cd9811a001a66bc1f30a893356328871b0bf5334e24382f119a31b5c667c71f0d45333654a8b0107da2c2a302c6050db31b642434ccb89b6137450a4cc98e1a1b620dfc115037d331e08a81c0998b120423e82f30619) (q (ReplayFast.packedGroup 6 0xcb402180cb103e204e02f8061102525362fb85f50be627bc3e789eb13da268c58f8ad316162c8c2a98d4a925b123c6ea8d3108fa11bc25383c709021f2c0298367094617e423b82610826354c46f8983129a0584496892b11c2250c6d38dca929b11f423783c70bea17cc486895512a625342cb8942930711bc23b841308fa0f1c2fc85f70be605fc48689431b4e27cc4f889f70aa213a458f490d9346243459148dd8bee2372479c5f90bee23ca4a5c40d0b59241e2fb898311d123ae48d85f70bea241c2cc88eb095e26324a1caf91af62caa495c5f90bea27a44f684d9125523865758b17075a2c22454c115159d207e02982d509020b4c4a588a900ba020c40f48df9b9233a457748dd91be250c47084ad11b9374e13081d2921b17d42f9847708de27bc4f689990b32104c130898891eb17dc48688f49b930d3c1a88ae29a63123c2fa85f31a6136d62dc8af09af70eb45884d2b88de1204029836716462bbc5808a0d069a2662506caef075a2c2a486c5f7121a28346da4ce9869a2c02527c04502f91f2e24785f50be612a46e985af0b5a098c13283e90f96297452a8a6d149e0454695840719d22982695cdd30be6123c2fa85af04c61f2c52a8265094e29d408a84a914ba0b546c585ad07d2090423e846f078e29941d68d471a291f2e2f9848f0bea374c2d684a909220b5424082d3031e059400387cb080e35ec6e4807302f202123e5c491000e00343e5491795a6045469547cb9bc20b3c6e985f3091e17d42d78263031e1244003847d0f96027413284890bee0b5423b82c9122e00240fd83a701d6025a695cb1f15de2b4c6958b0a9bc31244003818f02ca128c6efc2d3059e37640a14dd7822a07126e9cdd305920b046eb818f02d2099c2488ddd800e376e07b87cb8f9601ba6ecc12502bd375e25384a31bad374e25384a31ba6375e53c8a6d14d229d44dcc5cd09f21fe247ac90d137212bc47a4d9b824219462438d9b0ca137560b4814103a5374e0c78129842204a26e8c4f914d1369e6e88da7151937461f783eb1511373e2fc85f50ff228542cc899a936317e42fa87f90b2e27ea483c907096226c26e6c2f109e6371c3524dcb89f227c2496c5f90bea33344fa89f109b224b26e4c48108de0b4c164835f19b701cc504c03f02f9279e2fc85f319b526662fa85f313da27bc2cb89e6932f17d42f98a091b4226642cb89969b8f1c3437b4dc587da279a6e1c3ed1a75370626b81e09b7f0bfc0a684d29b7b0fc41914db9896627e2504c5f50be628244ca47218b4a181630287209afb045467c47cb80121f2a509cd21161526ee1208cf8922717e42fb89bb142612cc48948df8bf217dc46f4983895e260a6a5c5971a29270e35285cd0e1a1bdc27a460b890e000c30586dc936f13a44fc49a38bf217cc6dc894a92e725cc2a989ea921b17e44864129892204a24c0c211015925661088d2d039d25162a98d149237216c2fc85f7122a166447489a30966260248ac5f90bee17d448a490d921a28344db485b8bee17cc3fc885b123612c44e149118b4a352c1c6490f8bee2bbc5898b1f1616238c1d689110aa6243c50689b88253001c24781cf05a60b3c0a181291af9250e25784b11289237e4ac88df0966250a6ddc491091e10241cc4a1181ee02b2488c5f70be61fe450884af122125de2a98cf892df0ea4669496d85e2000c482c6a30e3e17fa473c3ad1a41238e2fc85f711c625dc4b684af12dd2396361838c91c717e42fb88e511ce12b44714903928236ec274890313f212cc4d648f39206241425688f2923717dc2f9885b1235247e589891f129f173427a49418bf217dc4a8894f095a25026ddc5f70be6216c4ff4db993de13a44f44db781ee01da37ac71f0de936d6256890e941328242cc8a0a8dbf1b7c2434db387520bc248aca1b122a12cc4df4db1890211f41884da18b3a166c3fe499181ee03524c7c98b13ee16644fa498b8bea17cc4c589910b2e263a410c4e7104201744564d7b890211bc254835e9a0f13b427587f899fb2a541f88b2292af1fe4275895699f70cd449149d793ae275426c892499a3121c66882ec924707842fc85f51392139c49184d91399336e4a089b309d226b229ac5350a7e125266cc44f0bcd335e1c081b901050a3e14785c686f70dec21684848a0717c42814aa98bea08e429c858e946314641cc4427879a02c206fc1090066109c06f4a2d8a220b741d283968c6308ac1ea84670c6202c24f2c5150b5d27160c78168930f12944c349c18a2e27124c3c51719b51ff64e087fd001a12042fa85f308ee0d144c389e48ffb17d42f987fd1b5918ce368863293c70b5424082d30105277e0d1837100f927162fb85f3093e15ba4e0c5f50be61ff4003491d8a1a125c24f8494802b247400a4937877a029a323c6d10c8d2246250831290e724dc44f8891018621ca49bc937117e02ec4d0464f8bea17cc28785ae8c3318643274937818202e446b491d88ee24723fcc93708ee1fe448ec48106891fe648e8937059217cc2fc87f905a634240be491d923a07824bec10501bd25ee548857d153924e62fb85f3094e084c28c85708cb31c0432c4135801205e409a45778bee17cc2bb46378e2a18da345c68b056d24de2f985f900121fe400346758e6619d2320c1050176110432080dc8c731b4431c491f95d6) (ReplayFast.packedGroup 6 0x98420a8959072d022e366808b090211bc3ee82db13162384410816902ce063c1b38329000e36c402289050b9a0eb442d8a6502760d440a0482181161b344c588e10fba0b6c23e846f078e165424082c90582099c4c48367000e0cb44f18db1019602b40048821120b2b6c53a8a49022a0d4400e8003120a34f2410c5f30b9a0eb442d8a6502760d443d688209317022c36687dd08fa11bc1e384811316265c0b483e9031e0d9c4c785f30ff227bc1a88dd093170b6c23e846f078e165424082c905820904133898906ce0cb41f4898b131f17345878a75131b0d4469c498b8be627bc1a8891114c926260c78ddc8fbb1b34045847d08de0f1c2ca848108ee0b24160835f081e254c47087dd04ce25144dc8b0f160a29d41a583eb004a34f44baccdf0645254e240846f06be165416482c11332265c46f834b04ce29844a2c18f1b6d1b36045847d08de0f1c2ca8b0b15a62c7c4c181150d9a25144cb83e91425251616d8ad3022a120423782c905820904133894503fa34541f480071aa60d9c0c78dda928b0b6c094848108de247c1b389528d9b045458585950bee17cc23b846f081e2c044cb83eb0482281c4a28a0a811711f423783c7010e0b6c36682110156022c0e749558422074a4a8cdaf02f91b360438595025225440b3821102921b340e549518252120423b846f04c207242098d5306ce247e0c7814a810f11f423783c70b2a04a416a8477081e08440a580ad0156063c6c5826101a6074c0438d789213063c24a81c90295241e132816891cb121c36e8cf90d8e368447247218b9a1c82475c71f0d46345a34ac71b0d2a0b9a471cd091555230e13285f50be627923eec47708de1654207848106be1f6446f834b159229844c8847708de165420785f31b4e2a246e7824709ce26823ecc98b1b42230a3e9c5f50be61f4c3ec85970fb9237616e8494919316e458a48c38bea17cc4c7483d95de2bd45758af911ba17343fc411b822a046a411c1291a1d207e13285b08237076c08d462f8d8e18ba409c2150ae120362fa85f31a6504a6094813d0946124416982cf02ca1f2e6ec80068f5b232402d883c828317dc2f9814119da1eb20a0c5510aae25d2094c8130f96014c248848f0bea17cc240846f094612a42538367025220345758b17103e2b3c411817f0282238c48788c3163609942d748c396262bac2e688c3123d238e08a87cb00a60b546c58a91004625b441ac3a90159208e25184a908de12043e5805306ce04a440684a7162e207c4838b13092217cc0b2816913ce20d41328b1b0b9a24240038823002620f241ac4a309521f2c40f8acf022a123c2fa85f305920b045488267004616b447583e919d62bf2406c4a908de12043e5805306ce129c4068af5163e0d4448388f2901b20340a08129095211bc24087cb00a60d9c40984910bee0b5416482c1120e216c47988e311be154c19488eb121e099c6c58167008620d41808aef0b9a2be246ec4f915dd2036483880c825312a423784810f96014c1b384a70946241c0948b1715ea2c7c1a888f2825334c4254846f09021f2c0298367094623745758b13103e2c6c2e6812902fe050427a88c38f5a1bf435488c291bb204c48384a908de12043e5805306ce124424782d511e6237c4878d8b101a05040e7808b0149203616a87cb00a6124440984a908de12041b388f311be243c6c583290bf2059446e804300be018440b880f09622032483c4a9094636c247bc91b10b617dc2fa8835120e12bc2cc88f6918717dc2f98cef05e120d6461805d106923ce2fc88f312a212cc25789ac92a317e42fb89f9096226ba496c08d0729243e204832c9207120423b88f582f20d12475c813091e231e2fa85f3115f101c2d64839880e099a2acc2f10ab21a9c387c6fb0e1d048608981208e471bec391408d800e0234053482385aa1204169803f010120862fb85f312aa15444a84813895211f423784a7078e1f2c029848f0bea17cc16a88eb0b5e09946c58813028202b2409c4a708fa11bc1e385f3091e17d447585af04ca11dc2d6841105aa1f2c0298d8b1026260c248848106ce0ca42fc8165008620e4683882110460174457483988de1f2c02985f3091e17d447585af04ca11dc2d68411094e11f41e382d51b16204c4c184a311c220e409f80ac907311bc24087cb00a60d9c25185f90bee36c44814813892211bc24087cb00a60d9c19484a308fa204c09e81611256207c18688f4903f2bac1a88b1290271f2c0298165103e010c40988c700b620e2475c46f09021f2c0298367094e128c4968169027a243c4708943130636c448d885b09ce23aa487c92d02d204f40a0847d08de129c1e384810f96014c1b384a312e636c447a890f06a22baa4b9c5f90bee17d42f9898913d227bc4f589ed120212bc2cc8b1a929b25cc4f7492d925a11f423784a7078e12043e5805306ce128c248847705920b04133894d11c236c40038983131a050409e8161015a238c42d80cb0012155c6a983431492237c67d8b04931b124400384a30bf217dc0b28ddf027e216c46e8d0709d2279c6dc88f29307283458f494d925a0b24160826708fa11bc25383c709021f2c0298367092225340a081611256237c4a9c32d019602b24a6c92d05920b04133824108fa11bc25383c709021f2c0298367092205944a688df0652))) (q (ReplayFast.packedGroup 6 0xd9c5738823158a045409485f70be62be424386dd0db61b1c37d86b50d8619ac41e885b05b60cb41f4838d075215bc2b9850d03fa2bc40e081db11c5216e57188df07d6216a41ec043107923860218129123e07f44118ac5022a26ec4e248238086203449c883c89272be457385f308ee11bc571840f11be0fac4fb40438926208c02148af8a2e343242dc02506451f2e0c780768e4b09840b44493808604a42fb85f309261b5e28a88f88aef045468a4493808624e409485f70be61c9442d87cb0752086c2b8857709261b5c56f8a79022a0d4466946d788de12041b388af065a0fa44708115090e1b5c36e871f0d8e1a8c36182f106a20e3453248e1959a263452a48af88de12041b38477081e0e4448d85f5159a2b5c56483eb0b7227d23e5c7cb0085216e23784810e4a0d9c0218939025217dc2f98b2315a62c2c53687cb0752086c2b8849310b622bc1f4832c915f0454509485b91be2c043eec3eb1a711f2e2fb85f312bd1c96021812f825204ba188c115025217dc2f9857103fa2392098c1fd137504be10d891e808717d42f983110e4a010c28d88ae80871c9409883110086120423e846f05920b045958b2316362b7c4b081151542099c0b4818f06ce29e41a88023061a04bc1d4896c8e4b0c4416d87cb065a0fa43ee885b0e4a2c5c5848a6906a234ea392c31102620b6c3e5832d07d21f7442d872506a229545328a75022a239a392c31102620b6c3e5832d07d21f740218725081a216c23782c105aa03fc23e83c711c223a42d58169015a04ec6d888f291d32b6c08a847d08de0f1c2fa85f30b5e09046a3865691c336c4097485b96262c2c4c1838d11d61af2392c72516451f7618882db0f960cb4098812910421f7448285ab09291f2e18882db08de12041b3818f025205940a382d3059e1f2a410c18f02d20b24160898904cd04c618882db025204c4021880d16461204237885b06ce1c9653c835112190c4602181290bea17cc240846f06be245c410872505ba23841c889010a3612542d7824111ee07f44a0848108fa23a409d831091d304a40a38129092a0b4c16788e9000d23de09482d3059e23da4a0cd7d159d04be04585f90bee23cc097813b134625042a889b692032cac58d8b0715be29e4012811519c20c8c1f4890112de24ae16e8398920317e42fb8511164e15f427c89f891c30b7409482c9058225143ee82670a36241424a47259042245c021848108de0d7c2fa85f308fa0f1c01f8391121a24ac13285b102d20fa4470808b15b62c143928a7491c311f423783c7090204ec48088e106230c4447949018bf217dc4f589e9120212bc69c8b089257010c48b8821007e0e444958adb161e2c1453a8a9d022a00941f68cea9257010c240846f06be245c410803f072224342f985f508ee10442d8824108fa0f1c04581fd12560eb44a6cd7d159924ae4d181611255243623e846f078e17e42fb8b2b1636250c04589eb134627a4257813b120100fe240846f06be17d42f982d508ee0b4c0c78073128a104448685ad02ca124c01f490d890211bc1af8b071b2a2592410c80d1042010c4068b2b122e1204237835f08fa0f1c4a68391128624344b2808b027609844b9496588de11dc208847d078e2c1c58889431b8a2a824a6c47d08de0f1c240835f031e353c58389431b2a243248bc043025217d42f98b2316022034569811502820b7428d84950b5a0fa42058a95004e241469f8a6c920b04a416982cf031e05940a3812702bd050658f880d0bea17cc5068b0b028229b446f8d3907d2207c6664141890211bc1af8129031e247c4a2816903fa33341208916811705042fb85f31299010e240846f05a60b24160859501160b74021890512c2099c0b48167031e0d9c194890312a123de003814911d304ac0af412f8bee17cc3fc89ff095a26ca021c46f025e12041af804301160b7447487dd07221f641f488f7159e2bf45348725822a0094675412f91d2010c240846f06be165416482c104ce25141c88725075204bc5678afd14d204544acc02512d904be09785cd15b6246e08a8cd28e4b010c045848108de0d7c474859505920b0413389450722090416e800711ee2bf458b8a69004a173448d83e90646169439286b4923717cc2fb89ff0ffa0b7416782c90732144400681fb162a149c4b248f7825e173456d8b0514ea04540128ce1064613e44d8412f8bee17cc240847d025d23a604585951043147c410439191be0d2c530412f8ff227fc256830d1365010e04582dd0b2a04a4240846f05a60b241608b13120a25644b0826702d2059c0c78367065a0ca40218391092a001c0978a4e8087022c589890512b2165416482c112c2099c0b4818f02ce0b74237848106ce0ca402182d501fe29b45698a95048e02b409d8db111d2246c47984b111ed258616e848108de243c4c4836692b32b4c08a8b1f0b2a17dc2f9847708de0b241608b0112b210541338a9519fa091c4d0897713392566580848108de0d7c5698115128a29b446f802512de2c7c569811519c20c8c1f482dd000e2b4c16e85f7059e0b241cc8511163a00342be8ab703f6076c4b04905811604a416e81318a3e125416982cf0422001c0a481cf0262057a42dc1290422247a410c6cd12a91f7616a848105a6063c0398163007f001c01f80848d9b147c16e847708de) (q (ReplayFast.packedGroup 6 0x1b82243c6dd090d119e36984668d1b1b2c23346658d92119a15bc68f056d183e34682b6834b19940d240038c1e000a2ffc5ff000503ce08180f28d9b045467f41c3822a070a07ac10301e91b062f98cd8851f17d414746b585ba28c2351c10913bd1836094860c8d27002c47846918bea357a343c2351acd19ae0068d5c810b0444042407f822201fa041c11101050206088808081d70434075432985b60ca2284c5f90a11141e2fc85068a0b17e4282439585ba0e521c9c2dd07250bee16c82fa85ef0b6417b42f985b20be21cbc2dd072d0c9e16d832686570b6c19545c98bea17222c9c5f70b25179e2f985e68b2317dc2c8458f8bee163a07fc10b01fd17962f985e48bc717cc2f145e18be617822e3c5f50b8d196e0888cd68caf0a2c367439985fe12d21c8c5b70b650da615b84671ac21a421b1c0e101a50cb634382b685ab0adc3498690838b03dc0384131875a1f72097c48719921bda021c36908da0d8a01fc043007e04bc1df89c0825f00fc16e8043025217d42f9812f101a146c2d6849507d2102c20384990d3a04c45428ae30283009c6784131825e20340218129007e0b7428d849509321a742f985f50b5a101c240846f06be0fa40a081310722346438f86a31b6600fc2f985f50a3616b4205846f05820b5407f82dd125904c6580813114d9050616982c9031e001c66d81648263009469f412f808604c45778af915ea17343fe812f12e104c60218141007e0b742378481107a0d9c19482d30ce20b2409882c1121e099c4714141808619c4098869d107a07141c8896f007e010c33882dd08ee11bc16982c90282122c1cc8395082a36b4046817d0196059a0e2c46f09020d9c02185f508ee2c8c5808a6d11be050424b833f163a0cc42dc89cc828325c40214131825200fc28f82dd092a11dc240813108de20f41b388e1065104c601f86cd04223662097c4971b69046e1d48a108117144424a40878e66196a01fc1290bee17cc04386d7010e203402182d5090211f423782c1078e19c434e808b158a00fc16d811b06ce0cb420680ff090e1b6c37d866b10b6090432b80ac8237021c045880d158a010c338869d0252247c09889c4807f021c0458af5101a2b1423e846f078e1654240835f007e1ad452e408b810e203402186710d3a1204237808b05b6046c0978367065a0fa40a0835114ca239c53a41418116021c16d846f090204bc1b3832d07d2010c40686710d3a05040fe81c51376195e09485f90bee17d42f985af02d2122c09d84cc838b2b6c69d8acc828304bc23782c105aa022c04382db09020d9c196840d01fe11f41e380ac825f022c16d8087101a010c338869d08fa11bc1e3812908ee063c48f89c5028e07f4120812f07d216ac24a84970982195c1d3894d075a345456b83a1060626d2097c5f50be616b424589708237022c16d8087101a010c338869d090211bc5698b0b1306046c1b38a6d065a0fa4206838d152a1b0401186fb0c0d046e094891f138a07f41208d15038a0fa43348d530e3e0d1c6a1408b808619c423e846f078e021c4068595025217e42fb85f50be6120423b835f007e04bc1c88141082209942d7864f02d2059c245816b0996133417f814d0276022c56d8b25157a046c249c2ed199e194a0a0c0870b2a203401f812f07221204237835f008619c434e847d078e04a42fc85f70bea17cc16a82c10b6216b41208265091603fc26680ad03fa04ec4d1814119f22b320a0c69d075a195a097c141010f010c2fc85f5090211bc16782c9010e2bbc57c849312722b143388aab025e1f4c1b382db123a2bc40fd81db0b721ff44b484e712c51f4e043812f14ba2b9c2498939158a045457c8aef008617dc2fa848108ee11bc1af8ae3081e0fac3e988df0fb227cc4fa82411a522474578412f825e124a3e9c5f90be61f4c3f884e70fd1124e240846f09260b6c410836711d1208609488208927021c57c8aef15ea173457385f3090211dc237835f15c6103c24983eb14ba27dc0c78956810f010c09485f90bee17cc043821b0ae2122c45784ca91d705f40b241c187523482043c48108de20f41b3808703820b6c474c32911cb120423b88e1800e00241a241c1808619c434e88e1072207044a18b0712b229e20e0c8e1072211dc237840f008619c434e848106ce11f41e389530fb21f4c0e08241000e23940fe8657090211dc2e687fd0ff2135c19f81e091cb278c0458b0f14ea00241f58a4900f620ea043c0430ce211bc240883d06ce11dc16982c9010e0b6c194832d08260984471c95102cd021e237848106ce11f41e388e1010e0e4459582110115238623b846f081e11f41e38b1f1a5629b241ec129107a0b6c410c91f04222082457c48108fa0c3a41ec129090211bc16482c106be247c4e28211128a099a0e0cb05075a2bea021c043038220f42f985f50a36203456285af0482045409482dd092a33e40fe88f6907b070409485f70be622bc41e482384821b0e0b58166838304a42fb85f303821b5c0e0804311c22974237848106ce2b9c4118ac5022a0b5423e82c115ea0f1c35a82db065a0fa420680ff090e1b7436d86c70df61b0c335838b10b6090432783a115e1216e08a8d4703891ad608a85f50be62b8c46f80250116121c0fe86dd19f21b1c12086b50b620fa419141c18086238452e846f0902) (ReplayFast.packedGroup 6 0x2c3c3ef8b2509362af408984b68fbf16e427286ef1b460e84173460d8ff21ff427c88c8896f184c4e086e9162e139424b85b916490e662f985f509160e642d688eb065612dc3ef890312862caa25bc399007e17cc2fa848b0b5a2b0430684b6928717cc2fa848b073216b42fb81290ae207f40b38241127235f456f44b782260e64195832f1aa60d1c47585f30bea122c2d68b110c261b6466e8dc7096e05ac0b2817f1b022c6c173849707422c9a25bc11313822c6c24b8a61164d0e66475848b15c60e6425b894b16561f7c56081130c2609840b38d0103a205ac0ea81208fbf2c442fc85f708fa11dc24d8499074e2c9c58d83a109f215f450044b7873223ac23b846f101a104a1cccae307d223ac24585f50be611dc2378943082616bc120803f096e126c34e8398896f00fc2fc847d08ee12dc5668ad707321a7424c83a7159e0e8427c87de896f00fc08a83998252184c36f84870d1e19bc6938399096e26c4566838715ad26c624c81291afa07f44d8838d0752052426082fa93632c343668ab2896f121c69386df0cde184c3478129096e35f40e181fd13622c3c5848b0d029213e40a689b6936317e42fb85f5071a0e2c4d884f90ff2155c5928d250a52286a4d8cb15162e34942ab87fc896f04a456d8acd159e2b5c1c684f90afa0ea44da84b4873304a424b84b715b62b34567838d09f20ea43fc82fb0aa20e6225bc1290bee17d46be81c303fa07542a3839b07162c3c584814909f2053425b87f892872b8c1f488eb0252252c5888b2b15be04543098d191a0a1a3c37a8d1f071a0e2c1d4894305f60bf417f834713620e8458d8497164d2b8e2458ac58c1a00fa409c1290bee17cc409494b891617d42f9894a9557098406a4aa18b9a244254cc4090655279e1a280e1019d22fe2cb88be91d704a44758d8d007d23ae47583bd007d0e961d2839491d71234245892b000e0c94204839508de0b4c164808d001a00244f388ea8f7b0d1419547bb963e261c58547b98bf217d43de87bb09ae1ee2546c12912f3146c24a48578252173a30cc48108de063c1b245cf85b21252233c331160d107632480f2820f17e42fa84770b2a11bc2078a15083a369c05b87f9087e17dc50d85e91356173c2a9855112f2283c05080a310ae236408380f30c32119a48cc92d09c912b617f85f70bea245425884ad12311946328811c918700fc4c3847708de103c46184109517344c0e14a898742281a4bdc97b15312a160898a0694d30d1c17e83a9104320846a948c78a36231a4fcc69d1a0a121c67b8da305ce0e8455989f9159929862fb85f50be6044c24386131b4634041738121074214a429589f3143d297635482ec949329142e68a48949f122c2d74a3f87421b72518c7230b49284e23e8477071e0e9a1c3cd271b460e841c3896905c90e1e1d08386941b0e9c04b4a0b8a4a281e6ce82e48d1b1c9c34649ff87d60e324fcc1db037d27de58483a1162927d600e86fa93e72c3c2e68b1093df2c6c2e68b1693db0b8c6d482ec8c9f2c543278b1a93d708cc2c849e9885610524f3c32900da277a4f2c1ad0a11277e15780fe938313e449684e2896f154c25b49bb8a36102c1cb49b78afa12da4dac2ff05f526ce2e087270d1126c627c84b50aa213ba4d7c33105ce0c844d6c39b07d20e5a4d1c1fd029126661d4839b0729265e22d80fe931f0a140d382d6931b28fc51e82d693172a3454582d68a5f15f42974989836614221eec0a507ba0f1a4c1c3ad05dd25de1bb82f88bbb35dc2ee4973860e1b5a4b8c39b07d20e2a4b7c38912d30bfc1d482fa92cb0c7c26d84f292c7128417c496187d2246a4a0c3bd1b1a0bec1ba894092bf0cc4173494185f6246c185894092b3180c48686b10dc11b062d985af055a1b02141c5b50b5a0a0c2e449578466163a4a9c3030dad25361718da502391b8617f86e092830fd42008484925b1ba4309491b8a3624aa48bc15d028d24062518900921b34dc17149058d520bc2480c15d11f3081c0a448f786ee1422479c1d50a8d23c635482ee91d333dc6eb48e789f212e2471c0e5019d2386287849709291c7e1f6871e8d5b1ab417146018c02237e1a582f0915f347c1c6483d86621bfa410c3e907191fc633f86888fd312346d647dd8afa14c236ec6dd090d095e3368cc683ef095c0fb425f86fa020a0fbc25f05ad04e60fb81388fb30b646d647d386060bba370c6e105f11cce0a8811c8e530ea41a382fc8e3f0c8c6aa86d28e37065c3454715829a051a386c6b106451c1e14685c88e030bfc1a382f88df701ec301862500711bde68181208ddb185c39c44f78b6e13dc26f46e381c20142370c347063d1b7669383888db70b6400346d786620b8a369c3ed07191b461a682f0820b044c6cd40d9820a0362318c1070c6119062108640884f041c21346c7846a358a35cc5f71ae116162f785848b0717bc2c140dd820a037206dc10501b5176e2f585da8bbb17ac2ee45d98bd617622c0c5ef0b010476089811c823f044c08f407d821201f2058c107016117062f685c08d0b1b4435c464d8da21932001c685000519be342866e8c431a14310463f8d8e18fa30fc6c70c3d198638086608cf31c5433c467f8e5219fa367c6fb0e0d18f637d863c8d971c3437646258e1a1892364c71f0dc5187638f861c834b1c6c0d2468f8e36)))) (q (q (ReplayFast.packedGroup 6 0x122c09485f70be617342cb8599164a15bc2b88987075207f45868d1515211c4e01383228baf338418d430d895a03242fc85f5090211dc19f830d03c2175c27389dc861b0cc418645d7895a12040648477067e175c1a3803f02520be417f87128f831f146ce47138902032423b833f0bf21f146cf460d8662367a186c4ad019212342fc85f5090211dc18687fd09ce0cfc4ee833b1b5a28ea2fec0c9025a2abc089839b140d0c3625680c9090211dc19f830d0baf139c6e0430d819204b455781130bf217dc186852b9606127426982ff1b3e1374223c1130dbe184c3088cdd024214ac172430d819204b4557848108ee0cfc08985f90bee125c57e830d09ba23ec4ed84b31b3d0c36064812d155e032424b89b115f904be097894e84f318640a3419987420b92096c0c90932126c256819915fa13e4096817995fa2c0c2fc85f70bea120423e8477143624542be830d160a261c57d83a70742280a096c0c9090211dc19f849b1606126457e84f904f20cec51d848b0bf217dc2fa85f309ba16e458385ad02f2032424c8afd09362c0c24581290bf217dc2f9857d0a4e1494582856f1426259c096892e84f317e42fb87e913b623ec3e28525096617f20ccc481019211dc19f8499093612b424585f90bee17d42f98199162a0cc40f0803f04f22c5c2e68b1b0b5a0d244ee89db1026154450989d0869317cc2fa848b0b5a0fa4273831b0d621b6440688a884f3122c09485f30bee15bc1d48481019211dc19f8499093611f44c383a7161227dc3e086dc83330cc40cc417982f224d20ccc4f90ff212040648477067e126424d848b025217e42fb85f30bd21fa44ed88fb0f8a08a425989a70c1a288c38989cf079e108c0cc8b250b0215bc38b8cc51392111c1a48616833308a42e685d7138209e40cc89b28e270e6c2fe460d8bf21f142fb871313b512b6064848b0bea17cc24084771602183458987c7163e12b424d833f163a0cc43f485b90fbe2c8a409c5f90bee276c29289ce8fd317e42fb85f513ba23fc25789e08fbf230c2d647c78c1a2c4c0648b010bf217dc2fa848108ee0cfc19884ad09362c742be87c713c223f44ed861309b212c466e892705c204b4295895c895b03245808331090211dc19f860d162617e42fb85f5156e127408986131a0233744af82e3073612b42a381d5020a047c26c84b313b518362fc85f709a60bfc24c8ab701922c041c3c33105c60c466d18113090d0326188860d156e044c3f483870bf217dc064849709a62c7417f8a88819318341888ab7022603240b58943162518363f483110fbe2c8c1c388eb08fa11dc24d8499074e18323f4c0c9024f049c16482d30fd205f23efc0c902d60c4424581290bea17cc2d7880d04820584569814b03fa051c6eb814d024e199c55b8d01023918362fc85f70bea2c7458983a10b72280c50284af1215032618888eb08ee11bc01f81670c1a1f7c197833b06520cac522835b0826278c064804e8fbf168c188803f090211dc1698009001a29141a28ab7010a05c4194881d06b601ec536460d862205944a5880d15a6063c08a85a3152a29b40118605801200345228ab7067605c437d45a3891a001a1cccd0102410e1e4758b0b062323ac0948399070e05ac18885a30b7213744db8b0d09361f7c55945a386220e1c0b583990b2a23ac24581290bee17cc3fe89f30ae207f43068b0d0b4613e426d8b090932059c49c824113f1168e1cc831111d616543fe89f310260e1c0b585f90bea1fd426f832f0c0a168a306c5f7025217cc24583990b2a23ac18887fd13e615c42b78813070e05ac2918497136e13e426f832f02ca0ca409d8cc512290c461c3816b073217e42fa831109f218343fa86d90d96352426f832f0b47059c195824107d2168a306c399062213e43fc85cd070e05ac09485b909ba1834592849b157a1f7e08986d90c2600fc6e38cdd05c6059417f817f05f21a561a38d808c1b13e43fc8597091604a42fb85f30ade0ea449c88af0fbd0c461cc8387091a183424b8499062216e455d81711b5a291a188c3990ffa173423b860d092e11f447583a709320e1c2fc85f506222c9455e83a10226280c30984db0d290c461cc848b025217cc2fb856f07520c44306849714c22a4649c8ad694c3122c09485f30bee15bc1d4849912721a7451f460d8732122c09485f70be62984291860d0b9a2c5c2b783a9062224e45674a61870e05ac1cc8b1509362ad4089816714c21ff42e68b17091604a42f985f70ade0ea412083110db22b3c6a482610b460fbc5484a61891604a42fb85f309b21fe42e68597162e07042b749b79612125c586409b8012038404d481391d61b2c24589b710262b324dbc1150db126d636584e2925b24e424581290be617dc2b783a9071a1afc68f86cb0fbe13921c3c48b158a0e1a3efc5f7025217cc245857103fa15bc1d485b90b3215dc56b849b0d3a34121c3c39911d61f7c197832b0b2a1f7c46489f30b9a04a41f489b5164a16e44968499157a044c2438387007d24b62fc85f5162e13e427087f5125926d624b849b162e2af44d8c1131287184c481cd010e6523263fc84d70ff91f7e2fc85f70fbe17343fe85b91192125c24c8abb0226184c6808cdd023a36fc17148c98ff213e42fb85f50c1a126c55a81130c26340466e812105ce07541cd85468fbf) (q (ReplayFast.packedGroup 6 0x132c58d41058192022c00981290bf217dc0a684cd066d03261a4803f05b20b840968009025a0b4c1648cf3095a078401f82d9020a004c094848d096e05c424a816704ca16ac064812b096629f41f68ab2825717e42fb812a896704a4009803f05b21254287816704ca145408284b307da19c44bd44b783c217dc49384b7096700fc16c80130252203424a8167159a145412084b3161d12de2fb892703c2041401f82d9002604a4406849502ce145412082650b5603241f68d35153a12ce2a98d7c891b0b4c16782c90582263401f82d9020a004c094849502ce09942d5848d145112b61988104891b0fb4064446788920a7c6c444479b8e1b921c3c4f90fe50cde58d815115810c4618882e6866b346436488e685c3004c546427984ca059a0bcc64701b5037606e86a30c2a191209bc03f0026215a045c137090211dc045833f03c2173400985f9025217dc26582ff020a19c40bc8abd12721b5c34e8d9c83c323240f040c98bf217d406489251266135c49841798226022c00985f9025217dc26582ff0c1a0412064c16b0bf217d466580c8826f022c08285f70bf204a400984cb026a0bfc1c38ab6826b00fc083c2d91a11022e01f8107130e004c16c8129026e04d40458b24826b04d44dc8179026e041c09a8013060e04142fb85f5090211dc58e85110a860cfc1cd833105c2078434c8da30b2e1ac42438001064105e6083810506621ff401f85f70bea120423b833f13c215441de89d2826f16e43fe803f020e261c09a85f90bea04dc27c85cd0fea1b6436589ab09bd04de01f8107026a0c1c1c185950bee17d423b846f0f7615f43fd8d191a0a1b2436784bb0a5e14b40a681d5073604dc569851f04f2074209bc1d50026076c55b800d026d04d601f8107130e2c5c09a8b150b721ff42e68b12826b00fc08382d9002604a40454107820e1f6401f410788ee1654237840f020e120423b8343020a04d45218021066a0c843e18ce0826b120423b8343020a0cc42fc87c313aa338c27c80211489041e2408477068604142fc85f505a60b3c16482c107d62c244c6833503c2165c4ee84f916150416580844715fa13e418385f90bee17d4240847d08ee0cfc0828b03062626f43dc8a0b137d04160828aaf03e22b2408a8b01088e2bf40098307090e184c6d1868f05c6239c19d814d026a28ea082c44715fa0c1c2fb85f5022605e45818107090e368c17182e509ba0e6c4798104820f05e45818113090211dc19f8b01088e2bf427c83070bf217d44ee8337140e17d42fb85f91436120423b833f13ba004c1cd83cf0a861444286850f020e2c1a0bcc1131602111c57e84f9060e148c24386131b461a3c17288e7096a14940a68178888f19c45578113002617e409485f709960bfc266814d0bea1b7c24386111b46047408f82e305ca075426d84dd0736151c50d8529160510564cf80b911390f2e004804c861b0ef4495427984c210541cb416f9a82019a096c6db007d04ae09689da819317e42fa89d68027123400980c90256001a093c2110149032600980c9098224a2064c013024e00fc064812902ca186417c412d8bee17d44f084d9124d040e09585a2802703242fc85f7095a119c27c80130206134c1988afc8207004c19882ff08ce004c26d84ad04f213e4186803f025a032424585f70bea2abc57e8113092e2c0c2fe84870dbe368c30882e502420e842948afb13fa0bcc1ca406d85fe367a009c4ad04f21ff423384e909f213f4186803f025a032424581290bee17d42f985e9090211bc0098447139a252447f89e10f920d94179806d045215bc4e988c50aa20f2c2218103053e2af42c187110e321cc416a85db02de12da009c279019217d4240847700260cfc4d44013895a119c13c87fd09d20c3406485f5090211dc237833f139a252447f836500d6004c41b446784f20c3401f80c9091604a42fc85f70bea17cc4fd84670ade0bcc269891515fa0cc422389dc88cf120406485f50bf209e418689fb007e04b423b8467067e277419887de88cf17e42fa844713ba17d42fb85f914361ff4064849d1356134c2a882f3141d111e0648349890211dc19f4279861a00fc09684ad019204a42fc85f7090211dc19f852b069212742698447066209e44e4444785fe12040648477067e122c09485f70bea17cc23e84d703c213a4223856f130e0bcc1d3894712461efc4e589c702c214942d787c7164d111e26c84d70902032423b833f03c21f042338b27088e2b02233c48b0bea17cc2d683e906361ac4406869d0db10d262958481019211dc19f84ad092e119c27c84d703c212cc1a489ee896712b423384f9092e136426b8481019211dc19f81e10a4600fc24585f50be6261c46189b70b5a2c6c2cb892c88cf119c2f985f5091616b41f4852b0902032423b833f061a0cc42fc87c50bad119e3fc84970a5612040648477067e0c3401f812d095a17e42fb84b313de119c3e0c0c90b9a165c55e89ab0226175a259c7f9092e12040648477067e17e42378987081e12cc58d83310b2e2752259c477019211bc4c3840f091604a42f985f70ade1fe4240833f0bf21fa42cb846788ce276c47d87c109660b8a3f4c5f913e20bcc489452b8a561f7e24b84ad01922bf40968aaf02260c3409486d91b8e36040bf81468a5703240968aaf022617e42fb852a8f8f) (ReplayFast.packedGroup 6 0x35d40ef45e9822a044c2aa8bb301da00dc000834f064613d4357817f1a82019403d8b5302f60054155814a8aab271408981150bd205340c785f70596057411e822f18ae052c25484a718a231741828113022a315c62c850709f2239c3d487f30dce155447845f7854a00dc2f4818f0beb05942f9c1af04fe00522f4c1150226063c01b814702860ce425189c502ca315c62c827f040e027400a81b3036213e43ae878f0b57003c3b44447888e239a2b3c15909461342290c1570cd612240a343399ade050a093c17302c9036e085810f024d00de085810f006e049c29040398216043413080cc806f00dc086810f001a025201bc39b08fe0b34088810d058e120c23c82d1057e043c08980370072148451580090096024c024832f03e605ac17383a715721a4419f86990a3e1b2c27285b9157e101c13185b28073044408681150ace1a4c51740378222120c23c8029006e036c01c834506760ce43aa4567801a04340878d58868314bc1734339821e1d94006810d0126048c007878881b700a4088810d090611e416d873d0e7e0d040198740807300dc0b5839b0072159c29084710222042c0868479021e044c08a87550e921d1c3a2833306722ab41958d2d0e9e09d411181dd0ce618e4323842701b61d6405b80b9071e1d4c13184128073000419782e70d32189401c856782260444085807b0a4e294201bc0290aa200da170c4a505c1154623c8483068900de088810d006e1e443a580330ed900de0888551006e00c43aa4551822204343b880350e8d002e086810f00160e6c269c0090129002e088810d0aa2002c26945518216043c29080a707520e2436280030a5214b62968a528a5f34bc1c5452d804a2b1c00e8a2f0a570b6c6d645298222042c293c18f00dd148608a81131549134e6a882e68983147c1ca41ad86ee06b46c142f989520be225bc3d70967114c01f44ad83622822246c08503560592242c56312ad12061ed859088cb118423184650b320a5c4d9447d877e145c1ca4477847a1ae2237c291043e1a22112c2250a4e160222ac455055a15b42f14387851a171a1bdc3d907ca02aa1a4c17b00fd0b861e282fc85af0f9c2c942d3880e0caa167c42d08620e5a164c051009606c404142c182ba08240a440138026263a0fbc0131281070600981f6826f004c1bd412980263612045c0130d8d01b60098d86807f004c242401585ae004e09b808b002a231c16982cf05920b04170801313162b3408a803f14ca008c305401385c20054094801301160b6c24a8515026e11bc160806d153a2c7c56d8115007e03fc0e08b17090e1b7c27c8d270cde04dc00a851515b6143c592808b118e17e42fb85f508fa11dc1d38d11119a280c500838b0a4e030c0e141c1802a04a4009808b05b6125428a806d05c22a7401f8a75004604dc56d81150a1e17e42fb84cb05fe344469b82e480db0054094801301160b6c24a850f026e16542fc85f703822c7456b811500da16ac0b3816902d605fc1a4864f099a19c40a6865115750d2604589c11a320cbc37a8695065101b600a81290026022c16d84950a1e04dc56b8115163a354c1958347065e01b458a89c11a3205ac37a816502fe3602036c0150252004c04582db092a143c09b8ad7022a17e42fb806c807f04a4009808b05b6005424a8349007d0706094801301160b6c00a8495007e07041a4c9c506b616ac6a941c1826e07041708a8114aa008c1a48acf0ce21a74305434983820e8409b82c105c211bc07f808b15a60b6c2fc85f709f215f43f98a010dba0ea404641c1874217d400a85f3038209042d883e90716347c08a8d0483830054094801301160b6c24a81c10b560cac04582db11c9070600a85f50be616c41f481c106920e84545434981160b6c0ed8d09156d07062fa80150be616c41f4803f022a04a41a481c105f90d262fa80150be616c41f4816902fe0d1c08a8d19090e35f437a8d2709ea0cde2ab838c85c3005404585f50be6103440f41378116005416d80130252355a09ac32f01930d1c194401581160b6c0038015059204a40b2814705a604943e6401581160b6c09482d30592001c00a80090192059c0be812504220522064c08b026e0b6c00380150a3e0024240847708de098420987bc802b022c16d80070012005401f808b05b6001c00981290bf217dc2f9848108fa11dc1a28329019215cc17d813b099a0c4a064c137059e003400981290bf217dc169856705e60524265815e802b022c09b82db05920b04170816704ce005429088e51531005604582db000e063c09a80090d3a032400a8a49066e29b400e8604866f1a7406485cd14ea2af40b8801d06761bea170c08b05b633d400341f1882a23520f0c0bb111d04b649e893f0b2e24ea095c5330716349c384411785ca369408f40c98bf217dc16982cf05920b0459180c9022a044c56f8d6d03e224e43388b2716562c6c2be8386819300fc04582db0c160324197832906b629e400e8dad1495032600981290bf217dc0648b1b00db01b4265410582d60592064c03f095604a406483bd1b1e0bea064c08b007e2c8c0948b110db2121c4e08dc71a4e05ac0b2817f14d23602045c12d0192022c16982cf05920b04082800d1ad90416064808b0012292c256811702e204ac082894c825703240458013025217e42fb82ff060e))) (q (ReplayFast.packedGroup 6 0x45408981df022604541dd8c070752000438f85aa87770ea408a811303fa000422a83e90aaa317c1ec838d18aa10241dd8c5318ba11bc19186af0e1613f42ad43d98d7e1ac435e86f5022a044c1d484550aaa317c1f483c3006e018c0bf8c590bd2314c1fd8137068e0d544a7803f0766317209bc32905f20f6409b45e980020d3c191455587d204540898001081a102c6298c55071a316435f834f0e19115608a8113007611541a48c5e88ab115401d88e28a0b35541c6445587860454089850508aa314a282c3a903fa045408980371aa60d540318347007e31640bf83b30aaa317222ac59508aa0454089850507d616ae1de8c548aab17344a7855b0e1e1be2282c3a90226000408a87ef08de0c8c3598d1f071a31541dd8c5d09fb173462c446f822a044c0efc34f18b10696089811516a62ecc01d81df00f61d24061875a81af04540898bb301ae12a417e835903490d2613280d4859309540b341a5822a044c62984a905fa0d1c17d82ff0dae0cc4094c6990d62365a06bc4a905fa0bec1ba836501ae045408984a905fa0bec1ba8037064a018c62c817f030e06341a48129007e0fe462f85e5022a044c5d9808305922d4c03d87610b9a0692164c00905910d26089811518b212a417e834705f60dd417f8bb300020c2c1f28c570a0a360437e86f30c5e1a3c03384f90b56239a06bc115022612a417e834705f60dd417f8bb3006e000406b832b065e3164031817f05c61a5c6a086f500ce0d2401f830b06f7360462b43498226045419e807b16a50b5e08a81130dea253c0d2c21b18b9018e254806282db0594150822f0be5035e25482fd05f60dd41b24063828e08bc0b482a1008b17d40b4403b822a044c02280a30076018c62880cb89520bf201dc0d707d201142aa845b007606ca031c06301961ebc06b83e9008a0aac08a811302da086c0518c5d0bce1f3c1d687db18aa167448d8c5e82db018c06587af01ae0fa408a811308ae11743e787db0b3a317c2da851b0a2a31541d68c5c81af03b408a81130aaa2ecc62c81a518a605b40bf80d6849f173462f41b388b6010c1b284a906ea028c17d41a580c6069401d845b0fa106960008115022615545d980ed00c6032c0b4817f00d218bc37e80450556316422880ff0436103462e894f18bd018e0898115006e155462c8bb3068e0d3c1a88c5318a2354c19482f90952114409b83d905f901160898115006e155462c8bb301da069402283e901ae05fc0b68c5300c60d1c1a8832918a20be41bd813680c704540898555034a035c0c689df008a03b45d98c5907d205fc0b68c53081a179462f840918aa032c00080690c5a18bc68f86fd071a253c1d48c5d0156129c2bc85730a1a052411f806305ad05b6000834f064618a403440d7819605a2022c1a50196044c08a855518b22ecc01d8c53069e01143d787d10f4605a41488113022a00dc2aa8c59176600ec629834f019603b4000817f030e06344ef8069016e18bc37e84f50b96167462f824f0b621a040b3828d0cf2005410e81fe808b044c08a855518b22ecc0d2803b18a60d3c06580ed0002010c1b284a902960dd40bf818d05f601a41d483c5077a18b43178c5d0bce315468f86fd129e0e2462f85b50a1e0e8462d403b819604540898555176603b400082db02ce05a41958d5302d605fc4ef832f068e01a4313800701a6188c02280d700762d4a065c113022a00dc2aa8c59176603b400082a502da069407f80cb04a6099462f81b318a60cac6a98373068e0d9c254814b029205fc0c38069002a18bc11d86fd0156253c1e28c5c8367045408982a50aaa05b40d280ff04ca317c0658c59176603b40008315069e06cc62a83eb06461f4435780431a8212a40a5817f00d106ce0898115006e155462c8bb3069e0c540b681a5054a03fc13285e518be094c06581b3077e0ef462e8043057317343ed41b3815624ac247814b0292061c11d8014834b044c08a855518b22ecc22d845708a211746a98c53069e1f6c3e887cf0f46155c62e84a70af2145428b8c5f07d631520b6c113022a00dc2aa8c59176603b4000816d02fe05840d2845b08a2354c629834f00d21e4c6a0862f0d5e1bf44b241a5830e0a944ef8253040e00520b6c113022a155462c8bb302ca05b4236845b08a211746a98c53069e1f6c3cb84e913121f520b6c27f054a044c08a80370aaa316407f8907040e086c62f85e50be6005462e81470366173425187f7018f13e462b40638226045462c846f022a044c0ad814d0aaa2ecc0768aa7154600041a48b5300fe01ec2f48269057205fc09d80630ea2189c31782910c36031c00b85950442092c33e832d09fa05b40d242b985721554089811502c60a34145875f0e8e17dc4838c0701fe0304228875a8bef044c08a8c5f0b3616643ad876108a217922f4c15b02ba00dc00a817d0b7706340b1434982b6057401b834888df056c0ae8555006e077c1a4cd73002a05ec0b341df822604545d98b5300fe01ec3a940c7822a044c37e86ef02b605742aa803703be059c0b584e5065e11bc195816908a206344ef8015018e0d24146817b0ef21d7c0198b5288df0454089833118a5077e0b38113022a317c2dc8c5b0b32166c2dd84a302b605745538aa3006e17a462982db02d224740bf818d0276004c2f084f10f561e8427e821f08de) (q (ReplayFast.packedGroup 6 0x50c01d81250ab21244003406180c21dfc16b874880c316ac3a680610ead16ae02d82d70f2d156601b803b02ee05cc00a82a10295155607580968aa7059c0b4817702e613f60c6801489d72f345e2834b178d120618189ec88f71bd4375446f86020b8a22cc3a1068111562cc859d0fd90f661ec84550f3613b43ea445589d2139c3cb440186060bb21fac46906890f663ed87f709d61e721e5c2a91add0f0e1588268877716c41bdc5b50a1e17221a4c2db000d0cf622b89de85af017c02e877c85731a342e0428184ca034a13fc16702ca0a8c0d4801484bf0c1c1714103807605dc0818067027106b619e8018820700ec2448103029106961818c9281030034099407982ee059a028c0510091019e006803a80a3097c028404d88b2179201dc113022a020401d84a7029631640a4814d057206340c3817f123e2ecc01b81a500ce01e403d8b53009a0cbc13f82e30d2e1b2437a81ad0092059c14082d6867b188434f404d82260454040803b094e247c5d9814b02fe0ae40a4814d034a019c03d8b5300f2013437981ad079501360898115010200ec253891f1766052c0bf82b9029205340d2806700f62d4c03c8c59031a061c01b868f04fe01340bd82d7802a0b044738c5684ff044c08a80810076129c48f8bb3029605fc15c8149029a0694033807b00122d4a0d6c113022a020401d84a70296316415c818d030e05fc01b817b002a0b041bd40678002019c00c861b0c4d069608a811300760c0c62882ff01af129c1e282fa818f0c0c171403b80760454089818f176631640c6818718ba020401b80c701ae09a40d281ad0b9a128c62f814902ba005412a816702f62d4c03f807b0ea2155c3ac426988b2179a0d6c1a50076031c0d68113022a315c06b808104d209fc3d24269822a044c62e8c590aae13e43f141a581ae09fc3f240d7818e00ec089811518b206340c38c5d010200dc22985e701ae0b6425482f3029209a462f81a505ae315c0d684f90f521fdc2a987f285af057400a825511ee059c265828d149d09a608a8113018e035c16c803b0572063c5d98c5902fe3174000894f0dfa18bc033807b1b5a2d4a06bc3a900760ae4089811518b2063c0bf8c5d18a2035c17889c318bd031e01d82b90226045462c818d02fe317404087a30e8609a416b8c5104fe373417887cf0d4a371c27a85530fae069425180c6834b0f6c0d242d780760ae404087a3022a044c0c68c5d09520be40a482fd0786179c3ed85530fae132411e848085730454089818f1766316401b8347069e0d446298c51049712a409bc2fd078604da0d2c149047a1204470858e8077044c08a8c5d0496044c08a80811ab6314413f81a505e21a946a486b1007600dc000814302d205940228c590482096c153825d180e317c2e68dbd0f0a169462983e901760cac32b877a84ff020401d8834834b044c08a80811ab6314401d83470f960692125c0810076050c0dcc23b0149020601b80810076063c29382070372051c02282a1138906e609f816503be0ce40d8801481df128c4704081822604540408c51176631641a8821b18ba081c10b80ef007600dc0dc87cf075a3154134851b04961b040b48167030e0a3400a42698226045462c8c5d18be178415c424b8e86246c20083f504ca101c0468d7e8373044c08a808118a22ecc62c83510436317410380ef03fa00ec02181b918aa0eb43c082f11a721a9c1f4870f0656156c2e68c5f0692301c05d80c30ee61ec432b806d0453061c0b241b9822a044c04080430436081c10b80ef007600dc0dc81df02fe08a40b3828b019a301c125824f880e246a125c113022a316462e803b18be17842e687850ef602e43db4229858a044c08a808118a22ecc62c835104363174103821700760904129806d04aa301c62f85e105ae173438e87850ef602ec2d241df82d209fc0b241b9802a061c0b48045028e123c6dd8839125503ce12980e3019903be0898115010231445d98001075206e417886a50c56371c0ef817f030e063409d806900ce31646e684f50346112414f80ef022604546038aa7154600dc07982070142192c32680150cfe09a41298249056e1e1c113876283bf044c08a808118a20ea40dc82f10d4e1c3c0ef822908a6347c021836702d20dcc0b282a1065609fc1f4838d18aa102441c4229822a044c5d9803b0efe1e5c3ed805b0eae3164274865b0fa9077e1d481fd022604542e5856d0ab631720dcc113022a020462881a597660d4462c40ef8752044c08a808118a207f410d8c5d01de06941a382f10d4e1c3c2ad8c5901ae093a0d2c113022a314408a8113176600ec62c835105e21e5c3bf86a700b61c3c3ab855b09d21f541c081b90a1103be0898115043631741038217075202046288bb303fa2a9c5518037000205fc0c3813b002a3164134835105e237342ac86a50c56371c0348067129e03bc0d18c5f04aa035c3d7878b049608a43f840d78086114c1b3847b06e60b4c1e34081822a044c5d9803701ae0f0c1dd8c0703be314c0318187031a04dc1aa8455040e028400a83d906560cf421b84310102069413e809688ab044c08a81df18a600dc1e1813706aa0ea41f484550d7a0e3462a83af07e600fa22ac113022a077c6298037078604dc1aa834700c631640bf82d718be0fe41ecc3b5007d04de09b8d5283bf) (ReplayFast.packedGroup 6 0x43c42780b9109104b623c82c70b2a171c088810b021a120c168810f10e607c4317882d10a204b41b781a3033e266c4768d83098e00444bf436f821a222423c82c70b2a171c4cf842904f6042c45b8449053e043c4288111105a17ac080848305a20f2416a873b0e3235342a784c51336360c25584e9133a130c4bf836f07a60da2274c479058e16542e3899f021e21441ea85b90b09131608082d50e0a043c4288111105a11fc16683710aa60da425583d50b2226721e4c10b116e112414f810f10a2044441685eb08fe0b340808227044208ac11188ed12d626744ad820113360dc426285910c0a153c2b189931a9a26541e486ec898b12ac264850312fe1c0c1e986168403120c16884c51b0504b623c82c70b2a171c085810d10e607c4317848305a214244cd84e9025a11e416385950b8e07c4317848305a214244cd8111105a068c2e6810b116e0434444899f04f60a7c08788510bd6040400788ed027625ac110832d0cea0802321c3c5043602a20f8c10b021a16742cc81f08c5f042c086859703c3078445e462d87be00fa313c2b1094e179a311c1a702f91496128816682070dd408143cf879e14942c04615885e03aa302c2390a7a164a2fec1b1010915de01180028aa3009c38f437585f60dd417e42eb9b560baa1b9c32b06e6354a269c6c90ca512de1a78cea86471adc19143b184c2059a0c8c2db121d06260c8818900290e8e0e8822d03a50bde235846d05fa224417b4325804e0d2c46f8cdf1b790b3e1b9851b059e146c48d84b7072d071e1d183b1072500ae36c8dc71b010006000847908e200ac1c18411081e04340858265019906b60b8811c8073042c08780a6801705fc4a7400180560004294800b007217f4085810d021e0fa40668241035a025c1cd838b0d8a19bc3028dd6835b002c086810b019a090401c85fd021e07540e1866d1a4e15dc1c6400180020c940d6400b801600740118a268017289400f8a4c8003071c194832f00160004533801d1482154426982e68aa31a6c68f802b07d20e2c269c39b021a043c2694459860e05444a6400186520cbc000861319ba097a005c10b021e02940fe86150aa2116423c847100560e0c16d810b021a043c00083e90946084447080a708260ea4066838d04821aec68a8cdd001515de1d480a68aa30444085807100560fa42a8801d0046289c01c8a2f0216043408780cd0482029405381fd075215da2a8c02b021604341f48a2514e6007c526840d14ee033412084a314d6173448883a9075a0bf452c445988b21544194445986520cbc088810d0d2614a4015838308fe11e41d382cd021a0b1c087845914de008c3118a9688b300ac1f484588c4700e430cc1fb012d1856085810f043602922feca2f003a294a0e3c111021601c2015c1110216185403881c70c2a18a43118001068e00ac519830319a100ae0e38325003e071c30a862908fe120c18785fd005518560e38615003e007431346158c46071c51280230c2900b630c8ae480570444086802d106200ac44946298222042c1ad80708c4f298c2048a4c8c4b090406646238a56071a30ec2db1b5d18662048a828c2b0b3416382d1057e26342048a268bfb17f4204830315c917f61818a82838f14a4088810b021a071c52f801d004628e45438693155a033401c8241158e0024088810d021e01240b585f703aa024a0d6c111021a06b22fbc6f70385071e2948111021a00840128a25035a06fe2418479067d06b6004804a800b0c0c00241198216043c49b40558b722462002c009000900be05886370d150016088810b000a203c30a88b30bee003c451813b114e01bc5128057059a0b1c16882bf001a28ac01b810d021e0462002c5f7005e1864002800f057e0b4416682c7001a28ac01b810d021e015408ccd450006195434f85fc800b00bc30a800d0bee00140888827105204644128d2d106610941e881ad038e28ba0d6c2bf05a20b341638a2b037e19a4333861d1a020064090822704ee25f4321863701610466006810d021e075404b839b023206b41724119857e0b4416682c7145604440a681511482128c0a3811902c2206a2fbc10f021a211c085884d0c32185406d8a2f0bee0fa405383a90aee28f41de8a3305de23a435346198216043412080b9019a289a30ac10b021e181202ac0550a522892302c1fd014917f6172811f0bf30e6c0ea80968bef043c085884d021a033c42980bb144d00be088810d021e200c423800f10ee00bc09d810f02160292017c10d02162194088880300de21fc02d8a24805b0444086802d005e200a2fac231029117a611a822d02911486183857d05ca148425d413982ee04e22d5c3ef071915661a6896c8aa7068c1b8850281eb016c14d80f4877308ac2c042a58a3e15640e982a501fe0ee42a945598a3e0aac05180ff0aa7114449543df87be0f5c17d45219b461b9a267c4a3099d13ae0d380148103085c0a5406781c2033201dc03b00ce00dc2a9866b0076019c04080370aa6122447c42d78cd60052081c31305f50206040818d030e00ec01b81570276040c00a41f589d604ce099834f06a2323a099cca1069a3252092c2b308ba03fa040c16900cf00ec01b8125030e06340b08067002a040c13e813b0101019e01d815700ce07d40994125807614840b2803b006e05dc0b980150542))))) (q (q (q (ReplayFast.packedGroup 6 0x1704396861707a20f341ea886710d221bc29e82b510be21cc111846481bf043401780bd0186042c060876b058e11e42e3850f01be150424a40df805e02f406180c1021a042c3b5810f0a6a025a05fc02f017a030c086810b01821dac0878471058e11e415f843d087e21a443985e70bca15942b484950b66172429f8541012d004601780bd01860304085810d02221ffc0878843017e004443240bf8216043408887ff021e210c211800f10b902f6017810b021a02f443180bf006e182a05ec0df08f20b1c1bd8111021a00bc05d880109b2222c1b881a30216037c43985eb017a11041e4812d020207842d8841f164213e458c80f5098608ac1ea83690c2e16fc38b858481eb044408688010022003c44284c910e903c616384790775037e086802f0176120c16880df0a12222a06fc02f0176043406f887d0222200422083c908e20b1c23c82bf0bce1794078854f0a2a130c1ea8123083e223c2e4852307721c4432480f481bf00bc05d8471057e179c2f2854f0a2a03c426181230c4e037a091c02f07920f541158111021a02ec40083710be2110408082c708f2185c38b85810a4617242d940f18216043c2b082b50151037e086876f058e11e420f841b111e221c29a85c8817b0444086802f017620041e4829b053221f4441800f027621d2017c0bd09060b4409e810f017a214406f899d07aa08ac11287b5021a2224088882d021622dc1668101058e11e416880f1082a171c2e4850f03e200bc13a827712b624842a0800f11da048c6b2815e83e3043c4288111105a042c45b829b053224ec4b5800f027623b2017c1a3005d03c60d183d5045609ec0f880f1005d07c621483710c61037e11280bd021e21440868889022220b408588b7025a11fc1668101058e11e40f880df044e088411188ed12d6256c1008561133621cc1b88449053e17242c78477082a153c4bf842907a6119a14fc10f10a20434444810b116e0404291853d0a72264c20a842507a20ae2112c0bd09060b442f8813d8a12266a06fc0bd021e2144088882d01be003c47640df817a08940f880df025a04f2112c10b116e043414f829910e615844b541f1821a02f4444810b116e0b1c23c827504f6256c2a68414827b043c428810d11120444416810b116e11fc08082b70d1218e4393801112fe11dc09e899307a202c209ec5230a6e105421485c081bf0444416819f034623b4100899a817b04b4088810b020204340f8813d017209bc40a80bd08be118c23083d1079a0f4c1ea88cb119e23044698225056a21cc06f836f05aa067c0d188a5084623421b7c47f0216089c11188a5116214f423b40df88fe0b34085873b0e5e176c2a7858f0a4614dc06f42b588e20afc2af85e6844b042c0868291052e22d42b08872817b042c09e80b9022220540f880bd001e229205ec10b027a02e4088881503e204b4080810d058e11e411280bd056a08841158223116a234c458820111a20dc42b088730956153c2b188cf0886176c39c861706de153629c85c88957042c08680b90ac221cc088881506e209bc23f82cd02022aa42c8895706de23542d884ab0a462ca42e0872b0e5a153430b85d50aa5158623882bf0ac2179a05ec13d0172042c05e8293052222ac09d88b48a0711c415f85e70ada179205ec13d01720444085881509060b4405e81a30a12234206fc5c111a902f609e80b9021607c408888150202089413782b70022191c05e803701be2432211c48305a2131c6c14225821617c42f788d10402234a09ec10d058e11e40878225113a172409e85390a6e025a09ec479058e0434112889d0b8e1724287810b10d60a5408888090eee07c424182d11136108c6c188990b0616f413588810a821254281813d02d116f608681111012068c1ea822b0bde148c2388101057e0b5438c85bd0771160e0868225113a11e4163837b86f6171a274c50f0b69108e0868479058e171c2e4850f0eee16d41e7c471057e24742f34225821604344358295022220240f8848304e2108c44d822b07aa089427484ab079e16dc2d883d5045617b42388101057e0b5438c85830b7b153c2f344e9845617b408681111012040424182d11b0622640d182b70c7213a22b6c5150b6513a61ea822b016108962f6810d02222024085886b025a11c4080848305a20afc11285e310e6112427484ab1b0622640d184f90bb913a6085810d10d611242f681111012040426c889903460dc416a83690e3216f42c244d989060b4428442258bda043408888090202120c2a782250956160c38c82d5079f066c0d1887b13122262112c54f025a17b40868111101211fc0858101090611e41688d831632226427c81a3095e136416a887910f61cec38c85d90b020f3c11288730a46225c4408687074e14640e9856d0d69108e13885ed0b6e042c086886b052a044440481f1025a11fc166810109060b4427485b110e618146c185910b262c6444c854f0a4613e40d185d90e6a1cec39382d50b82088c21188810a7a225a302c10d02222024008800f112a132443c4503801e21e2274c5b708fe11c416682bf09d2178c2c7850f0b6513a6085810f0ac2157c05444c588e20afc2f244c38216043445d80bb11190786085810d03c10f26085810d021e211405d884a825b165423882bf0bca04b21b7c0b9085223520f8c10b021a) (q (ReplayFast.packedGroup 6 0x11bc20ac4db09710f6e0ba816687ab11344f443d18752032a1e7c3bd05f50f360708094850b0944142816687930c1c0a881168093043408880488037047c00d861f0ca90eee142827d02cd0ee60f28014876f0ac42b842f786b20edc17b4399891612241cc43af8c2205fc38a811e87330ebc1ef8394814302cc0508149029606a40af439182a214821bdcd5306e612ca0dcc207037205221b8c10f021a024a134c69f0d3619bc3678cc704d214c21b7c1ab01050d0e1d7830b02590cfe15885e48673184433782f0864f076c178431f8a5e0b92113c22707150c6e32a866d05e30bc408f412b83b604ac173869f062f1844337812110461b32095c32f06560fa41c5812b0d7613741cc42f1829a268c66342d580760b4e10881ce859f009c30542c186160ed417d42b9885610c419542b786620c6a04cc009013104160828120856b02bc00d42a785e20d1c410429f8226121c6d1829786060b92148c40705a60b3c6a9428f885600fa13dc319071509de13081d084eb094400a426d86620c42135c1131a0a1b7c18886cf0c2214cc26e812084d307f42bd8574849b05ec164422b88260042113c3e9065e0caa112c1151b25088e012855883ef12840fb40a9852202a210fc1150aed08060898d4483e3063419c41e18bfa1232031c0631ab5049e0c3812681bb127c06e40c3893e030a0d1c51f125505e600486e282af127c16041558932159a09ec2b10bcd0176153805c825b12a417d412387b61212080c51f03a503d621c828e81e30c1c17240df8292052c0ab815509f903461288188818310642348416817f129c10d814a817b146410a81ce815309ac10f860e80bb16a422785e480ab16cc2d8851504d1013e1a38cea806717342ad402f890611e416d833e80231b0c05e804f02160434068801100662a1c054802f022202fc53d8693144e00840608a9f0b6616dc27286ef19ce0c8418f805d100a20ac210829500a901761a3810b00ba1f2c52640c1821604340688011006602a401b89190b2a02f4085810d01a2004401980a908e20afc2f280f080ab09bc02a40bf817a013c085810d01a2004401980a902220b1c23c810f017e172454b85b3153e16e4272883710aa1bc4308800f023902fe008810b021a034402780bf0b662a7c05e8033150e02a406080df09ca03c626a85970b32261206fc04f017e16cc26240dd892e161c26540c3892e161c26640c18dde1bc46d1861112be0b8c090839b03aa152c24b8307151d02fe085810d01a200440198a870152043c2db84e50dde1bc46d1861112be17e409040bd88f200cc241833e80eb14141904055849a05e4341404f82160434068801100662a1c054803708e20b3408882c7090611e416882bf0a122a4c0278a9b0bce0eec2e38a9f0b9a015454b851113160fac44f89a113b2285c50c883f04de0d0c214802919c6009406e40558216043406880111536173401980a9005e288401b847f059a044429185b900aa163c4508a1d143221044d2826d0062287c27d857f0c81013e549848305a2142401b8471059a0b1c23c82bf0a2a143428b85c7153e179454b898b0b720fac50a8a1909ce175a019c10b021a03440088037058e11e46a9816902ce0d1c195817f02d60cbc01985c9152e013c03a851500aa2a7a03ac10b021a03440088a93006e11c41638479057e2a6c2f3812f07762a7a027c10b021a034400885b3153e00dc02a403395260cbc0b3816b02d205fc1a382db08e2120c0c78367095200cc24a8497151e13e46c0847b09c500ce01b850f0a1a2a7c0978a9a805f0044085810d01a200bc027803300ea0b6c23c82c70b922a4c27c83cf151d01d6085810d01a2004405486c300e902a61988a8680eb00cc2db8037123100ce027803308e20afc05e404f81e200ce008810b021a034423882bf153e00cc2f2804f0b36166446b404f917e22da019c10b021a03440088a9f08f20b1c2e38471057e235445e859d0bca236a017c0110216043406882c7090611e4168802f0b8e2a7c28488b911a2166c46c402f81e200bc0548011021604340688471057e179c28a83911526042c088848305a2142440b85cb021a13bc37986e909be1384197803302d6013c513402f81520044085810d01a20b1c23c80bf0776120c1688509068e04440858817018222b403a802e8183042c088881711a2172c0bf8a93068e044408684f10de61ba426f84e1065e00cc18b816b064e013c5a340bf88e20afc2db80be8153042c086848305a202a4284886c8153042c086886b10c603440088471057e02a4438859b153e02fe2d880bd8ada179a054c10b021a03440088a9309f22a3c3b582c708f2171c2e483cf077500be02f8a4c8023042c0878471057e02fc00885e70ad215ac0544011817e043401780bd0186042c060801110da04b4163847907762c8427c84a3163102fe05f810d005e02f40618111021603043ff801110da0dc40d185f10ed6043c421812d08fe0b34163847901be1724438841f04e203d443985b1052e2c8427c8b1902020f341e983d510d22194437858f097a157424a41018216043c086884308fe040433283690e62088411585db10c221bc2a7895681eb11e416385c90a05037e05f810d005e02f40618111021603043ff801110da0dc40d185f1021e210c09681010a46037c438841f04e2) (ReplayFast.packedGroup 6 0xb4a05cc03b005209641288037027600d60c38015040606e405c8034827700ec014825904a200dc10880a502ea08ec09d400f8076003c228844b130104ee2f9827e81bf00ec12c8251006e049c00a8203007609641288037024e00540f180350076094401b80de822b004c20d4029807605a40c6802882130a3429240f58b72304a075c03b03c6080c02d40b9840a08dc05240a9850a072a044c413085a0ca2043c20503ca072a014c0370422061c0e981cb091e17a4054400f80760844007803b005200d448f405f8a3e073a014c0890052003c01d8037050a0622018c25902d100a60a18235007600dc0b482590089003e01d800f010e00a40f4805e8053003c01d81ef010e016c01480370076096400a800f010e00c40b081e31a3a00ec24581ce810f00a401882a9006e00ec00780790107081400a407984a201e202fc2510395016e0e5803a806b123c0e7400f8076084402f805b006200a401d8037022604543d380830f060a6405c825102c200543ca821d010e19ec33b86591aea003c3cf827303b9003e10e8113046e08e411a87670fd61e340a9800f095e00d205cc0830f0600ec555805f00521ecc01d80370226074c0e585190a3a17843f78089002a0a1c144877508aa02e460b408380be00a401d80370106072c04480a983d60052044c1e50075020e01d805f0f4e00c4014803702260984128833d13be049400a89010fc211b422d87ef0156360c3e88557047e1f9c2b984e71909017e0c6803080b700c40c6805b0eb6067c3c6803103361e540b0803b006e022c09d81ca80b7196c3f3819d03421e543c6803102c200ec01b813b031a022c0e540318f3200c40cb8195006b1f9c32d875a80631e640418029007600dc018875b00be1e0c02d81830cbe19e401a825104b2005404387a7045e08c43c6800f0ecd021e10e811503fd00d63cc808300621d6c02f878300b6060c32e867f010e0424014807d006e04543d980350eea02a407a87ed0bda09c4196821d01120052054c28b02c5022608a87990106017c3c180310eb6016c0c1865d0cfe1ecc01a87750cc2021c084807d01d61e9c3d980f50fda17b413880a9065a1e7c11080890ecd03ae106803a80bf1e64018875b02d2020c014803b006e0454130825104b2005407f821d040a116c3d387d103fe017c33d86610305020e01d829d05260a6c3f787b30f060984092407d9a9e00ea018c03b1a9e00a40b28031010500d605c826f049100c623a837d07021f0c3f384d7070e1fb2014c03b030e00a43ad81b502e900a60c38799058a064c01d81850f1a06bc0db87950ace1f9c03e878300b60a6c0c186630c661a8c0148031006a1dd43e1843701d506160a68187007605d6108814280fb061c3cc82bd00760a9409280ff0fde10ec22d845702ea1f443f0807d0ee905d623482c502ea03aa03ec36d0326044c02f829d09da061433186610c661a1439b807d06a6177c01883ad0f2a05cc5dc42298a320854253857882eb05d4114456784c2058a030c65b00c1159628883968863123c1958397125610c41eb837a8643008419983208ac70c244bb84ca844f0e84113456183f22162028c0e100a1138e24f84e288cf044c2334463804a118a2afc2db1ad50c2e250830a8a63125c298455d85ba25e2160c4a10581156e11b81fa8ab303b406a455380122e5a2a8c02317cd153e09a82e281df0b6c0774539894614e2095c3a1025515361d081db06721262113c6c50d3e089a2a4c2d9123914fe1ad82fc81931aa4064453d8482271229cc529031e271436a816504ba05742f9427b890e09ec305452f87d614bc4af4537875a0e22299c3ad154114c628685870a8514860a681428a0b0eb4281c34b0aa104c61a581308a0317342cf44ff804a00745b344fd87da1c4a237c50d0b0e11ba1b4c2b30bcd0b5e27f85010ba617441b4413982720b5a027c4871a4e1b4c1f68027009d13ee013802317c5139661c8025175d10f60ea843d0a9112161d0848488df1294237404f8752013c17e431f87de0c7a115c2bf08f20b1c133822a896f009425b400b868e002a185c30b0b12132a23bc4770add138e2c380dd09a206dc47b44e1873e0e741b444df9a0a1c3c01944dd9a16184a26cc50d09b1136e00f8023167513662c3854889ab17a4009446f8aea15bc23782fc898b10d41a244c38a52063c03144bd8562013225cc10f08f20b1c08682cd08fe0e9c30c4421867605c421044b39b46339c37082e28887110c6eb427b9b46349c13d82e68963044c30544ab881a0caa24dc01f166905061f68140844f089c17344998d8a1a7c242448d9b46349c242c96f05c911ee2db854688ef15d4237c2ad0099119e0b889f488cb009c1f68ce48647009c1a685770645118e1a689750da10a0e245828288c3118c24c846088c7303c24b8c1288c3126c624445f9872125c61a444f868e36ca224c01d174501966a080648887031431f866c888310346a9443f9b3a11ba064c32f01920bb221ec57b097510e635586c5054d05b62948489031e247c36a816d138910ae1d0842983b609aa212c18f017d108e0a3814b045e057a18fc3a1063d108624386d90c26368c3658d0105c6138c258811c883f086c0a444158e661054171441b84c6059a20cc9b50d310d066a9832907d20cbc1a044178602340466e868f023a))) (q (ReplayFast.packedGroup 6 0xb408c8acb000a354c00083e9005f042c08780a7075200d2002c02d007228bc088810d00fa2b0c002804b00921a4c017407d805a2b1c2948a53004a042c08781191596029c11083a900fa29fa01cc02d0222042c01c852714a500e604a83e9005a2b1c085810f027a29fc01c8220827b02541f4802d158e11c40858479021e02dc20880398072029a04ac02d158e0444085810f046229fc29380a714a60ea404a811915961b4c35f86b115a202ee1a784fc812b042c01681110a4e294c1188a7f158e11c42418ac306c20d3403d8111021604344038811017620ea03ec3ed0069018668f815280a7333c0924039875200b408c84631585001623f848305d2001201ac273071900161878004805b00e403e81190216043c052821b03fa042c0868061012a2a0c31281fd012a2a0c0298af3070611c4088810b09060afc11883e9005a102c1b08af70bc62bb411185cd0f5a00d204ac023012a014c120824700222bdc1f4840704722b8204acdd7018219b2030c1110216149c52c403980fa0184085810f014a00e41c781fd0002043404b81d50182095a030c1bb058e0afc008823104ce018403e891b077e146c16e847108f20afc251849511c2179c141406180fa046403082bf058e06ec008823104ce146c1cb839b12360ea417786a119ba0184172407d80fa0ba413a407d812a09c40dd810b021a043c13a82d9014a029c254826f03fa0ea403e839b07121b143378dd704820334115850f0a6a1b0203ec4a905b201f40dd847102160434168810f012e0754663866d1a4e0e341f480cf045635a428784970a82108c09e85ac84eb11fc238810b021e00e4052821b078d09ce00186c484e32b9416c8007012a01f4166811102160b1c16882bf001226342938a6300f60afc16682c705a226345588111090611e40be8345067605c440e4095837611fc23c83a7021a043c04a800d097108ae238822a84df042c087864284931ac40bb423994b206cc576422384722b841118aec84730d341a88afe8463042c08680ce845b0bb400186aa84470d2c1a78a58844311c4085810d08f2033c0668265081d00be01782c705a22542007c00f19e10876007860c841b003c3004205801e28fa101c00f04f507fe00784de809f003c02741f9801e0b3a0a0c00f028107be00784dc83d7003c30441e9801e0c8a0f1c00f08410776007843e83a3003c66a41cd801e15da0e4c00f1a3506fe007860a836b003c11141b3801e12da0d3c00f1a4500ae007802a833f003c675419d801e0cd2097c00f025d066e0078720832f003c4ac4195801e1bfa0c9c00f1079061600785fe8307003c2fd4177801e180a0b9c00f0c0d058e00786de82a7003c6824145801e184a09fc00f0db104ee0078486824b003c68c4003801e000a08ac00f12d9044e0078ce28213053417f84ce8183003c6a24085810a06fa05cc30300f1021630e848308f223d416382d102f9020e00789f480fb00340fc837080f3003c4864061860e0c0c574405f891e04fc0e7405b829206a40a54043836a021201dc2ab015500de1f683eb186100d64a785cd018100c61698211091e0522014c4a10929003e0188029001e0fa401d82630a3a16d401b803500860734156816709d605a2021c02900fa00d4014800f07d200ec131851d0b6a00dc1588114806b00a401d82630a3a0e8a018c03b0052147400783e904c604242d94029801e00ec01b811300b601e401480a9024a017c08082590062020c01d81250226003c02d8079005202a4080825904a2017c01b8187077100c601d81250226003c02d8079005202a4080825904a200c401b803500b601e4014803b0226003c054851f07d224ac1d480b9095204ec0a28043024a040412c84a70bc200c403083d8828b044c5d18bc3176e0c945da4125842200ea054c0a9182e30341f58c0a815331f41f883ef18dd00c601d8211007601e405c803108ae00dc092818d030e02ac0a2848f029208ec00a82510151051601d803705a6074c11b8274824b00ec03c80b9006211b401481450226003c02d813b024a0f640ba814b036e128c6c1403181fe277c0184145808606cc22d89df1ab502e601d8211123e123c05c89c48277321c60883f118e500a601d813b091e00a44e28211017302e41694029801e0fa46a9803b027612a4014837306ce116c4c0413b805200ec075800f07d2354c03c813b132e260209dc2db138a05b448440df8c5a0d9a014c03b01d6037c24780290392052c00783e91aa6114c03c803b01d6037c24780290392247c07f8251006e00d2075c2591ae5037e01d800f07d2354c229807905aa03ac116823701be074a075c03b01d600dc00a8187008a05d2075c2510776074206fc0b901fe029205cc18f0172050a041c1450116059203cc00f07d200ec01b8aab0106037c03c82ab01d6004c1d840eb8e4a00ea06fc03b03ca020e01d8261001e0fa40698aab006e072c155872502ce069c145808280b7016c06f80ea80f300ec00783e91556098401b81cb0e4a059c157801280b700ec01b807902e605dc00a825902760aa40f7805a827700c401d4079807601e401d8037024e005412c85ba81a30ddc4f240c18b4a1c8c37c40898112030205cc03b04b200dc11a80d10089003e007803b005209641308037017203fc108818f0286247c24781650116) (q (ReplayFast.packedGroup 6 0xefc61c84a30606076c00d842907360e542458393042e029c11f80b5061e1332053c0a70daa03fa00dc14901560534057801a85a730ec1df8c391866088460d84c10736147c0148c25078230d418082e50d361b3c3ee81d505a50f066198c1b09460bca1dfcc33044209f21a2c1c9186908860148c250752014c3e940df892e144446e4029820e00a46058c35060e05440ce8c36805330cc0148c1b0a3e0882014cc330052302c04ac2dd1a1100a661983bd186600a406f8c3a805330cc1a281db012a032c1a384a10052146c61e8c37075f04bc1d78162868b30cc13e8c388187051c4f280c2827b0efc605813d1812148c064846085270a4c09d413d8a46118424483bf18163044183819d029a04f41a28146877f148c1d9846087730094244819687670c1c10e40358e5200d21d3c3bd07250e961808380832b0d2c0ca403b87ca00ec05343a3848e070a1b4c35706d109ee2dc8ca6836f06dc13d88f712c6141a189c3c106250e6625088e0872f0ca4104832a861b0c341de848f05f90dbe35b836e871f04ec1a88a5c851f241c079828e831310240c4438786760b8a19fc33b08320b8a165c3ff067d08ce0a686d48247048c11982cb05f509460138025165908a60c38251002901761c7805d04510e1601280c0870300941a6822c801b00342d14259808a09644e2437f875a10e21bdc2f702750dde1c2831c80a30024028437182ee000c358836f8d3e26ba058c3d301610db61468622802708dc009436986ba00fa1adc149029605340bf835a86c308ec2fa40db81b6058a1adc02b0e0206721a9c0270aa10d161a3817f005501861f58060867f0fcc01f40dd8662257c171839b05fe0372138c5450a960f844f540bd817a084c13881d2866b05640a4430f89a20dfc18742ad804e0ab2196c0250521049e00681268647125c19142c5892e0b12192c4a3122d0c2e24b830a845f125c26c4111845e044209cc45d06d1049e09381388513161c28684970a860a2426c4323894605742c584cc80c301841c64313876600fa10cc4051aa5082622683f906aa00fa06ec53109ee037206bc1db02e21bdc36640ad87da06ca01cc0d7078a128410d80bf083e02b426482af007107b610c82090029079e0f381ed00290c1617f819c85ef368c693848481930c040ee80c902750b8601081be839709840e5419580420ccc0ca417b858605ec14c404d8952051a01cc2e1078a129401c804d0ae50bd60b385b1086a1c1a179c51f04220bcc0e741138042044a06fc3c5094a145c06f847c85e70404138c05b029617a413842eb880e28b216ac13b06a2241206fc3df02060dd46c68221061a14fc17b83f301bd0aa60ac82a880d70de403541f383e602f2118c30104610b460c6808085230cc414842cf9b6e113c5084065803a01ec032818484c7147413142cd81da20d2165c3e30b1d06a60d482cb057a0112163c587092e143424f847705e6138a162c5870a1a1364219854480530b64014418b8316050a131c26312a90afe22d819085670cec063406b80d60dba158c34f0666365a156c3f102250aae2548148855300342b04077860a124c399406f85f6029c05a8312808701bc0218076854b195408f42a38fa636a406342a18afa0a761838151023e134c25d429b9376102c132808f01a50a660b3816504b6094c14741fb858a0b2c0fd429586620772149c6a91b46153c1764281881a0a02042c48b077e021423e4291869a0652147c1870029025624580951255026604c8554850f072c0458166850b109c14a8445083a18d2141c44d06c909fe245839682230a84088427d8a220e9213dc1b7098e142a07fc45101fd09d622980ac847f0f9c11f858e84e717c438d427184fa0a8c00a426f88821034132805484af014c4c1404386f2010a127c01f0891092e0c48373077a0d6c1ac83930572037a11eca3102a5069618381a48473115c1e3423180a60bb201dc03b01fd07966e9827704c21c940f281670552004a110c4a11b1a0c341de810d05821134110837507ee00fa111c21b078a088a115c45d056610942f34223894a032c096814b0292088c08184c9007212f42b9422388d60f8c01c833f0ae508861ca83d5125507de1eb83c683830fac0cf4001800213520ddc00106f50626000843081bf000406f4139800204e209ec001049504de0008290823300040c4404580020112088c0010be5043e000813680c7000403140138002004a086c00103ed042e00081c081170004045403f800200fa00ac0010029036e0128002812b000424482fd089a0dd41ca8399051d0216244821b029215d425f823d0a760f842c9407587d601d203ec2e700f333740a240498c22058a01cc5150ae900be00e833b00f100b619881968023147413181d28003036c00040058032186c0c14001805a00e456180050002354c1958347065e1202000c00107d200b4008802f1595004601c800508e2044408582c709060afc0088409080e099c0b3808500920ca2008c02d00722b0c1818005058e0afc00882311aa6099c1a3824f0a360ea41cb839b05d5012629383668073012401681191596043c08580a7078a2b6415f8471000a00e42f380a503fa0bd41d482db15a204340c28003006a1c2c36283e900660e2456e839b07422b542878d69012e15042d64049805a0014314852c8073) (ReplayFast.packedGroup 6 0xa0c046403b895200ea125c0630512043a01dc3bd06ea0f3c6c683590496102401d82ca851305fc1a3812e811b0e9c22d808c85030cc4156427f80422cba07fc151060e03fa094c12905c509f6199808280df0dd4037424b84960c32137c4a10ac508a60c68228817b129c05e410386ea0d94235810282830504005426d869634ea134c1390b5d023e003808f1b2102ce16e800680cf02cc00a401380120d8c033825107d20abc1c5801307360f32128c09b12e20d8a101c34d004a080c0018381036a1adc16f8376847f0b7414d8006845b0d2c27e4221869e365a0f4c3ed03d1086617f8018841b0b641cc41ed804e008c24d404789560a04023827883a300740df40f9881a0994483827901aa0db407c826e826b04d411641c1894a157a017c2ff005d06de00f8023165d04f61818292821b04ec083cd270d520eb41534049818219b40ed80490d9903d6001822681e3007c0df40df804606fa06ec3590431004629e85a08017002c1d9805b0022002c62384a90551016e251801080a7014c200403180b600c2024c82303a100de1a58025038100460838049002200dc05e84250016037407880de81bb002c0df8025174a04ec21581451b46037427240f1869606fc01282311755037e5d683a5188d00de00882e9020e002c212810c80230124083800b0022037c01b8425053e2e9a063c39b051100460638049020e002c00880f1084a04f45d340f18016109407a82d90a9a06dc47080f0836f00b421280250042018c5d68bab04a2061c1ad824d03d903d607a8ba4820f012408382208223247c0c786d5138a04440b241078016041c0db83ad00c2083462741078016041c14a8c4b0a72036c5d84233875a0832110c0490016037c6178221186200dc615819b01b609041194221801608841d98c28846727145d34221801614e406d8ba682bb076c100831a82270fac0d940df8016130c16c802d004a008406f40f18016139401640c780920e0c0058c0905b2044c07880a88093031c024815d1819084e0ed811e82bb002c2128ba9027b009425840498092031a086cc09065a2e8a008c2130021031e00580c7021a30fc09e8295184d04f6261813c823f054c0b18cf70c220bc2086c00b018e04341d982b4821b002c08f84c30219047e09d8da3047e0cc409d8ce71b1a0d1c2618d971745037e6d68b2c818f002c0ae82d302ba031c06f800b023e09f20dbc3310546313208fc00b036e0bcc091816304da1844337839b1832047c61585110aca0e541f483a903360bc40de81fe836f048c618411f983230ac61681db02c60ebc308834f023e08cc5d3415d818e002c1348c43188a0cc4620813b1b4612cc171802505fe2ea409682f7123d04361de8d8d079e0dd414182ff0441031e005810d02ba043428d800b0a720cc40638ba7032700941b8415d984e05741a58c4082bb14e45d4802503250436005810d0a7204f65d480f5804a00b206fc00b181a037c09e800b05ca305c19880f506863054608814502a6025410e8cdd0e4605740db82ff05ce14042c784cb07360fa413f42f787520bda06fc0df18190bde0fe81fe85cb002c09e85391746157419883b881bb1ba406e42d38246309a078c0f102aa304a15acc47055330a4152c33105470d2c24042a183b60c5c0b1429f804a003a14bc2fb075227fa030c3ad00c1044e19881130fb22d0a13ec123185d0566288815884d3002c1de82fb05fe087211fc95318110886542839b074d05661998113135a0c420aac3a1040504f660481238662031e0a28cdd018d041e1d68331054503c609e8d68814f0e84136403182be0d8400dc0a5067a02aa005c00b003600c461280a7186a129c18181c902c60ea4310841f043602be055814d0569029e2538159083d006e00d8c3b014e30e41d081531a3e02bc29b8c24815f006c0538c39028a33741d0800b015e03c461a40af89520cd4091819905fe0552053c01b1876002c0188c25075a0aa41a24031820e002e605801b001602bc61c83a100620a7c61240318062053405340af8346088461280af186a105c0a240af834602ba110c1a30a9230dc61a819d860e067210bc4a703da00541db8d5a8347129c0a6841e8203129c20f40a7894e006c0538c1b017b146405e40ff82c6051454286110d1e0e6c21e811e815f0c0c0b18a850c220e6c08f81d5045d00c600d84a705560bdc10986550cda0c9c60d400b981630ec0058c3900620534057403180360e84215826b18360754018400b9876002c057c01b028a04ec68086a9035a2d1c3ec80791849002e0a6852302a230d422f84a3186e006c005813b187a1aa428780790b9e3092053c3a103b612341524095809a0aac0bf81fd025e07fc1a383d0810b04ec3548079875a1f4a005c01b027e371c03c83a9075a30940a3800b05f901e609d86a903fe1f4c0fe82ab18490176181807903310126253851705ba021424a401b9866025400d402980f20b9200dcc330036145c1108395073600a461a804918160884619827d1872076c1e44029803630cc28b8221072a0e6c00d849f009230cc28b8c0b044200a4612827d1872076c1348296809330cc00d8c1b044213040d1821300ba040200dc2d31876302c1df8c3903b6006c1508c348037302c16983bf1872076c00d814d0092047a00dc2211866302c0148c2505a6)))) (q (q (ReplayFast.packedGroup 6 0x14e46328c6709f20c1c6d6833f16a902fe0c780a502ca077c0478007095a01cc1ab83470a4e08ac088848f043602f619585ad1b5e131205cc3a1072102ce1818135017102a60c789c502ca09040b58088814b017c020c041006d00ce0198c62813312a41414041811e36b4020408f89220442044c1451afa34040fe85210239017e0c7821102ea247c02f823504b100de0c781690222077c01b408782a20672036c0d500da033a03cc1bb16a901c61f58034803f01e400f812318e500f601e804181ee01c200fc079003e2ef40448087003f01e40478c11006602cc0df801f0081023e04780328113037c608408780660ba402e4079854a00cc16e8dad027a2d5c09d8da3056501c63e5852706f2078201ec0f705ba001c3e5852706f200f41af84031b210186012827e80bb10240c88a9906e60d9c23482bf13cd013e4e2818f0222077c0c480378946099c15d82bd02be07c2019c033006e31cc0278c85084a036c5de404f809e00cc63d83ad006e31cc0da8bbd0a720a5463f404f806631ec01b8c7300c2321a01bc033006e013c05e8c84809f00cc0868c7a806f00cc63d8037190a0b6c0648c7f123a01746414037806631ec01b80471822013c5de81cd06fd013e0198c59013231ea01bc037068e00cc63d83ad05d204641a48bbd022a0074020c00916b900de0198c7b075a354c1f48078806701c4020803704c600cc28c82151ba6002c05481eb03f2013a019c2630066054c09d82d5070a041a019c2630066021c00580a9023623bc0c2408784c6098407b8991019a0fa421781eb081e11340438c75191204c4645403384c60d1c1a58c7918ee0eb41028c750a26021c00580a90b562a8435e82410e1600cc0e940878a26374c13b81c51b6e083c0d581e6808305bc01b8041010e02f45e0408784c62f0c1d68205177e144c4aa81e504822e8c1f78532808300dc09d86a900820d1c20040419aa6098c043804101fa022201bc0a5006e05bc5dc4037814a00dc0db80e501f2067c118820318e202fc480817f031a061c00a824d00b62d5a07cc0e501f2067c11881950016008c0924195849a09941ed820b040631c207cc0f9075a31dc5b08025037503960fb819f017e061c0ca824d041603920fbcbb704662f020eec0bf0062061c10541c986a210020dbc52b008e02ae0a381be806f02940558bb318be04f401b8c5281570294055819f00a506565db8195165d041e1d68c768157029408380aa828f06dc1278b42820f014c16d834706a20ca46a9832f07d207740f58bbb123a2efa055c0a50156051c1a882db1b5a041a0a3cbc31746071c5e0410785d2051c1f4832b1aa60dcc1fa8366815702ac0e4813b0462041c64041c98156240414c8101030e0584105817b0516034c1f48146835f2f0c0978bc0828f34ec5e081d116c1040648084a3010201140a340ab868e0d446a98bc107d20eb403cc38d0d7a333c03c40a5814a01c609e8c6f069631bc198848080830b6c003832900e20df402081e0814b04f40528101035e02ac62941af98a60d2c62e8dc3001609944e2410198a6317c1f5834b0276339c15b40a5884a0292055c34b03f2040400540a5827a02940c78907001614e405583ad030b07e463b40ab8a06072463840a5827a063c4e282411afa04ec0fe86a919ce0b3c005822d047902664e282e90232097402383ad0482063c0ef8425087219bc6eb81c303fa07540a18045047602ac05280fd047207dc23980988233063c0ef8165138a04641e5820704ce005407b81b10a4d046608884a3031e077c0b289c5084a06140a18267035e0aec0af408784c203dc39280f3010e046210dc3e91a75072e075821103ca1c941d881cb091e0002105c90109460a4a0f9c4e905e9046e646826d18f10406132890701ee264407983e9023234e4105811a8063129c10d80bf006204020f4cb5900b7007402d419f86960d445db4125824a31dc0f48bc0824b0eb40cf8505176d03e607c812504fe2eda07cc19f022a0d2c5db4047808e03e20c2c94506ba06120a9c1531781071e1f782470a65054e0a98bb6824b06d400e8b5680530c0c0928ccf05de266401441bb84920ac2072c231177501a62ac8068811f0b74204808f1b22071c1c980e50375067e1a88114815f086c0578100806707f4019418581ee0f74508416f86060e3a0a9c131178501f60fe82cc80b701ec0b7818480670eb4019404f83e631d2010c1bf0042009401682d91b5a051466e8973084a2ce2021c3a100f900d60128035033d00b612f82a9053e0a6c2508315009e04ec08f805b091a07541cd83850fb2010c0a987230276349c250802d00422cfc59d8b3d1682173404a83eb052e167c264847a85530a7c14d820d0a720b6409d83851b5a00b40108b3c8087010c36a425f853e130c18a82d90276368c693838502060ea41c68dad005a008418c825f16710a7e0df803b05b2130c6d6829e854f0084258402d895200b2021c18f01ee010a151c33308cd01f6199807c84d3099448382790c4603cc2e182688507008403ac3eb06660a0c4b48074853f00940108b36847b02dc0548c79047a31da14dc4a90a9908f612381531a3e35f419b823c85270b4400a403b898600ea144c0e701a50a0e19986ad0641040e2548103019502361aa830905f100ee01d84a9077a0b641ba8d8d06ca) (q (ReplayFast.packedGroup 6 0xe7c1ce84f309ea17c416b400f80c605fc254810f068e016c00787d9172a00460a883070276058c0a28da30c221a3c20a400f80c605fc254810f068e016c01586db001e092c1118552801f14ac5cc400585362ffa000c011000200146488bc5009e008c09b8c8f0a3607341b74005978a0014647803d004a003a002cc51178a011c60c8023008603bc649830702a2001403d852b16c9010e01180f5192d00f660c890704ca05fc0348c94800300440218001007a2f2c1068bcf178e00ec0aa8bc8807b2f1c01d8bc917660cc44b984590d3205ac358827908ca002a000c0430076000406d8c9c8003088c000820d008600f4005890704f209940c6818712020b04105828f0b1e0114146813901f600fc2d7848b04dd00f601182d900ce000c1d486b70d3e032c096834705fe36b403583ed017600f418e406b8332328a000c2230002143c02182d901be002c6d6826880cf008c00186c50da60e241d08ca28003010c06f800b020612a4483818d04f200040c382d91b5a12a401d83b50c46038c05082c3008a2832021c4a90076010c5e4806701de0dec5e7406797962f345d984a9021e0d1c031817f00ab054418384471b01010e254810f00c6010c11183c300c6061c2548055021d010e02380dd00c6277c0c3818d0952043c01d804318aa32a465581b9002a0934035815f16d2054403d8307060a2062021c04701ba018c4ef8043180e008c03340438086011c06e806313be01ba021c047008612740e04043808632b460e81cd044d010e06f8c210172308a008c01100862ed40478c6100e6318c28d809280e7010c5da808f176a319c0398c608127064c5da408f85b604dc0238c63181236b45aa821f0d3e089c63480ef18ca0c1c1c34073815a002c483826502fe01a2021c2d900e636b4597808f176e024c021850f044609a2021c03b1772010c5df4093976e00ec0a08bb8811f00ec5dc84a9008e037403189df00de0dec5df407385b201cc6d680ab120e09e4132817f02d60224034827d16b901a601281770c5606cc1a783e900d102260e88b5680e712a401d804701ba018c087834913be05fc1a38009028e07a4033c349001212a4087834700c605fc02d8003044e01bc5af402f895200ec5f4854d17c50046008802f00ce01cc14d82d91b5a022406e8063008e277c0378b3d169a087c0b140898536088c0168b87041a01de5c18151033a2e12039c2d91b5a0a7c5c08b3701ba018c02389df1692008c03b806f171d019e039806705b6011c6d68b3301be2d12033c08900ce002c0478bd50123008c258408f8282019e6d68491049a0024483827901c206340c3800100ce024a044cb73166600941c281770caa1ac40538b7b0a1e1194005827902d609a40d1811c80e72f5c5ba824d00120d246588cb9069e0cc40948221060e1adc65b821f0416002c0c3890680ab0b041058397041209540f9402f80220a9c039802f01ba018c02389df010602240378063030e0634254810f0372005412a82c9051a015410481e305822fe2044c4a90425020e254810f068e018c0bf805a80df03bc0318187031a12a408781b900de00541da82550b86082402a402f805e2f8c14d8be9041a078c5f2402f80c605fc02d8347005e0be203bc4a902b901ce0198bd717aa04ac5ee80ef006f078c5ec400f87da003a008c011006e00ec16e81371b5a2dca027c23f026e002a01bc011007604dc5ea803382e20cec04140118022146c1b8401180760094013823f174d001e2128037006600ec29c818f02ca05ac008800718a226c46494007802200dc0c7816500660b7400381df0a7200ec256813b00e61aa41a3804e8023004401b8315006608fc005802705ba36b40c78169048205940ef803305ba001c256817d0a4e06a40c580ed03fa028c4b08442809f0694176403d86662db201bc0370066004418a803b0079010600f8c66802300cc0088041009e00ec0448077194a32840a2868f0a72327c2be84f9060e12d2008c041009e00cc01d8089027e352403b8ca7194a328413d85cd002101de0b1861103b6063c08240418082013c63a80a91945013e0198137009d01060478033008201dc05485110a7205b407f8c9e811f010403b80330076022600f8c6080ef0bac019c4c3006501161fe810b051100ce0c780a51a9e023c0038045006605940b581df0a7212b40398347015232a403b8c90808b063c05289c51a9e0594022816b048214e404880b5019a0224183821d191d02d602280c90123063c0ef808f02ca001c2568073068e05ac00f8077014a14e40c789070016353c04880a9003d02460fc8c9e808b063c0528d4f02ca05ac4e28241084a01140488c99011231aa048c18f014a05940ef8d4f011e001c2568073068e05ac4e28241084a14e400f8077011232ba022c18f014a05940ef8d4f011e001c256807306ae14e4293822b138a0444247816b048202fc02280bd07d20fe41b48091019a02940c789071a9e0fa4048808f02ca05ac0ef8dad016a05f430a81fb012e0e6c1c589030d7502460f58c68808b02fc0c780a502ca077c6a7808f000e12b403983570a4e08ac4e2825d0222123c0b58241084a05b429c80bd07f2169c1b480c9019a033c022814304e2075404885430af60a72067c2070b1a050c11a8544819b022464940c9831e0294047816502d6) (ReplayFast.packedGroup 6 0xfbc18f81a7023e2fac5f4839b03aa08bc0184005860609340ee825717d5000e09e8001800a000c0008bb5001e31840128c6d0082044c63182dd1b5a01e2007c00500062ed416d8dad03a22d52001c7d900060014254800f053e01841f5803500ea2cba007c003000a00040078089176d003e0078bbd0952043c1a3806302fe06bc01580391775003e0418b5d0952043c1a3806302fe00ac0978b5b00722d82001c00500022f0c5b18c87003a000c35b8083056231e2004c009002d00160088005001e2f140098c8f004a0054001869f05462d94004837112be14441cd817b002f0f342ad809a802b00140078013191e2f140008c9b18320fc40d98c948023001400780010026323c6488bc50022326a009c005001e0b6c5e280331b5a2d92008c1131929003e002800f0022004c5ea82dd1b5a2ccc150815917b9004e008800500ba0014007801105ba36b45d380f116650046002800f00222f5c00a80050002003c5f08bd505c22ccc297839b0136075400b8d27002500560008005001e00445ea8be10502002a008c001000a003c5eb8be10a562ccc5ed82db14ae296c0958bdd00222f7c2e68145027e34046e380150482090c122816902ce05fc0b5812f09e2048408e834706d606840eb81bd068207fc1d584e0802b00546be83e903fa354c1b9836708b609d200ac19b17be0b6c00880d717b9004648e8036801f036c00a82dd001e00146d68010802b036c00a813a802f19b432a83a30242070c005816b04820f6c0284015800a003c65880110012368c69382010046002c070801703aa076c04d8251196a0e6c129825b03de0b9c659832f009605e432d81b10646005200bc0051962004e0098165030e0142009c16b0bee09040098168802307445b9400f8a5600140198011001e0b6c0008017123a12c40118b4516fa28d42518b790b9a051409f81631a02371c0808901067205fc0c681870532075c0ec84f50bc2005403f816b02c20164071811d105e202c0a7824501b1005e0028b7b0092008c5a2801700ba2dd200bc00502562dea008c005000207445bf400f800a07445bb808716f1001600282d9001e005c002800f00022f4c0088bc7007602645e440179b5a2cc2008cbd30a562f34254824b17a200e459881e31795003e00782d91b5a001400b400f8a56003c00880050952018c087817f068e006402d8b6c803312a4087834700c605fc125803900b62dba008c00500221f6400bc4ff0961004629584a900c6043c0bf834701062dac02a8b6c801f001416c8001001e00446d68b708023329c01283330952065a007c4a900c6043c0bf834700b614ac5b840058002003c00280110042006400b84a905b22f9c1418dad16750086002802117cd00460088019002e12a40178497005a055c286858708de0b1c137831305f2030c16282ff029a056c0ea8117018e085a016c2d9005a2fac04a8dad02c6053459a8611035900be14d84a905b200bc1418dad167900660228bec802f00ec14f8be2802300840088be4800b005c600803b17e2001400c84970a562cec254810f06b20d540318187031a0344191830b002a00fc1dd80e90b8a0ae404b8547007a053426481ad025a19541d4809f1a4e03cc2d58bac807b2cec01d8bf10556133c04e82ff01e60e1c5d686990d3e1a6c26d863b0cde347c023401980222fda00bc017095200ec00c8bf5049600e45f940198952006412580390a562cfc14d8c030952043c1ac8063030e063404680d106460c2c00a803f077603a415c8097007a195433681ad029a0aac0fe809d1bae03cc1238bb0807b368c693838705fe04b41d4809f0b5603cc5d84019853612a40878063180a14ac24b8b4101a204ec0b1833b02e2368c30882e30212047200bc4a90076018c087817f068e005c0158bee802f12a4087834700c605fc00b824b04462fec538803c802f12a4087834700c605fc0158bfc801f12a4000800f0086006400b829f005a0094053820100061954336849905e20e6c0ea822f00e2330a00bc03b1976330416c8dad170a12a400e8201000605cc32a866d0d8a1a7c31e82f103ae011c0058017068e0be417f8386808f091c1f785ab008e375a00cc00f0002013c0268001001e010c027803905b212c400e8dad146e00645c4404f81b60b646d681d117150136089829e808b00e40164043801e008401982d91b5a01da007c4a9007600040078043008a018c087817f068e016c2958b8c808b12a4022824b010614ac01d80391721011601d80830a562e4a021c00f000201140214017816e00740c1861b00f6016c032817f01da01346ad8325029a056c0fe806d002e375c1f482850449010e14d808d0952018c087817f031a061c1a3835900ae016c2958b9b00862d2c4ef804e80871424191830b002a00fc07382530085015e3ec805b1739011e03e80c4803312a42e6813b012a04fc0df811f0c3e05346e381d703b200641a3805904320be200cc4f509de015c0c08273002e006431b80b0808b0a6c04684a900c6043c0c6818706b2011c1258033007214ac5cf804513be2d3c027c023048e0fbc06082250cda0ea442d40478952043c1ac8063030e063414d808d010614ac5d0809116a20116068832306160a6400a803f02c20a2c021c3fb01a5003e000800e807b12a409d813f023e12346e381d703b2))) (q (ReplayFast.packedGroup 3 0x40078009000204f45f1808517d50026002800900170004288802880130024196800080130004001800b010a0024007c30302761aa430f82ef075202ba004c16f197d0016002800300020024150800e80130a845f4400581b6004c0088049003a076c0028003170a09ac0bd80088027000c65e801182de0002007c2a517fd002e0b78cba80130e6c0044005800a002c0008ba502de307a005c00b000a000c0fc8bc680170014000800b00460734355829103923282005c001004602ca002c001000a04f40054005837e000c0f6800505ba36b2002c001037e000c1a98023004e07b427d83031b5a12440028bed038e) (q (ReplayFast.packedGroup 2 0x6001805f0001000e00380018002072c10880eb0006123c4aa81cf000a05940458142800708440a5814900360d840758002800b084411482370035000e11482868003000400f8003062a000400282e903ea014a001c0050012000c5e34009800a00041748053027a04ca002c00502460002002c0050016) (ReplayFast.packedGroup 0 0x2000c093818d010212446844003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23874 : (runProg 6 (evenMask 217) (s23874,get4 s23874 0) p23874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h53 h54 h57 h69 h74 h75 h83 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u67 := (R u83 (R u75 (R u65 Z128 65) 75) 83)
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s23874 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1385 u11 11) u19 19),Z5847,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2333,(R Z7169 u119 119),Z2333,Z2333⟩,Z3320⟩,⟨⟨Z403,Z5122,Z403,Z403⟩,⟨(R u96 Z1548 96),Z6308,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2484 112),Z7555,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3593⟩,⟨⟨Z777,Z5391,Z777,Z777⟩,⟨(R u34 Z1821 34),(R Z6616 u119 119),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2847,Z3830⟩,⟨⟨Z1168,Z5713,Z1168,Z1168⟩,⟨(R u112 Z2076 112),Z7009,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075,Z4229⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4822,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1419 32),Z5895,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),Z7441,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3359⟩,⟨⟨(R u75 Z548 75),Z5192,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1599 96),Z6348,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2604 113),(R Z7708 u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5459,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6698 u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2942,Z3869⟩,⟨⟨(R u32 Z1219 32),Z5746,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2144 34),Z7035,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R (R Z3127 u53 53) u57 57),Z4465⟩⟩,⟨⟨⟨Z286,Z4903,Z286,Z286⟩,⟨Z1466,Z6078,Z1466,Z1466⟩,⟨(R u48 Z2405 48),(R Z7470 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩,⟨⟨Z628,Z5272,Z628,Z628⟩,⟨(R u96 Z1647 96),Z6400,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2670,(R Z7814 u119 119),Z2670,Z2670⟩,Z3703⟩,⟨⟨(R u83 Z980 83),Z5543,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R Z1972 u98 98),Z6900,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2990,Z3938⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5785,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2232,Z7093,Z2232,Z2232⟩,Z3181,Z4593⟩⟩,⟨⟨⟨Z320,Z5061,Z320,Z320⟩,⟨(R u85 Z1509 85),Z6140,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2461 48),Z7531,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3540⟩,⟨⟨(R u74 Z702 74),Z5337,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6570,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3793⟩,⟨⟨(R u85 Z1070 85),Z5629,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2025,Z6957,Z2025,Z2025⟩,Z3032,Z4045⟩,⟨⟨(R Z1333 u10 10),Z5814,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2280 112),Z7144,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3259 u119 119),Z4673⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u83 Z1395 83),Z5855,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2339,Z7402,Z2339,Z2339⟩,Z3324⟩,⟨⟨(R u74 Z497 74),Z5143,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1558 96),Z6320,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2506 113),Z7564,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5396,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1850,Z6632,Z1850,Z1850⟩,(R (R Z2890 u118 118) u119 119),Z3848⟩,⟨⟨(R u85 Z1177 85),Z5726,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7014,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3092,Z4277⟩⟩,⟨⟨⟨Z247,Z4849,Z247,Z247⟩,⟨(R u32 Z1431 32),Z6044,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2364 48),Z7455,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3384⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5229,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1603 96),Z6360,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z7712,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3649⟩,⟨⟨Z923,Z5480,Z923,Z923⟩,⟨(R (R Z1920 u69 69) u117 117),Z6710,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2962,Z3875⟩,⟨⟨(R u96 Z1232 96),Z5759,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,Z7075,Z2189,Z2189⟩,Z3147,Z4497⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4916,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1487 u21 21),Z6096,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2411 48),Z7476,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3460⟩,⟨⟨Z654,Z5291,Z654,Z654⟩,⟨(R u96 Z1651 96),Z6504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2674,Z3758⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5557,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1980,Z6939,Z1980,Z1980⟩,Z2996,Z3981⟩,⟨⟨Z1293,Z5792,Z1293,Z1293⟩,⟨(R u48 Z2243 48),Z7121,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3210 u118 118),Z4613⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5067,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1519,Z6148,Z1519,Z1519⟩,⟨(R u112 Z2472 112),Z7536,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3555⟩,⟨⟨(R u74 Z716 74),Z5363,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,Z2796,Z3810⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5648,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2029 u119 119),Z6985,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3042,Z4105⟩,⟨⟨Z1338,Z5824,Z1338,Z1338⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3264,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4776,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u83 (R u75 Z1400 75) 83),Z5861,(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨Z2343,(R Z7407 u119 119),Z2343,Z2343⟩,Z3328⟩,⟨⟨(R u74 Z505 74),Z5147,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1573 32),Z6328,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2513 113),Z7698,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5407,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1869 u68 68),Z6652,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u113 Z2927 113),Z3858⟩,⟨⟨(R u85 Z1188 85),Z5731,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2121,Z7020,Z2121,Z2121⟩,Z3103,Z4333⟩⟩,⟨⟨⟨Z261,Z4859,Z261,Z261⟩,⟨(R u96 Z1445 96),Z6060,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2385 112),Z7460,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5242,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1607 96),Z6374,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2647,Z7769,Z2647,Z2647⟩,Z3665⟩,⟨⟨Z929,Z5499,Z929,Z929⟩,⟨(R u54 (R u34 Z1930 34) 54),Z6890,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,(R (R Z2970 u50 50) u57 57),Z3880⟩,⟨⟨(R u96 Z1241 96),Z5766,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2219 75),Z7080,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3155 u117 117),Z4529⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5007,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1497 85),Z6114,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2431 112),Z7513,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3488⟩,⟨⟨(R Z668 u69 69),Z5303,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1655 96),(R Z6518 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2678,Z3763⟩,⟨⟨(R u4 Z1005 4),Z5563,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1996,Z6945,Z1996,Z1996⟩,Z3005,Z4001⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5803,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2255 48),Z7126,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3225,Z4629⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5071,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z6161,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2476 112),Z7540,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩,⟨⟨Z740,Z5370,Z740,Z740⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6592,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2809 u51 51) u53 53),Z3817⟩,⟨⟨(R u54 Z1114 54),Z5679,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2050 48),Z6991,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3047,Z4153⟩,⟨⟨Z1342,Z5828,Z1342,Z1342⟩,⟨Z2315,(R Z7154 u119 119),Z2315,Z2315⟩,(R u48 (R u32 Z3284 32) 48),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z4789,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u83 Z1404 83),Z5868,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2347,Z7435,Z2347,Z2347⟩,Z3339⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5183,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1578 32),Z6340,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2552 113),Z7703,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩,⟨⟨Z894,Z5415,Z894,Z894⟩,⟨Z1880,Z6670,Z1880,Z1880⟩,(R u113 Z2934 113),Z3864⟩,⟨⟨(R u32 Z1212 32),Z5742,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2135 u73 73),Z7026,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3109,Z4401⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4877,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1452 96),Z6070,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2390 112),Z7465,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3437⟩,⟨⟨Z621,Z5264,Z621,Z621⟩,⟨(R u96 Z1643 96),Z6390,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7778 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3686⟩,⟨⟨(R Z934 u81 81),Z5508,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u34 Z1942 34),Z6895,(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2985,Z3885⟩,⟨⟨(R u96 Z1247 96),Z5776,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2228 75),Z7088,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u54 Z3163 54),Z4553⟩⟩,⟨⟨⟨Z304,Z5053,Z304,Z304⟩,⟨(R u85 Z1503 85),Z6134,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2435 112),(R Z7518 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3512⟩,⟨⟨(R Z692 u10 10),Z5308,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u54 Z2749 54),Z3769⟩,⟨⟨(R u83 Z1019 83),Z5581,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z2014,Z6952,Z2014,Z2014⟩,(R (R Z3023 u51 51) u57 57),Z4025⟩,⟨⟨Z1312,Z5810,Z1312,Z1312⟩,⟨(R u112 Z2273 112),Z7139,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3233,Z4644⟩⟩,⟨⟨⟨Z353,Z5083,Z353,Z353⟩,⟨(R u32 Z1534 32),Z6168,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2480 112),Z7545,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3575⟩,⟨⟨(R u75 Z762 75),Z5381,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1814 u67 67),Z6600,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u54 Z2841 54),Z3822⟩,⟨⟨(R u85 Z1127 85),Z5703,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2065 112),(R Z7005 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3051,Z4181⟩,⟨⟨(R u74 Z1353 74),Z5832,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2329,Z7160,Z2329,Z2329⟩,(R u112 (R u96 Z3310 96) 112),Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4758,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u83 Z1388 83),Z5848,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2334,Z7170,Z2334,Z2334⟩,Z3321⟩,⟨⟨(R Z404 u68 68),Z5127,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1549 96),Z6314,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2485 112),(R Z7561 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3595⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5393,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 (R u4 Z1822 4) 34),Z6620,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,Z2865,Z3831⟩,⟨⟨(R (R Z1169 u19 19) u21 21),Z5714,(R (R Z1169 u19 19) u21 21),(R (R Z1169 u19 19) u21 21)⟩,⟨Z2083,Z7010,Z2083,Z2083⟩,Z3077,Z4233⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4825,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1425 32),Z5942,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2360 48),Z7442,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3372⟩,⟨⟨(R u75 Z557 75),Z5198,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1600 96),Z6357,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7709,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3644⟩,⟨⟨Z920,Z5473,Z920,Z920⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6700 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2946,Z3870⟩,⟨⟨(R u32 Z1221 32),Z5747,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2166 74),Z7068,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3130 u53 53) u57 57),Z4481⟩⟩,⟨⟨⟨Z289,Z4904,Z289,Z289⟩,⟨Z1473,Z6080,Z1473,Z1473⟩,⟨(R u48 Z2407 48),Z7472,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3454⟩,⟨⟨Z634,Z5274,Z634,Z634⟩,⟨(R u96 Z1648 96),Z6498,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2671,(R Z7850 u119 119),Z2671,Z2671⟩,Z3704⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5547,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R Z1974 u118 118),Z6932,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2993,Z3942⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5787,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u75 Z2233 75),Z7094,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3191,Z4601⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5062,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u85 Z1510 85),Z6142,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2466 48),Z7532,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3542⟩,⟨⟨(R u74 Z703 74),Z5353,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6572,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3794⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5630,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z2026 u119 119),Z6958,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3035,Z4077⟩,⟨⟨Z1335,Z5815,Z1335,Z1335⟩,⟨(R u112 Z2285 112),Z7145,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3260,Z4677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u75 Z1396 75),Z5856,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2340,Z7403,Z2340,Z2340⟩,Z3325⟩,⟨⟨(R u74 Z499 74),Z5144,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1559 96),Z6322,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2508 113),Z7565,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5401,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,(R Z6640 u119 119),Z1852,Z1852⟩,(R Z2892 u118 118),Z3852⟩,⟨⟨(R u83 Z1180 83),Z5727,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7015,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3093,Z4281⟩⟩,⟨⟨⟨Z249,Z4850,Z249,Z249⟩,⟨(R u32 Z1432 32),Z6046,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2375 112),(R Z7457 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3385⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5230,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),Z6368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2628,(R Z7714 u119 119),Z2628,Z2628⟩,Z3651⟩,⟨⟨Z925,Z5482,Z925,Z925⟩,⟨(R (R Z1922 u69 69) u117 117),Z6712,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2965,Z3877⟩,⟨⟨(R u96 Z1235 96),Z5760,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2201,Z7076,Z2201,Z2201⟩,Z3150,Z4509⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4926,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1488 u21 21),Z6100,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2428 112),Z7477,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3462⟩,⟨⟨Z660,Z5293,Z660,Z660⟩,⟨(R u96 Z1652 96),Z6506,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2675,Z3759⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5560,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1989,(R Z6942 u119 119),Z1989,Z1989⟩,Z2997,Z3989⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5793,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2248 48),Z7122,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3211,Z4617⟩⟩,⟨⟨⟨Z336,Z5068,Z336,Z336⟩,⟨(R u32 Z1520 32),(R Z6154 u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2473 112),Z7537,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩,⟨⟨Z721,Z5365,Z721,Z721⟩,⟨(R (R Z1787 u3 3) u33 33),Z6580,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2797,Z3811⟩,⟨⟨Z1095,Z5658,Z1095,Z1095⟩,⟨(R u48 Z2038 48),Z6986,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3043,Z4124⟩,⟨⟨(R u74 Z1339 74),Z5825,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2312,Z7150,Z2312,Z2312⟩,(R u48 (R u32 Z3274 32) 48),Z4697⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4778,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u83 Z1401 83),Z5863,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2344,Z7408,Z2344,Z2344⟩,Z3331⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5148,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1574 32),(R Z6334 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2518 113),Z7699,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5408,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z6660 u119 119),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u113 Z2928 113),Z3859⟩,⟨⟨Z1201,Z5733,Z1201,Z1201⟩,⟨(R Z2131 u73 73),Z7021,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3104,Z4337⟩⟩,⟨⟨⟨Z262,Z4861,Z262,Z262⟩,⟨(R u96 Z1446 96),Z6066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2386 112),Z7461,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3397⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5248,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1608 96),Z6376,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2648,Z7770,Z2648,Z2648⟩,Z3666⟩,⟨⟨(R Z930 u81 81),Z5501,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1931 34),Z6892,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R (R Z2971 u50 50) u57 57),Z3881⟩,⟨⟨(R u96 Z1242 96),Z5767,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,Z7084,Z2223,Z2223⟩,(R Z3156 u117 117),Z4533⟩⟩,⟨⟨⟨Z300,Z5016,Z300,Z300⟩,⟨(R u85 Z1500 85),Z6126,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2432 112),Z7514,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3489⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5304,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),(R Z6520 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2679,Z3764⟩,⟨⟨(R Z1011 u19 19),Z5564,(R Z1011 u19 19),(R Z1011 u19 19)⟩,⟨Z2002,Z6948,Z2002,Z2002⟩,Z3006,Z4005⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5805,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2260 48),Z7127,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3226,Z4632⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5072,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z6162,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2477 112),(R Z7542 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3569⟩,⟨⟨(R Z747 u11 11),Z5374,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1796,Z6594,Z1796,Z1796⟩,(R (R Z2810 u51 51) u53 53),Z3818⟩,⟨⟨(R u85 Z1122 85),Z5681,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2058 112),Z7001,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3048,Z4165⟩,⟨⟨(R u74 Z1343 74),Z5829,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2326,Z7156,Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112),Z4709⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z4803,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5869,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u48 Z2349 48),Z7436,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3351⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5184,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1580 32),Z6342,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2557 113),Z7704,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨(R Z905 u50 50),Z5416,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6672,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 Z2936 113),Z3866⟩,⟨⟨(R u32 Z1215 32),Z5743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,(R Z7031 u119 119),Z2136,Z2136⟩,Z3115,Z4405⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4878,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1456 96),Z6072,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2401,Z7466,Z2401,Z2401⟩,Z3445⟩,⟨⟨Z622,Z5265,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6392,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7799 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3697⟩,⟨⟨(R u83 Z967 83),Z5537,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u54 (R u34 Z1943 34) 54),(R Z6897 u119 119),(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,Z2986,Z3886⟩,⟨⟨Z1254,Z5779,Z1254,Z1254⟩,⟨Z2229,Z7089,Z2229,Z2229⟩,(R u54 Z3167 54),Z4573⟩⟩,⟨⟨⟨Z308,Z5056,Z308,Z308⟩,⟨(R u85 Z1506 85),Z6135,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2436 112),Z7519,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3536⟩,⟨⟨(R Z694 u10 10),Z5312,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6528,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u54 Z2750 54),Z3771⟩,⟨⟨(R u83 Z1022 83),Z5603,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2016,Z6953,Z2016,Z2016⟩,(R (R Z3025 u51 51) u57 57),Z4029⟩,⟨⟨Z1316,Z5811,Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R Z7141 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3234,Z4645⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5097,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1535 32),Z6294,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2481 112),(R Z7548 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3577⟩,⟨⟨(R u75 Z763 75),Z5386,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1815 u67 67),Z6604,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u54 Z2843 54),Z3823⟩,⟨⟨(R u85 Z1129 85),Z5704,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2067 112),Z7006,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,Z4185⟩,⟨⟨Z1355,Z5833,Z1355,Z1355⟩,⟨Z2330,Z7161,Z2330,Z2330⟩,Z3317,Z4721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u75 Z1389 75),Z5850,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2335,Z7171,Z2335,Z2335⟩,Z3322⟩,⟨⟨(R Z405 u68 68),Z5138,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1556 96),Z6316,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2487 112),(R Z7562 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5394,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u4 Z1828 4),Z6624,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z2887 u118 118) u119 119),Z3832⟩,⟨⟨(R (R Z1170 u19 19) u21 21),Z5720,(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨Z2084,(R Z7012 u119 119),Z2084,Z2084⟩,Z3078,Z4249⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4828,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1426 32),Z6030,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2361 48),Z7453,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3375⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5203,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1601 96),Z6358,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2615 113),Z7710,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩,⟨⟨Z921,Z5476,Z921,Z921⟩,⟨Z1899,Z6704,Z1899,Z1899⟩,Z2958,Z3871⟩,⟨⟨Z1224,Z5752,Z1224,Z1224⟩,⟨(R u74 Z2172 74),Z7071,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R (R Z3131 u53 53) u57 57),Z4489⟩⟩,⟨⟨⟨Z292,Z4910,Z292,Z292⟩,⟨Z1479,(R Z6088 u119 119),Z1479,Z1479⟩,⟨(R u48 Z2408 48),Z7473,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3455⟩,⟨⟨(R Z644 u9 9),Z5283,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1649 96),Z6500,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2672,Z3706⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5548,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6937,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z2994,Z3973⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5788,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u75 Z2235 75),Z7119,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3203,Z4605⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5063,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u85 Z1512 85),Z6144,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2467 48),Z7533,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3545⟩,⟨⟨(R u74 Z704 74),Z5359,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6574,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3795⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5631,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2027 u119 119),Z6983,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3037,Z4085⟩,⟨⟨(R u74 Z1336 74),Z5816,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2286 112),Z7146,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3261 u119 119),Z4689⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4768,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u83 Z1397 83),Z5857,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2341,Z7404,Z2341,Z2341⟩,Z3326⟩,⟨⟨(R u74 Z500 74),Z5145,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1560 96),Z6324,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2509 113),Z7566,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5404,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1865 u98 98),Z6644,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u113 Z2921 113),Z3854⟩,⟨⟨(R u85 (R u83 Z1185 83) 85),Z5729,(R u85 (R u83 Z1185 83) 85),(R u85 (R u83 Z1185 83) 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7018 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3094,Z4293⟩⟩,⟨⟨⟨Z251,Z4854,Z251,Z251⟩,⟨(R u96 Z1440 96),Z6048,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2376 112),Z7458,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3386⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5231,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),Z6370,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2645,Z7720,Z2645,Z2645⟩,Z3661⟩,⟨⟨Z927,Z5483,Z927,Z927⟩,⟨(R (R Z1923 u69 69) u117 117),Z6886,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R Z2967 u50 50) u57 57),Z3878⟩,⟨⟨(R u96 Z1236 96),Z5764,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z7078 u119 119),Z2203,Z2203⟩,(R Z3152 u117 117),Z4512⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4927,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1490 u21 21),Z6110,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2429 112),(R Z7484 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3465⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5294,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z6508,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2676,Z3760⟩,⟨⟨Z989,Z5561,Z989,Z989⟩,⟨Z1990,Z6943,Z1990,Z1990⟩,Z2998,Z3993⟩,⟨⟨(R Z1302 u81 81),Z5794,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2249 48),(R Z7124 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3222,Z4620⟩⟩,⟨⟨⟨Z346,Z5069,Z346,Z346⟩,⟨(R u32 Z1521 32),(R Z6156 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2474 112),Z7538,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨Z724,Z5368,Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6586 u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2807,Z3813⟩,⟨⟨(R u54 Z1111 54),Z5668,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u48 Z2039 48),(R Z6988 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3044,Z4129⟩,⟨⟨Z1340,Z5826,Z1340,Z1340⟩,⟨Z2313,Z7151,Z2313,Z2313⟩,(R u48 (R u32 Z3280 32) 48),Z4701⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z4779,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u75 Z1402 75),Z5864,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2345,Z7409,Z2345,Z2345⟩,Z3335⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5152,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1575 32),(R Z6336 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7701 u119 119),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5413,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,(R u113 Z2930 113),Z3861⟩,⟨⟨(R u32 Z1209 32),Z5738,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2133 u73 73),(R Z7023 u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3105,Z4349⟩⟩,⟨⟨⟨Z263,Z4865,Z263,Z263⟩,⟨(R u96 Z1450 96),Z6067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2388 112),Z7462,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3432⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5253,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1628 32),Z6380,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7773,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3668⟩,⟨⟨(R Z932 u81 81),Z5503,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u54 Z1934 54),Z6893,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2978,Z3882⟩,⟨⟨(R u96 Z1244 96),Z5768,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2224 75),Z7086,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3157 u117 117),Z4536⟩⟩,⟨⟨⟨Z302,Z5027,Z302,Z302⟩,⟨(R u85 Z1501 85),Z6128,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2433 112),Z7515,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3495⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5305,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z6522,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2680,Z3765⟩,⟨⟨(R u83 Z1016 83),Z5565,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z2004,Z6950,Z2004,Z2004⟩,Z3009,Z4013⟩,⟨⟨Z1307,Z5807,Z1307,Z1307⟩,⟨(R u48 Z2261 48),Z7137,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3228,Z4633⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5077,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1531 32),Z6164,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2478 112),Z7543,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3572⟩,⟨⟨(R Z749 u11 11),Z5376,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1808,Z6596,Z1808,Z1808⟩,(R (R Z2813 u51 51) u53 53),Z3820⟩,⟨⟨(R u85 Z1124 85),Z5684,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2061 112),Z7002,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3049,Z4169⟩,⟨⟨(R u74 Z1347 74),Z5830,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2327,Z7157,Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112),Z4713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4804,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z5871,Z1413,Z1413⟩,⟨(R u48 Z2350 48),Z7438,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352⟩,⟨⟨(R u75 Z544 75),Z5185,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1581 32),Z6344,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2574 u98 98) u118 118),Z7705,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3639⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5417,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1893 u33 33),(R Z6692 u119 119),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u113 Z2937 113),Z3867⟩,⟨⟨(R u32 Z1216 32),Z5744,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u34 Z2138 34),(R Z7033 u119 119),(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3121,Z4417⟩⟩,⟨⟨⟨Z284,Z4882,Z284,Z284⟩,⟨(R u96 Z1457 96),Z6074,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2402 48),Z7467,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3446⟩,⟨⟨Z626,Z5266,Z626,Z626⟩,⟨(R u96 Z1645 96),Z6396,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2668,(R Z7812 u119 119),Z2668,Z2668⟩,Z3699⟩,⟨⟨(R u83 Z969 83),Z5540,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1959,Z6898,Z1959,Z1959⟩,Z2988,Z3894⟩,⟨⟨Z1255,Z5783,Z1255,Z1255⟩,⟨(R u75 Z2230 75),(R Z7091 u119 119),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u54 Z3175 54),Z4581⟩⟩,⟨⟨⟨Z309,Z5057,Z309,Z309⟩,⟨(R u85 Z1507 85),Z6136,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2437 112),Z7520,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3538⟩,⟨⟨Z695,Z5330,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u54 Z2754 54),Z3773⟩,⟨⟨(R u83 Z1024 83),Z5622,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2018,(R Z6955 u119 119),Z2018,Z2018⟩,Z3028,Z4033⟩,⟨⟨(R Z1328 u10 10),Z5812,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2275 112),Z7142,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3235,Z4648⟩⟩,⟨⟨⟨Z377,Z5104,Z377,Z377⟩,⟨(R u96 Z1546 96),Z6296,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2482 112),Z7551,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589⟩,⟨⟨(R u75 Z768 75),Z5387,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1817 u67 67),Z6608,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u54 Z2844 54),Z3824⟩,⟨⟨(R Z1147 u118 118),Z5707,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2071 112),Z7007,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3054,Z4197⟩,⟨⟨Z1360,Z5835,Z1360,Z1360⟩,⟨Z2331,Z7162,Z2331,Z2331⟩,Z3318,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4760,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5854,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z2338,Z7400,Z2338,Z2338⟩,Z3323⟩,⟨⟨(R u74 Z496 74),Z5141,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1557 96),Z6318,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z7563 u119 119),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5395,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z6628,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,(R (R Z2888 u118 118) u119 119),Z3847⟩,⟨⟨(R u85 (R u83 Z1175 83) 85),Z5724,(R u85 (R u83 Z1175 83) 85),(R u85 (R u83 Z1175 83) 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7013,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3080,Z4269⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4839,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),Z6042,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2363 48),Z7454,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3382⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5225,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1602 96),Z6359,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z7711,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3647⟩,⟨⟨Z922,Z5478,Z922,Z922⟩,⟨(R Z1919 u69 69),Z6708,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2959,Z3874⟩,⟨⟨(R u96 Z1229 96),Z5757,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2183 u98 98),Z7073,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3141,Z4493⟩⟩,⟨⟨⟨Z293,Z4911,Z293,Z293⟩,⟨Z1485,Z6092,Z1485,Z1485⟩,⟨(R u48 Z2409 48),(R Z7475 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3456⟩,⟨⟨Z648,Z5286,Z648,Z648⟩,⟨(R u96 Z1650 96),Z6502,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2673,Z3756⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5551,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1977,Z6938,Z1977,Z1977⟩,Z2995,Z3977⟩,⟨⟨Z1281,Z5789,Z1281,Z1281⟩,⟨Z2236,Z7120,Z2236,Z2236⟩,(R Z3208 u118 118),Z4609⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5066,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1515,Z6146,Z1515,Z1515⟩,⟨(R u48 Z2471 48),(R Z7535 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3553⟩,⟨⟨Z707,Z5360,Z707,Z707⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6576,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,Z2795,Z3799⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5634,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2028 u119 119),Z6984,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3041,Z4101⟩,⟨⟨Z1337,Z5823,Z1337,Z1337⟩,⟨(R u112 Z2287 112),(R Z7148 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3262 u119 119),Z4693⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4774,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u75 Z1398 75),Z5858,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2342,Z7405,Z2342,Z2342⟩,Z3327⟩,⟨⟨(R u74 Z503 74),Z5146,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1561 96),Z6326,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2512 113),Z7697,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5405,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6648,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u113 Z2924 113),Z3855⟩,⟨⟨(R u85 (R u83 Z1186 83) 85),Z5730,(R u85 (R u83 Z1186 83) 85),(R u85 (R u83 Z1186 83) 85)⟩,⟨Z2110,Z7019,Z2110,Z2110⟩,Z3101,Z4297⟩⟩,⟨⟨⟨Z256,Z4858,Z256,Z256⟩,⟨(R u96 Z1444 96),Z6058,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2378 112),Z7459,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3388⟩,⟨⟨Z565,Z5234,Z565,Z565⟩,⟨(R u96 Z1606 96),Z6372,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2646,Z7721,Z2646,Z2646⟩,Z3663⟩,⟨⟨Z928,Z5490,Z928,Z928⟩,⟨Z1924,Z6887,Z1924,Z1924⟩,(R (R Z2968 u50 50) u57 57),Z3879⟩,⟨⟨(R u96 Z1238 96),Z5765,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,Z7079,Z2217,Z2217⟩,(R Z3153 u117 117),Z4521⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4932,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1492 u21 21),Z6112,(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨(R u112 Z2430 112),(R Z7485 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3467⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5298,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),Z6512,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2677,Z3762⟩,⟨⟨(R u4 Z1001 4),Z5562,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1993,Z6944,Z1993,Z1993⟩,Z2999,Z3997⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5798,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2254 48),Z7125,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3224,Z4625⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5070,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z6158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2475 112),Z7539,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩,⟨⟨Z738,Z5369,Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6588 u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2808 u51 51) u53 53),Z3816⟩,⟨⟨(R u54 Z1113 54),Z5669,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u48 Z2048 48),Z6990,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3046,Z4148⟩,⟨⟨(R u74 Z1341 74),Z5827,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2314,Z7152,Z2314,Z2314⟩,(R u48 (R u32 Z3283 32) 48),Z4705⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z4780,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5865,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2346,Z7410,Z2346,Z2346⟩,Z3337⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5173,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1576 32),Z6338,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2550 113),Z7702,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨Z883,Z5414,Z883,Z883⟩,⟨Z1873,Z6668,Z1873,Z1873⟩,(R u113 Z2933 113),Z3863⟩,⟨⟨(R u32 Z1210 32),Z5741,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u73 73),Z7025,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3108,Z4389⟩⟩,⟨⟨⟨Z267,Z4874,Z267,Z267⟩,⟨(R u96 Z1451 96),Z6069,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2389 112),(R Z7464 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3434⟩,⟨⟨Z618,Z5263,Z618,Z618⟩,⟨(R u32 Z1642 32),(R Z6388 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7776,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3670⟩,⟨⟨(R Z933 u81 81),Z5505,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u54 (R u34 Z1936 34) 54),Z6894,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,Z2984,Z3884⟩,⟨⟨(R u96 Z1245 96),Z5775,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2226,Z7087,Z2226,Z2226⟩,Z3158,Z4549⟩⟩,⟨⟨⟨Z303,Z5052,Z303,Z303⟩,⟨Z1502,Z6133,Z1502,Z1502⟩,⟨(R u112 Z2434 112),Z7516,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3496⟩,⟨⟨Z671,Z5306,Z671,Z671⟩,⟨(R u96 Z1658 96),Z6524,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u54 Z2748 54),Z3767⟩,⟨⟨(R u83 Z1017 83),Z5580,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z2007,Z6951,Z2007,Z2007⟩,Z3018,Z4017⟩,⟨⟨Z1309,Z5809,Z1309,Z1309⟩,⟨(R u112 Z2269 112),Z7138,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3229,Z4637⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5078,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),Z6166,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2479 112),Z7544,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3574⟩,⟨⟨(R u75 Z761 75),Z5380,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1813 u67 67),Z6598,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2840,Z3821⟩,⟨⟨(R u85 Z1126 85),Z5702,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2064 112),Z7003,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3050,Z4172⟩,⟨⟨(R u74 Z1350 74),Z5831,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2328,(R Z7159 u119 119),Z2328,Z2328⟩,(R u112 (R u96 Z3309 96) 112),Z4717⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z4820,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1414 32),Z5872,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2351 48),(R Z7440 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3357⟩,⟨⟨(R u75 Z545 75),Z5186,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1582 32),Z6346,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2603 113),Z7706,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5453,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6696 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u113 Z2939 113),Z3868⟩,⟨⟨(R u32 Z1218 32),Z5745,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2141 34),Z7034,(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R (R Z3126 u53 53) u57 57),Z4449⟩⟩,⟨⟨⟨Z285,Z4897,Z285,Z285⟩,⟨(R u96 Z1458 96),Z6076,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2404 48),Z7468,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3447⟩,⟨⟨Z627,Z5267,Z627,Z627⟩,⟨(R u96 Z1646 96),Z6398,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2669,(R Z7813 u119 119),Z2669,Z2669⟩,Z3701⟩,⟨⟨(R u83 Z971 83),Z5541,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6899,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z2989,Z3902⟩,⟨⟨(R Z1275 u9 9),Z5784,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u75 Z2231 75),Z7092,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u54 Z3176 54),Z4589⟩⟩,⟨⟨⟨Z310,Z5060,Z310,Z310⟩,⟨Z1508,Z6138,Z1508,Z1508⟩,⟨(R u48 Z2457 48),Z7521,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3539⟩,⟨⟨(R Z697 u10 10),Z5336,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u34 Z1723 34),Z6532,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3774⟩,⟨⟨(R Z1041 u68 68),Z5624,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2024 u119 119),Z6956,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3031,Z4041⟩,⟨⟨Z1329,Z5813,Z1329,Z1329⟩,⟨(R u112 Z2279 112),Z7143,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3236,Z4657⟩⟩,⟨⟨⟨(R Z400 u68 68),Z5105,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1547 96),Z6306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2483 112),(R Z7553 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3591⟩,⟨⟨Z774,Z5388,Z774,Z774⟩,⟨Z1818,(R Z6614 u119 119),Z1818,Z1818⟩,Z2846,Z3829⟩,⟨⟨Z1148,Z5712,Z1148,Z1148⟩,⟨(R u112 Z2073 112),Z7008,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3055,Z4221⟩,⟨⟨(R (R Z1381 u11 11) u19 19),Z5836,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨Z2332,(R Z7167 u119 119),Z2332,Z2332⟩,Z3319,Z4751⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23874 ok23874)
