import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20270 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 9002677717688710758412) (lf 1589410) (lf 1589410)) (node (lf 8120639513) (lf 1098989367538040868) (lf 8120639513) (lf 8120639513)) (lf 132506789159081) (lf 3408249)) (node (node (lf 679963) (lf 693632410759413774) (lf 679963) (lf 679963)) (node (lf 12819226783) (lf 1126007667169984562) (lf 12819226783) (lf 12819226783)) (lf 136905641074869) (lf 774708756708950046)) (node (node (lf 12751986842) (lf 1062930883168059412) (lf 12751986842) (lf 12751986842)) (lf 59928551661581) (lf 3219847) (lf 981884785264377910)) (node (node (lf 7583703087) (lf 1098962979258662938) (lf 7583703087) (lf 7583703087)) (lf 1761478) (lf 3473729) (lf 1098959681596850196))) (node (node (node (lf 24740957921293) (lf 909804095509135372) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439015923739) (lf 129749620244518) (lf 32439015923739) (lf 32439015923739)) (lf 68726792233005) (lf 734170311808974864)) (node (node (lf 116560313417877) (lf 8707745986390446866446) (lf 116560313417877) (lf 116560313417877)) (node (lf 46734412161093) (lf 137447141425202) (lf 46734412161093) (lf 46734412161093)) (lf 139654554370230) (lf 981877088682983464)) (node (node (lf 1384489) (lf 9003074038853966594068) (lf 1384489) (lf 1384489)) (lf 12322848423588720623686) (lf 3293455) (lf 963880284506996808)) (node (node (lf 32439284441139) (lf 84667898675226) (lf 32439284441139) (lf 32439284441139)) (lf 50033349713947) (lf 3162443) (lf 5503336481))) (node (node (node (lf 43433863553039) (lf 1125976880844193804) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 134148203888678) (lf 4094074925) (lf 4094074925)) (lf 16107815086) (lf 756694357796782104)) (node (node (lf 3959660571) (lf 9002704743684521541652) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453701) (lf 1126007667170099268) (lf 44535120453701) (lf 44535120453701)) (lf 68727731871803) (lf 1080958479508570156)) (node (node (lf 1342130966965370923) (lf 134148203528214) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 7583965201) (lf 3408159) (lf 1135020366734786638)) (node (node (lf 64325524299813) (lf 1098962979259039770) (lf 64325524299813) (lf 64325524299813)) (lf 1745053) (lf 3359063) (lf 74770146312200))) (node (node (node (lf 82209907429036952849072136) (lf 8707773006888699510796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 1062960569982205994) (lf 4228341815) (lf 4228341815)) (lf 7852679219) (lf 878297595318222876)) (node (node (lf 10478020867438799912972) (lf 1044916484390043668) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1663051) (lf 1126035154961088594) (lf 1663051) (lf 1663051)) (lf 16980599029) (lf 900818892459933748)) (node (node (lf 129754989985965) (lf 1107994367903711254) (lf 129754989985965) (lf 129754989985965)) (lf 12544308436063486623764) (lf 3309867) (lf 1144034163059310682)) (node (node (lf 65424633258007) (lf 137447141097508) (lf 65424633258007) (lf 65424633258007)) (lf 1589410) (lf 3342691) (lf 1098953083654127624)))) (node (node (node (node (lf 40134926082057) (lf 1062926485121318924) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622839) (lf 134148203888676) (lf 16711622839) (lf 16711622839)) (lf 131957033337000) (lf 3187075)) (node (node (lf 3557007381) (lf 1125977980355788814) (lf 3557007381) (lf 3557007381)) (node (lf 96718788214909369626001440) (lf 1098987168514752562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138554908508340) (lf 963877533244899358)) (node (node (lf 270365) (lf 8707745989688981749780) (lf 270365) (lf 270365)) (lf 130305886871749) (lf 3449251) (lf 954865386523361338)) (node (node (lf 7583703081) (lf 84667898576922) (lf 7583703081) (lf 7583703081)) (lf 5973401673) (lf 3178821) (lf 84671052791834))) (node (node (node (lf 1207006484530069517) (lf 1125976880844144652) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 94905178124558541550665754) (lf 909834881834975270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 139104396091565) (lf 878297594512916496)) (node (node (lf 47832447049751) (lf 81367216078868) (lf 47832447049751) (lf 47832447049751)) (node (lf 112163609419970) (lf 1099008059235991602) (lf 112163609419970) (lf 112163609419970)) (lf 113643749955258445950812216) (lf 783720904101576748)) (node (node (lf 57727112241189) (lf 84665750994966) (lf 57727112241189) (lf 57727112241189)) (lf 113813078204559) (lf 3457297) (lf 927853684363739212)) (node (node (lf 7717953587) (lf 7453367395972985421850) (lf 7717953587) (lf 7717953587)) (lf 12765696389844702937114) (lf 3342667) (lf 137447141163041))) (node (node (node (lf 96217938927759) (lf 76971317280780) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 107756703334442) (lf 8389107757) (lf 8389107757)) (lf 13577380161132188991536) (lf 878304192119652376)) (node (node (lf 6107389979) (lf 81367216193556) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 909835981883523142) (lf 57729259986953) (lf 57729259986953)) (lf 140204578660539) (lf 810743601377476654)) (node (node (lf 33538124898341) (lf 107756703334422) (lf 33538124898341) (lf 33538124898341)) (lf 7718215763) (lf 3227941) (lf 1080980469741125716)) (node (node (lf 134702859460757) (lf 9224470999834437779482) (lf 134702859460757) (lf 134702859460757)) (lf 1135026967093543068) (lf 3318163) (lf 1098953083654012936))) (node (node (node (lf 97316510998665) (lf 1062926485121810444) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228309039) (lf 134148203888682) (lf 4228309039) (lf 4228309039)) (lf 8255332435) (lf 900809546141335580)) (node (node (lf 10537361549) (lf 882786895388819476) (lf 10537361549) (lf 10537361549)) (lf 1486246157188956235) (lf 16980484285) (lf 954870335466537012)) (node (node (lf 26941189349415) (lf 127550328815638) (lf 26941189349415) (lf 26941189349415)) (lf 16443416725) (lf 3326259) (lf 1144052854756982908)) (node (node (lf 135252682408119) (lf 5503336484) (lf 135252682408119) (lf 135252682408119)) (lf 7986798663) (lf 3178861) (lf 1107960283043348488)))) (node (node (node (node (lf 110511187435657) (lf 7231817308207136849932) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524441) (lf 1126034055449444388) (lf 12416524441) (lf 12416524441)) (lf 7315742763) (lf 3391869)) (node (node (lf 46731190542357) (lf 909805195020877838) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548473) (lf 1062960569982206002) (lf 1548473) (lf 1548473)) (lf 113039213249465437307715638) (lf 774711505823563816)) (node (node (lf 160531650773029) (lf 909808494092828692) (lf 160531650773029) (lf 160531650773029)) (lf 15906480325) (lf 3178761) (lf 981891933633462330)) (node (node (lf 11879702673) (lf 84665751126042) (lf 11879702673) (lf 11879702673)) (lf 5973385241) (lf 3342661) (lf 8657453092))) (node (node (node (lf 112711552966797) (lf 1098955282677284876) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 1107993268392067110) (lf 137451705696443) (lf 137451705696443)) (lf 131957301805228) (lf 918823943845543952)) (node (node (lf 84628054252200188107194376) (lf 693635708891643924) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468229558850879559) (lf 1126034055449444402) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 136905775456441) (lf 900814494413422636)) (node (node (lf 128105521160329) (lf 5503221782) (lf 128105521160329) (lf 128105521160329)) (lf 5436465229) (lf 3490073) (lf 981896879892283468)) (node (node (lf 7718002739) (lf 9224254827052323602458) (lf 7718002739) (lf 7718002739)) (lf 138003407790235) (lf 3359055) (lf 5682227753418909384712))) (node (node (node (lf 95668115996815) (lf 1107962482066341900) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107357) (lf 129749620244522) (lf 12685107357) (lf 12685107357)) (lf 16175177961) (lf 954870333587488792)) (node (node (lf 119857371906203) (lf 81369363677204) (lf 119857371906203) (lf 119857371906203)) (node (lf 128106595147973) (lf 1062960569982271562) (lf 128106595147973) (lf 128106595147973)) (lf 139654822838458) (lf 963877534318641198)) (node (node (lf 59926403964941) (lf 127550328553494) (lf 59926403964941) (lf 59926403964941)) (lf 12470512453668972429395) (lf 3211559) (lf 981902379597906006)) (node (node (lf 134153036538004) (lf 5503238180) (lf 134153036538004) (lf 134153036538004)) (lf 6376054863) (lf 3473761) (lf 74772293959688))) (node (node (node (lf 188437) (lf 9224434963340837355532) (lf 188437) (lf 188437)) (node (lf 8523341855) (lf 1126034055449444394) (lf 8523341855) (lf 8523341855)) (lf 68727597867093) (lf 954870333855924252)) (node (node (lf 12684861581) (lf 1062930883167993876) (lf 12684861581) (lf 12684861581)) (lf 119860459299010) (lf 17114816759) (lf 981891933230809140)) (node (node (lf 11142112670088899641358) (lf 137447141425174) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 48934106587207) (lf 3473717) (lf 76974471397388)) (node (node (lf 3825655849) (lf 909834881834975268) (lf 3825655849) (lf 3825655849)) (lf 57731273269289) (lf 3408241) (lf 5682263784414951669772)))) (node (node (node (node (lf 109961364504713) (lf 9224065668171392303116) (lf 109961364504713) (lf 109961364504713)) (node (lf 34638576115755) (lf 108856349179942) (lf 34638576115755) (lf 34638576115755)) (lf 1941613) (lf 3506557)) (node (node (lf 117110136316053) (lf 1098956382189010958) (lf 117110136316053) (lf 117110136316053)) (node (lf 1614019) (lf 127550328815666) (lf 1614019) (lf 1614019)) (lf 140204310192311) (lf 900827139132686376)) (node (node (lf 56628540203047) (lf 1044916484390404116) (lf 56628540203047) (lf 56628540203047)) (lf 1062962225558880396) (lf 3293453) (lf 1144016570873266234)) (node (node (lf 16174686381) (lf 1062934181702877210) (lf 16174686381) (lf 16174686381)) (lf 1794139) (lf 3293511) (lf 5503238177))) (node (node (node (lf 112161730035853) (lf 76971317215244) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124085) (lf 1098989367538040870) (lf 4094124085) (lf 4094124085)) (lf 16174932143) (lf 1116982327450206224)) (node (node (lf 101165338624136) (lf 7231817312605183361044) (lf 101165338624136) (lf 101165338624136)) (node (lf 113263121064130) (lf 8707773037675025088580) (lf 113263121064130) (lf 113263121064130)) (lf 136905574121656) (lf 954857689941966892)) (node (node (lf 127555698237576) (lf 3355754518) (lf 127555698237576) (lf 127555698237576)) (lf 7583965261) (lf 3473693) (lf 1144026466477916236)) (node (node (lf 29140480991253) (lf 8707773014585280905242) (lf 29140480991253) (lf 29140480991253)) (lf 2072795) (lf 3391829) (lf 666607514057605128))) (node (node (node (lf 1187857) (lf 8707745985290935238668) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 909834881834975274) (lf 16980091061) (lf 16980091061)) (lf 132506990739632) (lf 734173611149213724)) (node (node (lf 15944730714125) (lf 81367216209940) (lf 15944730714125) (lf 15944730714125)) (node (lf 127556839325892) (lf 1062977062656868434) (lf 127556839325892) (lf 127556839325892)) (lf 14020102025499227619388) (lf 1135002774548742190)) (node (node (lf 90673421238059478307602444) (lf 891820483057057814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 46734814781461) (lf 3424553) (lf 1144031966183538774)) (node (node (lf 34638307680295) (lf 111055640805412) (lf 34638307680295) (lf 34638307680295)) (lf 729169) (lf 3162467) (lf 909801896485994504))) (node (node (node (lf 221207) (lf 78067875889166) (lf 221207) (lf 221207)) (node (lf 17114325179) (lf 1044942872669356082) (lf 17114325179) (lf 17114325179)) (lf 13724936103172250681428) (lf 1080971123422527516)) (node (node (lf 86441664369572614550798350) (lf 891794094777843732) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 59928820162635) (lf 1056895) (lf 837769597188259894)) (node (node (lf 1450033) (lf 882790193923653658) (lf 1450033) (lf 1450033)) (lf 65426781003799) (lf 3350935) (lf 81372517908500)) (node (node (lf 3825639449) (lf 108857154650148) (lf 3825639449) (lf 3825639449)) (lf 13282160193960348811304) (lf 3178869) (lf 666609714020384780))))) (node (node (node (node (node (lf 1122313) (lf 9224038646573628030988) (lf 1122313) (lf 1122313)) (node (lf 12416639157) (lf 1126010965704917028) (lf 12416639157) (lf 12416639157)) (lf 136904835670185) (lf 3424633)) (node (node (lf 679987) (lf 78068681310222) (lf 679987) (lf 679987)) (node (lf 17114325167) (lf 108857154650162) (lf 17114325167) (lf 17114325167)) (lf 138555110105300) (lf 837759151492251678)) (node (node (lf 104464276209806) (lf 1098959680723894292) (lf 104464276209806) (lf 104464276209806)) (lf 12249124497688531386380) (lf 3252619) (lf 1135007172595253302)) (node (node (lf 3288703017) (lf 1125984577425539098) (lf 3288703017) (lf 3288703017)) (lf 2015447) (lf 3506497) (lf 3355713558))) (node (node (node (lf 42333143965709) (lf 76971317166092) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949035) (lf 134148203626534) (lf 67623924949035) (lf 67623924949035)) (lf 13429788193594314407980) (lf 734172510832263184)) (node (node (lf 30238650343447) (lf 1062927584633438222) (lf 30238650343447) (lf 30238650343447)) (node (lf 178125984563269) (lf 1062977062656868402) (lf 178125984563269) (lf 178125984563269)) (lf 2039929) (lf 981891932425502760)) (node (node (lf 26940786663461) (lf 9224434967738883866644) (lf 26940786663461) (lf 26940786663461)) (lf 12322848423588720623630) (lf 3375377) (lf 981894680869027912)) (node (node (lf 3691421747) (lf 1062934181702942746) (lf 3691421747) (lf 3691421747)) (lf 67626072694811) (lf 3195211) (lf 8657715250))) (node (node (node (lf 43433863667727) (lf 882782497342373900) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 135247849734182) (lf 4094074909) (lf 4094074909)) (lf 17047339182) (lf 774708756306296856)) (node (node (lf 6107144219) (lf 9224065672569438814228) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964805) (lf 9003074065242245660740) (lf 48933166964805) (lf 48933166964805)) (lf 69827243499579) (lf 1116987276527599660)) (node (node (lf 1417261) (lf 135247849373718) (lf 1417261) (lf 1417261)) (lf 50033618231379) (lf 3522847) (lf 963886881576763476)) (node (node (lf 64324987297813) (lf 1125984577425915930) (lf 64324987297813) (lf 64324987297813)) (lf 2072781) (lf 3359067) (lf 74772293795848))) (node (node (node (lf 82209907429036952849055752) (lf 9002920912068589207564) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341807) (lf 1098989367538040874) (lf 4228341807) (lf 4228341807)) (lf 8255365235) (lf 810737553593761820)) (node (node (lf 86322065875085) (lf 1062930883167961108) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081294923) (lf 9224471044914414518380) (lf 50033081294923) (lf 50033081294923)) (lf 16980599021) (lf 918833290969448500)) (node (node (lf 129754184654988) (lf 111056177938454) (lf 129754184654988) (lf 129754184654988)) (lf 12544308436063486509076) (lf 3326251) (lf 1135039058432458864)) (node (node (lf 65425170161703) (lf 107756703334436) (lf 65425170161703) (lf 65425170161703)) (lf 7986815079) (lf 3178857) (lf 1125974681821003784)))) (node (node (node (node (lf 1188989886728896521) (lf 693631310845132812) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416622761) (lf 137447141425188) (lf 12416622761) (lf 12416622761)) (lf 136355079848104) (lf 3219847)) (node (node (lf 5704491029) (lf 78068681359374) (lf 5704491029) (lf 5704491029)) (node (lf 1564861) (lf 1107994367903711282) (lf 1564861) (lf 1564861)) (lf 2023543) (lf 981874339568369694)) (node (node (lf 270361) (lf 9002893894868871446548) (lf 270361) (lf 270361)) (lf 112713566560397) (lf 3482023) (lf 963872585778118714)) (node (node (lf 7583703057) (lf 1062934181702844442) (lf 7583703057) (lf 7583703057)) (lf 5973401625) (lf 3195205) (lf 1125984577425514522))) (node (node (node (lf 1207006484530167821) (lf 76969169698828) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 138001394393243) (lf 107757643005990) (lf 138001394393243) (lf 138001394393243)) (lf 132507057627309) (lf 810737552788455440)) (node (node (lf 1253401) (lf 882786895388655636) (lf 1253401) (lf 1253401)) (node (lf 116561655931074) (lf 1108015258624950322) (lf 116561655931074) (lf 116561655931074)) (lf 113643749955258445145505848) (lf 810742501865848876)) (node (node (lf 57727112224777) (lf 84667898478614) (lf 57727112224777) (lf 57727112224777)) (lf 13893197967) (lf 3490065) (lf 954875282128011340)) (node (node (lf 3959873587) (lf 882790194863439898) (lf 3959873587) (lf 3959873587)) (lf 16846119115) (lf 3391821) (lf 107757643005985))) (node (node (node (lf 113810124972175) (lf 1044912086343630860) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 108856349179946) (lf 8389107741) (lf 8389107741)) (lf 13577380161132188794928) (lf 900809545872900120)) (node (node (lf 102815008792731) (lf 882786895388770324) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120437257) (lf 9224281872839343685702) (lf 44535120437257) (lf 44535120437257)) (lf 139654890217690) (lf 837765199141748782)) (node (node (lf 24741897609229) (lf 108856349179926) (lf 24741897609229) (lf 24741897609229)) (lf 6107619411) (lf 3309861) (lf 1117009266760155220)) (node (node (lf 103366442524820) (lf 2818883620) (lf 103366442524820) (lf 103366442524820)) (lf 6376087639) (lf 3375457) (lf 74772293926920))) (node (node (node (lf 96766755192972) (lf 1107962482066604044) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228309023) (lf 137447141425194) (lf 4228309023) (lf 4228309023)) (lf 8255332403) (lf 918823944650850332)) (node (node (lf 103914386137229) (lf 909808493555695636) (lf 103914386137229) (lf 103914386137229)) (lf 1486246157188972619) (lf 2089087) (lf 963869287243235380)) (node (node (lf 34637770743847) (lf 129749620506646) (lf 34637770743847) (lf 34637770743847)) (lf 134704470204565) (lf 3375413) (lf 7527109346167288709164)) (node (node (lf 16510288055) (lf 129749620244516) (lf 16510288055) (lf 16510288055)) (lf 7986798631) (lf 3244397) (lf 1125974681821265928)))) (node (node (node (node (lf 110512261177481) (lf 7453178237092054122508) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622825) (lf 3355787302) (lf 16711622825) (lf 16711622825)) (lf 8255266891) (lf 3416479)) (node (node (lf 46732801155093) (lf 78070828908558) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548465) (lf 1098989367538040882) (lf 1548465) (lf 1548465)) (lf 140204444672215) (lf 783718705078321192)) (node (node (lf 160532187643941) (lf 8707773011286746021908) (lf 160532187643941) (lf 160532187643941)) (lf 13758931085) (lf 3211529) (lf 1080966176089964602)) (node (node (lf 16174686383) (lf 882790193923702810) (lf 16174686383) (lf 16174686383)) (lf 8120901705) (lf 3162439) (lf 3355754529))) (node (node (node (lf 94568470151309) (lf 76969169731596) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451571470490) (lf 108857154650150) (lf 137451571470490) (lf 137451571470490)) (lf 138554371571884) (lf 954852740864573456)) (node (node (lf 101715094446217) (lf 693635709025861652) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468229559387750471) (lf 1126035154961088562) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 136905641238713) (lf 918828892922937388)) (node (node (lf 101166882300040) (lf 134148203511830) (lf 101166882300040) (lf 101166882300040)) (lf 5436465225) (lf 3375389) (lf 1080976071694614604)) (node (node (lf 11289920815357227335731) (lf 7453376403172240179226) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 137453651968154) (lf 3539279) (lf 630578717441228808))) (node (node (node (lf 113260302041231) (lf 1125976880844259340) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091067) (lf 134148203626538) (lf 16980091067) (lf 16980091067)) (lf 16175177905) (lf 981874339165716504)) (node (node (lf 119859250954395) (lf 1062930883167944724) (lf 119859250954395) (lf 119859250954395)) (node (lf 110514274869385) (lf 1126010965704982602) (lf 110514274869385) (lf 110514274869385)) (lf 2072701) (lf 981880387217866798)) (node (node (lf 26941055082509) (lf 129749620244502) (lf 26941055082509) (lf 26941055082509)) (lf 1744981) (lf 3227943) (lf 1080981571400237142)) (node (node (lf 1499191) (lf 134148203528228) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3490145) (lf 1098953083654062088))) (node (node (node (lf 221205) (lf 9224470992137856385036) (lf 221205) (lf 221205)) (node (lf 12819325111) (lf 891820483057057842) (lf 12819325111) (lf 12819325111)) (lf 68727597867061) (lf 963859940924637212)) (node (node (lf 1302559) (lf 1098959680723828756) (lf 1302559) (lf 1302559)) (lf 119860593516738) (lf 17114816703) (lf 1080962877555081268)) (node (node (lf 11879702671) (lf 1126035154961088534) (lf 11879702671) (lf 11879702671)) (lf 52232641470535) (lf 3359035) (lf 78068681285646)) (node (node (lf 3825655833) (lf 107757643005988) (lf 3825655833) (lf 3825655833)) (lf 66528037642281) (lf 3457393) (lf 666609713080860684)))) (node (node (node (node (lf 109962438246537) (lf 76968632811532) (lf 109962438246537) (lf 109962438246537)) (node (lf 67624193450035) (lf 111055640870950) (lf 67624193450035) (lf 67624193450035)) (lf 68727060930637) (lf 3539325)) (node (node (lf 98966516727957) (lf 1107963581577969678) (lf 98966516727957) (lf 98966516727957)) (node (lf 1630403) (lf 129749620506674) (lf 1630403) (lf 1630403)) (lf 139654621749462) (lf 918826693899681832)) (node (node (lf 1324114368627277863) (lf 1062930883168321556) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 1695823) (lf 3326221) (lf 918844286085726280)) (node (node (lf 11879653521) (lf 1098962979258712090) (lf 11879653521) (lf 11879653521)) (lf 52232909905995) (lf 3342663) (lf 3355787297))) (node (node (node (lf 1171471) (lf 1044912086343565324) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 1126010965704917030) (lf 4094124077) (lf 4094124077)) (lf 17114456239) (lf 1134996725959720976)) (node (node (lf 1269787) (lf 7453178241490100633620) (lf 1269787) (lf 1269787)) (node (lf 117661167575234) (lf 9002920942854914785348) (lf 117661167575234) (lf 117661167575234)) (lf 2056315) (lf 963864889196724268)) (node (node (lf 32438747504683) (lf 108856349081622) (lf 32438747504683) (lf 32438747504683)) (lf 5436448785) (lf 3490077) (lf 954876383787122766)) (node (node (lf 64324987412517) (lf 9002920919765170602010) (lf 64324987412517) (lf 64324987412517)) (lf 1794205) (lf 3424597) (lf 666607514997129224))) (node (node (node (lf 82208726765350394861289480) (lf 9002893890470824935436) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12684992669) (lf 107757643005994) (lf 12684992669) (lf 12684992669)) (lf 7986913395) (lf 756694358065217564)) (node (node (lf 85835946946058649289785356) (lf 882786895388786708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 110514207752328) (lf 1126027458379579474) (lf 110514207752328) (lf 110514207752328)) (lf 14020102025499227553852) (lf 1135014320159031342)) (node (node (lf 130304007577741) (lf 107757643005974) (lf 130304007577741) (lf 130304007577741)) (lf 64327135158293) (lf 3162411) (lf 1080983768276009050)) (node (node (lf 65425170161715) (lf 5503270948) (lf 65425170161715) (lf 65425170161715)) (lf 12987084340326780502048) (lf 3195235) (lf 74772294025224))) (node (node (node (lf 417815) (lf 78068681195534) (lf 417815) (lf 417815)) (node (lf 12819292335) (lf 1062957271447273522) (lf 12819292335) (lf 12819292335)) (lf 13724918087124272185396) (lf 1116982328255512604)) (node (node (lf 105014032031887) (lf 909808493555761172) (lf 105014032031887) (lf 105014032031887)) (lf 59928551710789) (lf 1056893) (lf 918834390481076278)) (node (node (lf 3288719405) (lf 909811792090529818) (lf 3288719405) (lf 3288719405)) (lf 65426780905495) (lf 3375425) (lf 882786895388745748)) (node (node (lf 8120639541) (lf 1098987168514752548) (lf 8120639541) (lf 8120639541)) (lf 13282196222757367775272) (lf 3195253) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 22541666230281) (lf 76969169567756) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639145) (lf 127550328815652) (lf 12416639145) (lf 12416639145)) (lf 136355549880520) (lf 3449251)) (node (node (lf 1220629) (lf 78070828793870) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1044943972181000242) (lf 17114325151) (lf 17114325151)) (lf 138555110105268) (lf 878304192522305566)) (node (node (lf 12751986830) (lf 1125981278890770452) (lf 12751986830) (lf 12751986830)) (lf 12249124497688531337228) (lf 3318163) (lf 918836589504331834)) (node (node (lf 3288702993) (lf 84665751093274) (lf 3288702993) (lf 3288702993)) (lf 16510542022) (lf 3522881) (lf 5503197206))) (node (node (node (lf 42334217707533) (lf 1062926485121433612) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949019) (lf 135247849472038) (lf 67623924949019) (lf 67623924949019)) (lf 13429734148749316948012) (lf 756694357259911184)) (node (node (lf 47832447000599) (lf 1125977980356149262) (lf 47832447000599) (lf 47832447000599)) (node (lf 178126521434181) (lf 1099005860212703282) (lf 178126521434181) (lf 178126521434181)) (lf 66528440393833) (lf 1080956280485314600)) (node (node (lf 31338833174565) (lf 9224470996535902896148) (lf 31338833174565) (lf 31338833174565)) (lf 12322848423588720590862) (lf 3408145) (lf 1117002669690388552)) (node (node (lf 63225610018867) (lf 1098962979258777626) (lf 63225610018867) (lf 63225610018867)) (lf 67626072629275) (lf 3244363) (lf 127550328553505))) (node (node (node (lf 1215997190170869775) (lf 891789696731332620) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8389107765) (lf 137447141425190) (lf 8389107765) (lf 8389107765)) (lf 1974385) (lf 810737553325326360)) (node (node (lf 50031738724379) (lf 81366410887188) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259987013) (lf 9224434994127162933316) (lf 57729259987013) (lf 57729259987013)) (lf 114248139091603013227069530) (lf 1135001675037114412)) (node (node (lf 26941055131685) (lf 3355787286) (lf 26941055131685) (lf 26941055131685)) (lf 63228026200147) (lf 3178789) (lf 981901277938794580)) (node (node (lf 93091568025198314593337364) (lf 9003074042152501477402) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1679517) (lf 3391835) (lf 693629114908885000))) (node (node (node (lf 79724190736521) (lf 9224281840953506480140) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341791) (lf 1126010965704917034) (lf 4228341791) (lf 4228341791)) (lf 7986896979) (lf 819744752848519196)) (node (node (lf 10537361557) (lf 1098959680723795988) (lf 10537361557) (lf 10537361557)) (lf 58829979623499) (lf 16980549869) (lf 927840490224205876)) (node (node (lf 129754989961356) (lf 1107996566926999574) (lf 129754989961356) (lf 129754989961356)) (lf 16443416773) (lf 3457325) (lf 1135039060579942512)) (node (node (lf 65424633159703) (lf 108856349179940) (lf 65424633159703) (lf 65424633159703)) (lf 7047274567) (lf 3211625) (lf 882780299258789896)))) (node (node (node (node (lf 1188989886728962057) (lf 693631311247785996) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416622745) (lf 1099008059235991588) (lf 12416622745) (lf 12416622745)) (lf 8255283307) (lf 3244411)) (node (node (lf 5704687637) (lf 882783596854001678) (lf 5704687637) (lf 5704687637)) (node (lf 1564857) (lf 111056177938482) (lf 1564857) (lf 1564857)) (lf 66528440148023) (lf 981891931754414110)) (node (node (lf 270353) (lf 9224254823753788719124) (lf 270353) (lf 270353)) (lf 15906480331) (lf 3514795) (lf 963877535123947578)) (node (node (lf 11879702701) (lf 1098962979258679322) (lf 11879702701) (lf 11879702701)) (lf 5973385289) (lf 3227973) (lf 1125984577896005658))) (node (node (node (lf 95118293082253) (lf 76971317182476) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001528610971) (lf 1062957271447273510) (lf 138001528610971) (lf 138001528610971)) (lf 138554573168844) (lf 837759150552727568)) (node (node (lf 84628054252200188107210772) (lf 81369363562516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 116561924366530) (lf 1126029657402867762) (lf 116561924366530) (lf 116561924366530)) (lf 113643749955257345633878072) (lf 819749701120606252)) (node (node (lf 89464347826477860678582280) (lf 2818867222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13893165199) (lf 3408153) (lf 963882481382768716)) (node (node (lf 63225878470707) (lf 8707745992987516633114) (lf 63225878470707) (lf 63225878470707)) (lf 14698504347) (lf 3440973) (lf 1098986069003108385))) (node (node (node (lf 113811198713999) (lf 1062926485121548300) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 111055640870954) (lf 12685107381) (lf 12685107381)) (lf 13577380161131920359472) (lf 918823944382414872)) (node (node (lf 120409073901723) (lf 891794094777729044) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259970569) (lf 1107994367903809606) (lf 57729259970569) (lf 57729259970569)) (lf 139654890217658) (lf 918829992434565166)) (node (node (lf 59926403964965) (lf 111055640870934) (lf 59926403964965) (lf 59926403964965)) (lf 7718232147) (lf 3326245) (lf 1135023665269669972)) (node (node (lf 134153036562613) (lf 3355754532) (lf 134153036562613) (lf 134153036562613)) (lf 6376087631) (lf 3408225) (lf 1044909887320277000))) (node (node (node (lf 96766755192968) (lf 1125976880844521484) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341879) (lf 1099008059235991594) (lf 8523341879) (lf 8523341879)) (lf 7718199347) (lf 927831143905607708)) (node (node (lf 10537312397) (lf 81369363726356) (lf 10537312397) (lf 10537312397)) (lf 120410416455883) (lf 14093889002893577273406) (lf 963877534721294388)) (node (node (lf 25841409253391) (lf 134148203888662) (lf 25841409253391) (lf 25841409253391)) (lf 134154714382484) (lf 3391797) (lf 76974471331852)) (node (node (lf 16510337207) (lf 134148203626532) (lf 16510337207) (lf 16510337207)) (lf 6912794663) (lf 3285391) (lf 639588116256112652)))) (node (node (node (node (lf 110512261243017) (lf 693631313932140556) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622809) (lf 107756703268902) (lf 16711622809) (lf 16711622809)) (lf 8255266859) (lf 3441021)) (node (node (lf 46732801187861) (lf 1044913185855258638) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515697) (lf 1107996566926999602) (lf 1515697) (lf 1515697)) (lf 140204444672183) (lf 810740302842593320)) (node (node (lf 160532187676709) (lf 9002920916466635718676) (lf 160532187676709) (lf 160532187676709)) (lf 130305886822541) (lf 3293449) (lf 1116994973108994106)) (node (node (lf 11879686313) (lf 909811792090578970) (lf 11879686313) (lf 11879686313)) (lf 5973286937) (lf 3211591) (lf 108856349081633))) (node (node (node (lf 112160656195725) (lf 882782497342308364) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705688218) (lf 1107994367903711270) (lf 137451705688218) (lf 137451705688218)) (lf 17114734799) (lf 963877532305375248)) (node (node (lf 12349284500) (lf 693635709294297108) (lf 12349284500) (lf 12349284500)) (node (lf 1468229559387799623) (lf 891820483862380612) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 136905708437688) (lf 918841537910636588)) (node (node (lf 127555698294953) (lf 137447141048342) (lf 127555698294953) (lf 127555698294953)) (lf 5436465169) (lf 3391773) (lf 1117004868713644108)) (node (node (lf 1482805) (lf 891797394118197274) (lf 1482805) (lf 1482805)) (lf 1794261) (lf 3277139) (lf 630578720125583368))) (node (node (node (lf 113261375783055) (lf 7453367388276404027404) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058221) (lf 135247849472042) (lf 12685058221) (lf 12685058221)) (lf 16175145137) (lf 1116982327987077144)) (node (node (lf 119859250970779) (lf 1098959680723779604) (lf 119859250970779) (lf 119859250970779)) (node (lf 128106595147913) (lf 9003074068540780544074) (lf 128106595147913) (lf 128106595147913)) (lf 68727732084845) (lf 1080959579020197934)) (node (node (lf 59926672416805) (lf 135247849472022) (lf 59926672416805) (lf 59926672416805)) (lf 48933972369477) (lf 3309863) (lf 1135024764781297750)) (node (node (lf 31339772796967) (lf 3355787300) (lf 31339772796967) (lf 31339772796967)) (lf 8523604047) (lf 3514795) (lf 882780298319118344))) (node (node (node (lf 417813) (lf 666610813532012558) (lf 417813) (lf 417813)) (node (lf 12819325103) (lf 909834881834975282) (lf 12819325103) (lf 12819325103)) (lf 66528305913909) (lf 981874339434151964)) (node (node (lf 17044242358287) (lf 1125981278890704916) (lf 17044242358287) (lf 17044242358287)) (lf 1679437) (lf 17114783935) (lf 1116991674574110772)) (node (node (lf 12819226767) (lf 84665214205978) (lf 12819226767) (lf 12819226767)) (lf 65426781003847) (lf 3391803) (lf 78073983025166)) (node (node (lf 8120639543) (lf 1062957271447273508) (lf 8120639543) (lf 8120639543)) (lf 62129453998121) (lf 3482023) (lf 666609713215078412)))) (node (node (node (node (lf 109962438312073) (lf 76969169682444) (lf 109962438312073) (lf 109962438312073)) (node (lf 34638576050203) (lf 5503336486) (lf 34638576050203) (lf 34638576050203)) (lf 68727060930605) (lf 3359103)) (node (node (lf 116558702772373) (lf 1125977980355887118) (lf 116558702772373) (lf 116558702772373)) (node (lf 1663171) (lf 134148203888690) (lf 1663171) (lf 1663171)) (lf 139654621749430) (lf 927833893154439208)) (node (node (lf 1324114369164148775) (lf 1098959680724156436) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 44535523139655) (lf 3211535) (lf 918844288233209928)) (node (node (lf 16174686377) (lf 1125984577425588250) (lf 16174686377) (lf 16174686377)) (lf 52232909840411) (lf 3424585) (lf 137447141097505))) (node (node (node (lf 25840603766799) (lf 1062926485121482764) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 127550328815654) (lf 4094124061) (lf 4094124061)) (lf 17047617742) (lf 1135014318145765392)) (node (node (lf 32437673631771) (lf 693635711978651668) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661570228418) (lf 9224281871739832057924) (lf 117661570228418) (lf 117661570228418)) (lf 69827377979483) (lf 981879287706239020)) (node (node (lf 1342130966160048171) (lf 111055640772630) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 7583965257) (lf 3522845) (lf 963883583041880142)) (node (node (lf 64324987412501) (lf 9224281848650087874586) (lf 64324987412501) (lf 64324987412501)) (lf 1745101) (lf 3490133) (lf 666607517144612872))) (node (node (node (lf 82209907356971112272592904) (lf 9224254819355742208012) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980091053) (lf 1062957271447273514) (lf 16980091053) (lf 16980091053)) (lf 8255348851) (lf 774708756574732316)) (node (node (lf 10478020867438799962132) (lf 909808493555662868) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1044945627757707400) (lf 1099008059235991634) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 14020102025498824900668) (lf 819754099167117364)) (node (node (lf 130304812884109) (lf 1098986069003108374) (lf 130304812884109) (lf 130304812884109)) (lf 64327403610181) (lf 3195179) (lf 1117012565295038554)) (node (node (lf 30239992635415) (lf 129749620178980) (lf 30239992635415) (lf 30239992635415)) (lf 942187) (lf 3228003) (lf 1044909887320375304))) (node (node (node (lf 679959) (lf 78070828679182) (lf 679959) (lf 679959)) (node (lf 12819292319) (lf 1098986069003108402) (lf 12819292319) (lf 12819292319)) (lf 13724936101522781667380) (lf 1134996726765027356)) (node (node (lf 104464276209806) (lf 81369363791892) (lf 104464276209806) (lf 104464276209806)) (lf 42336231399437) (lf 1056889) (lf 954863187500105782)) (node (node (lf 3288719401) (lf 84667898560538) (lf 3288719401) (lf 3288719401)) (lf 103367511432038939215151126) (lf 3408193) (lf 81369363652628)) (node (node (lf 3825541145) (lf 111056177938468) (lf 3825541145) (lf 3825541145)) (lf 136905372803273) (lf 3211639) (lf 7453151215494289850380))))) (node (node (node (node (node (lf 40134926016521) (lf 76971317051404) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639129) (lf 129749620506660) (lf 12416639129) (lf 12416639129)) (lf 136355549880488) (lf 3506553)) (node (node (lf 1946361877) (lf 78068681326606) (lf 1946361877) (lf 1946361877)) (node (lf 499769) (lf 1062958370958917682) (lf 499769) (lf 499769)) (lf 136355885252788) (lf 918823944785068062)) (node (node (lf 270367) (lf 7453367392674450538516) (lf 270367) (lf 270367)) (lf 13758980293) (lf 3350935) (lf 927843788759089210)) (node (node (lf 7583703085) (lf 909811792090546202) (lf 7583703085) (lf 7583703085)) (lf 5973401685) (lf 3547567) (lf 8657715222))) (node (node (node (lf 42334217805837) (lf 1098955282677268492) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924883483) (lf 891820483057057830) (lf 67623924883483) (lf 67623924883483)) (lf 13429788191944845393964) (lf 774708755769425936)) (node (node (lf 5838921751) (lf 693635708220522516) (lf 5838921751) (lf 5838921751)) (node (lf 178126521466949) (lf 1126027458379579442) (lf 178126521466949) (lf 178126521466949)) (lf 113643749955258445950943320) (lf 1134999476013858856)) (node (node (lf 22542605918217) (lf 84664945688598) (lf 22542605918217) (lf 22542605918217)) (lf 13893198023) (lf 3440913) (lf 1135017068199903304)) (node (node (lf 3959857203) (lf 1125984577425653786) (lf 3959857203) (lf 3959857203)) (lf 12765696389844703002650) (lf 3293515) (lf 127552006717490))) (node (node (node (lf 1216014783430770703) (lf 909804095509250060) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094009373) (lf 1099008059235991590) (lf 4094009373) (lf 4094009373)) (lf 13577380161132188991568) (lf 837759151089598488)) (node (node (lf 50031738740763) (lf 81366679322644) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 9224471022924181962820) (lf 40136939708425) (lf 40136939708425)) (lf 140204713140411) (lf 1144008874291871788)) (node (node (lf 59926672416811) (lf 5503270934) (lf 59926672416811) (lf 59926672416811)) (lf 6107603027) (lf 3195173) (lf 981901280086278228)) (node (node (lf 134702591025301) (lf 9224434971037418749978) (lf 134702591025301) (lf 134702591025301)) (lf 2072733) (lf 3539291) (lf 74770146426888))) (node (node (node (lf 97316511015053) (lf 1044912086343893004) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341883) (lf 129749620506666) (lf 8523341883) (lf 8523341883)) (lf 7986896947) (lf 837759151358033948)) (node (node (lf 103914386186381) (lf 81367216242708) (lf 103914386186381) (lf 103914386186381)) (lf 1486246156383649867) (lf 16980549821) (lf 954862087988478004)) (node (node (lf 1433647) (lf 1126010965704917014) (lf 1433647) (lf 1433647)) (lf 14295802005) (lf 3359023) (lf 1135043456478969976)) (node (node (lf 12752191671) (lf 111055640870948) (lf 12752191671) (lf 12752191671)) (lf 7047274535) (lf 3309929) (lf 1062924286098554888)))) (node (node (node (node (lf 92919001391241) (lf 693631311784656908) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711622837) (lf 1126029657402867748) (lf 16711622837) (lf 16711622837)) (lf 7315742795) (lf 3375485)) (node (node (lf 29139004497941) (lf 891790796242960398) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564849) (lf 1044946171204288562) (lf 1564849) (lf 1564849)) (lf 113039213253971786519593046) (lf 1134996726899245086)) (node (node (lf 29140078370853) (lf 9002902902068126203924) (lf 29140078370853) (lf 29140078370853)) (lf 13758980237) (lf 3547567) (lf 981886984287633466)) (node (node (lf 11879702697) (lf 1125984577425555482) (lf 11879702697) (lf 11879702697)) (lf 8120901717) (lf 3293509) (lf 3355738145))) (node (node (node (lf 112711552868493) (lf 1062926485121449996) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 1098986069003108390) (lf 104466222637210) (lf 104466222637210)) (lf 138554573168812) (lf 900809545336029200)) (node (node (lf 84628054252200188107210760) (lf 1098959680723664916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 47834058006599) (lf 1108019656671526962) (lf 47834058006599) (lf 47834058006599)) (lf 136905775554793) (lf 837764099630121004)) (node (node (lf 89464347826477860678565896) (lf 3355738134) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 113813011087502) (lf 3424537) (lf 963882483530252364)) (node (node (lf 7717969971) (lf 9002893898167406329882) (lf 7717969971) (lf 7717969971)) (lf 16846119067) (lf 3457357) (lf 134148203888673))) (node (node (node (lf 113811198828687) (lf 1098955282677383180) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 5503336490) (lf 12685107373) (lf 12685107373)) (lf 111225898279994892218925104) (lf 954852741401444376)) (node (node (lf 102265185861787) (lf 909808493555646484) (lf 102265185861787) (lf 102265185861787)) (node (lf 99135754527527676485861384) (lf 1126008766681727046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 138555311210682) (lf 954858789453594670)) (node (node (lf 59927477723179) (lf 5503336470) (lf 59927477723179) (lf 59927477723179)) (lf 7718264915) (lf 3162407) (lf 981902377450422358)) (node (node (lf 134152768102548) (lf 111055640772644) (lf 134152768102548) (lf 134152768102548)) (lf 6376087583) (lf 3440993) (lf 74770146476040))) (node (node (node (lf 96766755176584) (lf 9003074034455920082956) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341871) (lf 1126029657402867754) (lf 8523341871) (lf 8523341871)) (lf 2007157) (lf 954852741669879836)) (node (node (lf 12684861589) (lf 1044916484390076436) (lf 12684861589) (lf 12684861589)) (lf 113263389532354) (lf 14093889002893308837950) (lf 981883685752750132)) (node (node (lf 11142112670088899674126) (lf 135247849734166) (lf 11142112670088899674126) (lf 11142112670088899674126)) (lf 1761367) (lf 3424565) (lf 76969169657868)) (node (node (lf 1515577) (lf 137447141163044) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 3375473) (lf 8707502790911056789516)))) (node (node (node (node (lf 92369178460297) (lf 8707556834106585333772) (lf 92369178460297) (lf 92369178460297)) (node (lf 1531963) (lf 107756703334438) (lf 1531963) (lf 1531963)) (lf 7181262891) (lf 3473789)) (node (node (lf 99516339658901) (lf 1062927584633176078) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466222612656) (lf 1126010965704917042) (lf 104466222612656) (lf 104466222612656)) (lf 136905775308983) (lf 837761900606865448)) (node (node (lf 30239724216359) (lf 9224281845351552991252) (lf 30239724216359) (lf 30239724216359)) (lf 15906480269) (lf 3244301) (lf 1135009371618508858)) (node (node (lf 11879686289) (lf 84667898609690) (lf 11879686289) (lf 11879686289)) (lf 8120901657) (lf 3260743) (lf 108860308766758))) (node (node (node (lf 112161729937549) (lf 909804095509184524) (lf 112161729937549) (lf 112161729937549)) (node (lf 1548349) (lf 111056177938470) (lf 1548349) (lf 1548349)) (lf 17114734767) (lf 981874338628845584)) (node (node (lf 12349284488) (lf 693635709831168020) (lf 12349284488) (lf 12349284488)) (node (lf 118211393167559) (lf 909834882371895364) (lf 118211393167559) (lf 118211393167559)) (lf 136905708339384) (lf 927836092177694764)) (node (node (lf 127555161366664) (lf 2818883606) (lf 127555161366664) (lf 127555161366664)) (lf 5436448841) (lf 3440925) (lf 1135019267223158860)) (node (node (lf 33538661834789) (lf 9224263834251578359834) (lf 33538661834789) (lf 33538661834789)) (lf 1794253) (lf 3293523) (lf 8559919828922833928200))) (node (node (node (lf 113261375897743) (lf 882782498282045452) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685058205) (lf 137447141163050) (lf 12685058205) (lf 12685058205)) (lf 132507057856689) (lf 1134996726496591896)) (node (node (lf 1286173) (lf 1125981278890655764) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 9224434997425697816650) (lf 128106595131529) (lf 128106595131529)) (lf 14020102025499227619436) (lf 1080971124630487086)) (node (node (lf 59926403915789) (lf 137447141163030) (lf 59926403915789) (lf 59926403915789)) (lf 64327135158341) (lf 3326247) (lf 1135024766928781398)) (node (node (lf 65424767508519) (lf 107756703268900) (lf 65424767508519) (lf 65424767508519)) (lf 8523603999) (lf 3539297) (lf 891787497708077064))) (node (node (node (lf 679957) (lf 9002677718788222386190) (lf 679957) (lf 679957)) (node (lf 12819325087) (lf 107757643006002) (lf 12819325087) (lf 12819325087)) (lf 68727329169461) (lf 1080953531236483100)) (node (node (lf 86441664369572614550798358) (lf 882786895388885012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 44535388921925) (lf 140204511772862) (lf 1135006073083625524)) (node (node (lf 104465417232526) (lf 84665751076890) (lf 104465417232526) (lf 104465417232526)) (lf 47834326425623) (lf 3522875) (lf 81367216168980)) (node (node (lf 3825639465) (lf 1098986069003108388) (lf 3825639465) (lf 3825639465)) (lf 13282196226605860044872) (lf 3506545) (lf 666609713483513868)))) (node (node (node (node (lf 1155085) (lf 882782497342259212) (lf 1155085) (lf 1155085)) (node (lf 67624193450027) (lf 127550328553510) (lf 67624193450027) (lf 67624193450027)) (lf 62129722466349) (lf 3383707)) (node (node (lf 116560313385109) (lf 882783597793673230) (lf 116560313385109) (lf 116560313385109)) (node (lf 1613893) (lf 135247849734194) (lf 1613893) (lf 1613893)) (lf 136356019486902) (lf 954855490918711336)) (node (node (lf 1324114369164197927) (lf 9003056024455457079316) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 43435743043599) (lf 3244303) (lf 954873083104755784)) (node (node (lf 16174686353) (lf 909811792090644506) (lf 16174686353) (lf 16174686353)) (lf 67626072694859) (lf 3457353) (lf 111059332055090))) (node (node (node (lf 43432789811215) (lf 1098955282677317644) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 129749620506662) (lf 8389107771) (lf 8389107771)) (lf 17047617710) (lf 734172511369134104)) (node (node (lf 50029859676187) (lf 8707556838504631844884) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 1062957271447388228) (lf 1646665) (lf 1646665)) (lf 69827377979451) (lf 981891932693938220)) (node (node (lf 1342130966965354539) (lf 5503238166) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 5436416017) (lf 3359007) (lf 981897979403911246)) (node (node (lf 64325255864357) (lf 1062934181703204890) (lf 64325255864357) (lf 64325255864357)) (lf 2072789) (lf 3539285) (lf 9002677715489687502856))) (node (node (node (lf 82209907429036952849072140) (lf 909804096046317580) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 1098986069003108394) (lf 1564735) (lf 1564735)) (lf 7852679251) (lf 783715955829489692)) (node (node (lf 10478020867438799962124) (lf 81369363693588) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127556839309448) (lf 1126034055449444434) (lf 127556839309448) (lf 127556839309448)) (lf 139105067245805) (lf 837768497676632116)) (node (node (lf 103365905588364) (lf 108857154650134) (lf 103365905588364) (lf 103365905588364)) (lf 64327135043605) (lf 3244331) (lf 1135026963804553306)) (node (node (lf 65424633258023) (lf 134148203560996) (lf 65424633258023) (lf 65424633258023)) (lf 194621209395302) (lf 3309923) (lf 1062924286098292744))) (node (node (node (lf 417819) (lf 1107963581577740302) (lf 417819) (lf 417819)) (node (lf 17114325175) (lf 1107993268392067122) (lf 17114325175) (lf 17114325175)) (lf 139104933028021) (lf 1144003926019784732)) (node (node (lf 10671571086) (lf 1044916484390141972) (lf 10671571086) (lf 10671571086)) (lf 59928551710733) (lf 1056881) (lf 963877534855512118)) (node (node (lf 3288719377) (lf 1062934181702828058) (lf 3288719377) (lf 3288719377)) (lf 16510542022) (lf 3440961) (lf 1098959680723755028)) (node (node (lf 8120639529) (lf 1062960569982205988) (lf 8120639529) (lf 8120639529)) (lf 136905372803241) (lf 3252619) (lf 8707529812508821061644))))))
set_option maxRecDepth 524288 in
private def p20270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a2031c10d00c5017e086805e889313fc224444789fe111a227c4ff089d02c608580b0815b042c05640af821602ba26cc4fb09b1137627d84dc89af13ec26b44db89f6136a225c4ff089515de2c385768a7b161c29e45698af215a228dc5790a3514662e485188a2b172428a45af8bea16ba2b2c5f50ac916ee30285ba8b3b18142ce45c58c2617122d5c6130b5515d630985748b87187c2e145e38bfe17aa28bc5ff0a2d177e30585e48a27182c28945d78c1217e22e8c6090bc50f7e2ef83de87b7175c1ed45cf8ba20f6a2e6c5cf07b5160e2e683da8513160c14445818b020a2207bc10701ed03e608380f880c3043403047a587da047a3c8c24517011e3e0868b7e8c0713fc5af45dd85322d1a2edc20b16750aa614c82a885df0a7417745d9882e0ba20c4c4ff03110aee14d82ba85730a6c15c42f1853a0bc22bfc29916c904b609682890afe156630285588b0b134c267455f888a0c6c220455185120f6c30185848a8b27440ebc0831399053e502814f154627ac09483eb07be176c3058551023a07944a9414f87d6053c54c89e90252053458e414f87d615140a7814d15d9053e1f5878f0f220f7c2ee85ff0abe04f40a08147029e17640f181d7174d17661f58b968a8b0fac56c814d07be176c2ee85d90c1617fc30485510abe151409f87a50f4f045c08847a5829a05ac0b48bab023a1e943d38125022a08e45d3c0810af70a2411485730af52b6603e892e940b0fac0ef8a0501062e9c56c4bb18512161c2c24ba98106281a502ca0501062ea2502c3eb175e020c5024baf829a0f7c2ee85d90bfe18242af8545175b04fc0d38114975704a408e440d882610542068a609753077c1f58ba787be176c03d860b0aa20474094893095c32e9c5d48ab308da2b825d4c46908d62a7a586c41307d20dd41cf8b0c974f1194233846315412e9617d82a28acf187c2b34ba38b2a151a58ecb1d02212e862ec83de8b13164c304858896c72d8c1584b6196c20a8a5cfc35705492c7e0e9836f163d147e28f811e8a4317242904b1f87da2c7a5cec2b50b2a15725cdc14d027d2c761ef8b1d0a892d3e5a782a696332c6408e4b9986360baa58fcb1f023d2e5e58c811e8bc317841ef4b958bb60f7a5c9c36f05692cc620b8b3097230b1415141fd821202440fe80b0971f065c035444d89fe11325c6c18108952e2e12584da97130ff41ff801a970f0a8419b83048a87042411e80c501b9143e07b83a70a1e150a5c2c10d004603825c1c109048e00840704b8189f611dc26e48f98376070c47c455787da155c08e45d581222da2295c5f70baa14aa5bfc18b0682017a5becb6b16f213725bdc24b09ba03745bcc6190a77175429d4b27964e113a5bbc227027d2dce0848b7296eb0e3c084820101222dce058852d01b916262c482a696e3092c26c8b5b09512dbe0fd8109072e023c0564b6982162da25a1c289015e15fc297c6050a5d16f62bf82888a4f14bc30285268a1b14342de4607821202fc1e78b4301bd14c630385d50a612db60c0844e96d7092c0704b5d88e62d72294c065065d142e28585288a1f143c2e3453f8c3e14fa156c29905592da6058852d01c117f630585fc96cf01640054b6585ae0aa25a9cb5302252be657c83de95d70f7c57582e68a6b0a8c5a981108a5b14d4309852c8be7142c2f9459f8bea167a5b1c2a516c32c0c2c94b5f83160d042274b5d848a13725adc6010c23184c3084aef95de04fa5acc2a716af16442a6811496ab158c08e4b538a96163e2e4858e96a32cac3004b4f87be162458ec6090bb11446005854f0c1214422abc557163a0aca5a6c3ff09712d2e14484ab0a1215fa15ec29b05792d265a180e08b730f6c2dc8362968f0ed41db82ac85db0bb4197457d8afa0a22576c3df15da04f2155c29905552d1614d80008c07143c2eb45098a12180a5a1c3db0a6a184c2e640db966e036a2dcc5cd0c2616e22e9c50d0ba60f6a30ec61f0c39280e50583a1140515b6309856c96830a242b686130af92cfe11288328807100c25c4b3d832a09540af456f8c0a15ba59dc25503992ce612a8195052d2cde29d82890a1a160a59ac273045d2cce05b809a96630b9c587cb0f027d2c5e1ef8b1702352cb61258b2c8a3f011c2a985ff0a3d0bce14e82f2965f13c425045738c3e15ca277c4f907aa13ba596c4fb051203842be8b2b8c2614d2594c4ff089a2c9e14485f30bea160257bc4fb09fe108a306c5ff0c19172e1ed85c30c3e172a2e0c61f0b8116c630f85b08bd318242f445998b921662281c50315ed2c960b681409647044c2b1cb150a9d141e28385629643141c2ab4b1f8aae0ad458ec5070b351476305851c96272c4c1ef45a58bfe16922a6c5070a990c2e14e830b05592c6e08a85ed962a156a2dbc5c90b6d16d62f685b496330f7c58bc5510c16176a58ac6090a89141628282e895d72bac2d24b138bbe2c462d382ea961f15842d3c5c90b4d14162d383df0a0a177a586c2eb16170ad42ca85a296130bec583c2e9160b0a9c2d08b038c121622580c06500a914062ae85010aa2046a57fc1e502392bf617d82a695f72ba40a04af98bb61656305859495ef157c09f4af587be2bb40a04af38bfe157a578c5dd07bd2bbe1ef8aed8abe2bae2ff85dc95d31574573c60b0aa1062619e818907ea1132572c2b705b1) (ReplayFast.packedGroup 6 0x53e1f583df0b32075c159837b126104b60c4814f07d60bec096414f8256053c0c442cb879e143a15ec93300e223520a7c1d713e60fac20c84bb15e2169415e82e706360ae4168814e857b0bd45c084190976053a0c4c12b0a8904b65e583df0636163c5b8412b83ae12ec0a6812b05f60b541f483eb07c60af43cb879516da2f0c2a4858d022a0444153838d025a15842ad85a70bd20b9c174842506660f343098188825b0e340fb82fb029a04fc09e823904c60cf40be85a1025a0b9c17482cb079a154215ec4bb029a0bec15e854b0a92163c2d38af30bc60a8c17382e9027e04f42128333079a060422685ef0b8603241d342bd829a0bec08a8111057a15842ad858f0bd20a8c1538427084a0e34046847703120d8428685f6857b053409e813f05f61e6419e8bc30b420af216ac2fb15e20f7c5d085e30b1e2c54213842505460a9c08a8111048a11dc5e742bd96d60b9a15dc93f00f62872095c1d702560af415d42d3811e02c215ec3ef029a0b5457883df1742145c57985a50bc6166458a813f027a2bdc0b3826305a6171c51587ab156a25640b4855f0fca0af417c885716020c6c17582b505620e241e582cf0b3e173a169c2d517422c5416942d587d20fac51942d3829a0b4c1f5895915e22bcc2d285e30abe0bd42bf8baf0fb50b4e0a68a33143a0fa45788af317590af60a682ff005600a4252811105ce1094084824b066a04a40928b288577075c20c84bb0576053c51542bb83ae106425d814f17a22bc45798ba10bae2e542ef85e30b4a28f42c282f505520ab415f835307ee0d94520412b8aee075c09582bd15e60aec57842bd829a04fc09e821702ce0aec5788b95174216942f185fd162a28142af84eb05ea123c25182bd12b20b4c15c843508090b4e16882d50fc90af65c08a2a85770fac5e48a2a82570aec15e82b903ae106425d8bd117422c540a78a2b05a628f409587ca857b075c15e8af317a22bc215ec32d056e0c6c15e489f83ca077c43d42bd829a04f40eb85c717a22bc42d28b2c857705340eb82bd17820aec44f4bc1857a075c5e88af10b4a0534579813f06360bac1cc81d70832085c25d814f143a2f0411089888aef05340eb836f0aee0aec15e889f913e2bcc57883eb1455227e09e832d0b8f28ac0b6889e8aef05340eb836f17a22bc4579813f027a098c5d08b150b4a12ec15e831b05d60f2c0648115074e08e40d385c70aee08a25e8c3eb07c628f25dbcaf107be16942c78bb6979b020c40e4bc580fa25225dfc0e901a12e5e290856085af0b5c1554b8d80fa252a5bdc07d16f52e0616882a896f7020c4a5433d84c62c5458185e9022a04441518425047207dc0be833d16512d7e283813c92b3049c0884585829a1612211c0831271075e0eb8423171524be0ef892e8f4f16542fe8b81056912460b6811e88470fac0a68b9507be2bc45d085fd0b1e169c57985e3162a04fc09e82170846059c1f5849114091e4e03b87f8892313ac3d3849088470dd41bc8b7b084625641b78b8c8847053409e8167027e085c3c98441088a108c26985dd099d1e4e10b831b05ce0bac17a8399099e0efc15642bb85a20aea0ebcbbf172e1e4c0eb4a2795f20aca3c9c14d16be2f345ca8af1174216542fe8af30bc62c54040813f027a2bdc0b38a2706361e4c2214a2797960ad45134b5f978a05345e683df15e22bcc2f18bd105520c6c17a8b5e978b2f345ca8595057e0acc5e24bcd87d22f125e5c2fb15d51e4e2758491091e07d413184bb022a044411c81a102fa08a43c98bcc977f2efc5e581d697a3169c596cb2d05cd20ae041882a979b15d42be4bcb979a0ae418d814d17922f4459882fb17952f465e484bb1796053417d8b6d05ce2f0c2a4858d0b42045408882a70bd208e41ab8425084e2f3e0c484d90c2217c25e6c14d17920afc5e18bcb8106285a5e4c2d105560ef41544bc7837604525cbc37906ea2e5c5e2c08314312f0e17d82a316da16325cbc1d706de0af418d8b97029a04fc5e189390442249a5e1c14d027e085c1d78bc1899e0f1c0694bbf883212ec0a78b46977b2bc40b68af302792eee0938b1697730bec5dbc2a7068e0ba22c2c58507320ba25dac16d0279161609f8427042e16125c6c2bd06362e321fbc3e307ed2c2e18f8b0b05cd2ece17d83a10a092eae115822d052d2e9e300861109b12e6618982ac9097020c4254b978ac2169c5c6c34b05d504ae0a6812a9717020c56c4b81863612442758442919301dc464412b825604425bfc08316fb01f44a84b7b85f60a9c1a182e896e30ae415f82a296db2bcc2d285e30abf04f4173842502ce157a5b5c2bf06360ae22f6c5ed02212d9627084ce96bf04f42128167088a11025aec58d0bc6109a5a4c29907c12d1e0418b3980fa24e24a0c07d128112960a882ff084d0fde252847908360fda596c2f505512bb607180d2940b13444e8c44307322e624a9c31f0569187e07180a08c2717cc2e7450f820e143a305c1091691036e08480da8c1313ec5b8460582122df22eac3910ba917fe0848b7a8bf3042459641fd872207f22fac4ff171917ae27d8b8a8bcb13f45ae45c989fe2db22c3c10916d515e61058b38895b13f425644ab89fa12aa253c4fd094d037e08480de81bb042406e40e182120382276c4f909d9016e086805a80bb043402e44a989fa)) (q (ReplayFast.packedGroup 6 0xe9c5158a2f06b6236a1d3cc7d074e237a63ec35f06b2290263dc10100a103fe02580fe98f3067c0354c7786b21ae263ac277046131ce07683c8898b0e7c20984c498e30744637c23104ee034261ec493070524de509807b126d1b5636a86a9083a1b622bbc3571879143e1f3857687cb0f942874b2789fe2c9a302c4fb0c092dde20a8b7698a710446294adf88da2b7a636c065003531ae07180ce98d3137c2654577825215da1aac2f706a91a3607a868c98cf137c219440588a21012252c3ed0b2a2b9c15884a50f2d319630884dc98c712bc2414c6187422992565c3a31595317e2288408894b04842524c5d910e122262dc19b0269316626584cf04f208ba62bc4df09113156629840d14dd314e20a841715ad314618682f0989f0bf40a58b0e94770e8451d4c4d88ce11b45214c4b832e303a212c425022131260ee81e11485311e1df84849767103c5d94c07836a301a1aac3550aa13116257848698870da4244449b895e126a2d4c2bf0b513106110822513c1116e54f845b153927ee0de89fa9613103c5844c3f829a04f261ec35f11d916fe29e85be9877059c2204c3982da173a5bccb790bd530de1d882f08bdb17b41534c3588ca04aa619c065006930c626c8b790b0d30be0cf819d003505c62b38170985b16ec1b047cb8f962c025c9c31b17251e0e09487828ac704a42b185ce9857070c55445c38b86136a612c359184930a61ac83571241309e0cc845891e706ec0dc88f28b87183c2e183a8984b0d5c4794adf88c211ac56f4c2387620bca603c4d3180d30860dc88f095b72a642358ada983f019400b4c1d80ca00ca60dc12917a5301616382b0884b301421248a5912611ac4524c1988d211b444e4c1786be2b7260ac0b5002d17b62f6858c98270bd45a74c118332067c01b4c0f84aa0582606c5150a95302e0e781cd041a0272604c0ed0139301e08a8427180b178c2a44c03862e3006076803897ff09cc14b4bfd89e2132a5fdc03504b600da43bc0ed014121d643a8877037222625fccafd0a0616320adc15d02b60a5a43ac1bb038621d25fbc891082e222a5fac07710e90fc603d887c864f0fc415242ef864e0bcc1db82ee910f0ed41de82f090f321e403d888697e7105c1754505868e14121e8c37707a12fc617d8b4e97df088c58d4b9b844604fa58dc14d16362e6a5f6c07d10f52f2e0a180388403042c1004b27821a2c9a5a5c10b16950f461f283d09623103c5e5438986660e22095c40f02551816125860495ef07e457b4aeb84922baa2ffc40f1621173e1f385ce85ab0fa416a413989f617fa09bc139052a04da5b6c39716d92fae10380b485cf105c17342b387da0aca5a6c21316992fa614284f697cf0a140824be5842a02d25f1c29d07c1101e228840697c30a3c14a81e697bf06340bb4bdd84f605da5a1c2950526072a100c39704022d0a593c18b06822c9a268c4f109a12f6e228843e889717cc2254bd9895e101a5ebc39f0a09157e094855e97ab05b41684b4b84020e5c5a545d787ae175a5d3cba709592f4e1f6811c944f0edc5b247858f0a23541ac89f68f0b0d5c1ad88ca8f07052c08843db87b6020c03e878287b71e1403d87a087a30b14513438987120f441ed4b9b88222e6a0a7c3dd029d2f4612a81ca979f137c2674bc982a20bfc5874bc382c61aca5e0c4f108790ca619480528ac7158c0884535858e049c29a4baf895e1212587c5d9082e2c3a138c0dd01ee14fc29940f987ae09c407c4bad84961362205c4af08152e96131828882cb0b1c2ab416382c60a4c0b2444d83160d042264b9785320a6c16c4b8185360a741974b7185ee17325b6c20109512dae19582ee96c30a14081404d832201340354b5f83261162542c2fd054529e654282c714f12d5e1f1884696a7095c01c4b2d84fa041258ec2770209179e0ca824f052d0fe61f282c507f20ac42cc85e696230bec1734209892e0822201c21308052bde047838b01592bae0138421156b037c5bc84da893307ec23984a884ff09fc24c84f6947b104409e4a05833e01ba4fcc0eb013524ce228844080db00e401a819700d9210e050809d041a02da11ac451086108ce1118227116d0746119828b0469073e0e88291039d053e0a781148fcb2d4c15247cb86360ac23d3c0df0f1e1e6628585388aaf0dec0f285568f2f0fb408d479588c60f7a309c3e715e1180e0a682fb0a6917f617e8aea8bef07fc25645ef81c600e22f6c5e3084917a60a08b97008d175e13884ec8b9f04a408d45cb8386044a168c41705a20b9a2e3cb57054516a617a82a28b4b117c1ab83508b4317b409f459f8c0614ac3c74585962215822bbcb550221157e16285348a2f052c58e450f858a14365b082b089d7005410880b8894b0afc20444a38c2215f2247c24d045d0fde12a818d052d0f8e17f82fb10850e9e1ab88e4867b172c1d3432d888a0fe216ac37505650b465af85a88413082425a41ed806e0b5401a41eb857e048429a41d79506062603d895e829f140c2a4412d83da0a340f5412b829e0624096812b03ae27e41f583df1796163c5ca82d103ca24c2168c2d1055e2e9217cc39905ea1762168cae707d60b443d242d584b605820a7c12b03ae27cc0958189025a075c4fc814f07d62bc42d28b95057e2b9c1f582a913d20bd40ef82e70f4a0abc168c1670f4d) (ReplayFast.packedGroup 6 0x12ec3c78231007600f406981030d15026612a801f02c615c40af8419051e05e414a8199039a11bc272842d078a0edc0ed81e30eb61d7c31b824b0682026426e41e384aa007c59e857102c610640af828f02f206340cc8295039a11bc272842d078a0edc18681db021201345a18483010a030c09c86a70e9a18ec36c8763068213fc5f08703022e078c069823109960f2c61e875487970f2c1a18387185a17320f1c22f144e261a0edc6750cfa188c33b88a10682135c04cc44b0c2d01361de83bf03b6026400f804d02c60954051c42d0332057a04cc1e3076a0f041df83bd110e219404c8433085a11bc1b4848117a2095414681ef0416083410180a30cea19f431f867b0cca228426b86150a122db4245848d070619ca051c46f0752176c3b380870145176e23780870c090ea632986570496137430c853b01be02ec062822f0001078e1e083bd0832078c085c85702c502660e78099010a0ed40ed83c1077e0ef44438865086610b412a8b3b0bb60a340f7820f0406042c11e80a30ca6195c2c3853b0c3217ac25d84c10462000211ec75d0ece161c29d86190bd612ec26082310e29028e08484fd072e028c39b875f0d4e08f425d84cb099e08bc05d83a9086a1d0211ec75f0462034c38b897b130e08f40938b688147092c2c38b690a6e14ec2978619015a17ac25d823101a604044d5870101461a2a4d5c4bb098225ec4c381270d2d042e33a867d0cd618fc32d867b0cca13ec0858397114226ac30a84db047e199c11782310176132c1d484350cd90ea61e68331075126ae1cb85090a5e02c4056800300120294334867305be0e0c1f7848b0955228625d84c10462199a432c3c1077a26d442bc035189600e20edc36506ce073a026c1db078219741de86b30046189c0f183b50d7a0efc219803910ae0bf41718a2d14ba1adc02686a902da2284025868101a202fc4d64857910e0efc1de843303c62a440418ad083c70f040ed865d077e0ef43598039076a221c0da81e3039e12044d5885706020bfc48389f114b2036458d89a9042e034a42bc85710be208242bc6c508361b0435e82fb05c6215c35b839f15a9217e41b884717de2c6c4328217099d078e1e081db077e1b141da83bd0d6600e444381b506d20d9c0f1885f0d8a106c36086bd05f60b8c42d86b709aa2b5642e84350995217e42f8083108d078e18082ff13e22aec52c8b1b09aa085c2678abc83b70f041de8039076a0efc44381db039e0d9c0f18ad502a2055c4964ad595aa2c0e5e6882295ab053441c8acf810620ca0f1c4330072078c3358acb936a2b264fa814b148b298417e8a5c93eb27d417e89fe83c7073c04284330072091c0f189b5004e1cc45228a0713fe2ade1d0839f16f20372522c14b1477299c51bc08314a1204e25d823083c71cdc01389b483b70efc1de8433078200e41da888706d2204c0ed824d16ca034c0f18a370e6e1d7c38b8027018a205a51bc9b5004e1cc43828a0392f613041f9c14b14dd078e06986750cfa199c260892300e6271a0edc81309020da423783bf077a10cc1e081cb03de082c106820307e619f433d865b0c7e199427d824909ba060c08586150c362ec42848b6d03c6076c51043f386d2072c106820b10262d0c240846f077e0ef421983c100720ed41238a37136a009c398873514061a6c1f783f308b21cca51bc7370cae009c04387fe90270da45a18481135611bc1df83bd08660f0401c89b7048e28dc39b8767004e107c3b1845907de204c12681cb051a07bc106822f0cae02ec1cb80df16a212b2409c3b5077e1d7c1de87370782221c5b280d30e2e25f406282fb102528de1de83bf078226dc123836916861204237843300720ed44438421083a1cc439a873308b20fbc501824d16ca034c382897b098203140ab88189407072c14681ef041a19341cb8ba7097613041188704936f19f4210866a936b21a44d9c083109926ae1b282ad0786120a247c54301ba1abc05d8277091d06060c08ba48317062c03047c982960452128c0d104a208c23e3cad5037627fa3dcc7bb0f8e1f240de87b88f7726ac3f081c30f7526ae0dd81b90f7d17a627284888b6b314c2068c55081e29922cbc9c3044626822c9c16d0bd10b9622f89530b26165c2ca8b030b6a2e5415382e50b491c7638d871d07c124b6496807d13b51ebe1cf82e88f5b049c089477d8efa2c923d5c41702791df657484908b0b161409e477b82da158a286c2c707da14323b5c16d0f2d1a164ed808112e919260cd806e8c8f089c11189768ba3091c11e876a8b8b17144d98acb159117162e28acf074a26d22e2c3a1073e26da1d4c2e30b0617141d440018c8e1924000459b84b6057a2b8c19702bd1456341868500010fee0168b8e87f32d6c256424184821eac3be835f0f5d0906120877b06b61eb2120c35706b21dfa08dc207016d023609483e7058a0f941fc851505622d8c19c85930b362c542e88b2102260fec08e811b048207d423a81a3011a07142b885f58be617d24c4c30f180114561f2841f07f102ae1018bfe813f14542c7800d054a02ac1a9809e92fb25f44c483a107462af24c4cac1074a2ada4bec9b113560e7c4d4497b9312260c4be839f12f5262650183a5074627f24c3c987148a26241d28a36930f28ec1d1839f130d28ee51d898e945725fc26a8980874f))) (q (q (ReplayFast.packedGroup 6 0x27410681cd049a0a2c000800707320f2426780d30206300c628831112f625f4063865d0cde199c0ed81fe818f01341cc820d039a093400084cf18a225ec00381cf180610641458085023607d435780c703ff021c1ab8997029620520fac0c503fe0d5c100411b8e9a1c242a184c116f1040e02681cf013a08340e6824d0732034c00084cf0516001c081811b03ea1ae43a68709018a13040e341f5841a12d40e6824d00020e64267800703ea1b1438b80c50402071c1a184c30eaa124c3b441f5841a12d40e6824d00020e64267800703ea1abc06181c7097a28ac38c8041092613543858343137d07d606283470401046e1cc80d3099e197433e86670982076c0e34103809a073c04e820d039a09341cc80d3010a0004081811b0cf619f4238866e82370134000824d02160e64267823705260a2c0038109018a150c29b853b0a12046c36287670e9a13f41c781c709861da427b848b04020d0c3aa827f0e0607d413082890956061c1f784590ec508062cb8996838f271c4c1814d1339046e26089c7130626740a686b908e21b0a085c7170e2a11c43844103809a073c04e820d039a09341cc80d30002133c1e4823705260a2c003810b061e071c0ff86af0e2e1c5438484fb071e040c38c84bd0235040e1cc82f3065610d403581030e2618b434183410042181a0ffc0c51392266c11189a4838f0e64267865d0cfa199c260811b95c628440ab887282170e6406984cf12f6021c063865d0cfa199c2608ae3029a29c2063c0bf018a040428a4087937627041cf89c8808327140a6899a8003013412c83c718160ee41e182f1009a0f1c12c8007036a11bc23f84e509c200040e58085013a0104085808701a209dc0694087851e16d401c82ad03a225ec4c3897d02360434043866703c6031c3348659002a09f4140865b0cca045c32f4087848e031438287150e12009c1c782a1010e038208dc6b30cba1ae436186af0542046a085c04d000e09641dc83c3078e11bc23f84e109ca00040e58085013a010401c82f1055a0a5c11880d312f6261c4be81c703c6042c35982a10d71078e33782a10cd5071e02683b907860ab4270800704b20f1c237847f09ca00040e58085013a0104178823101a625f44c3897b052e16d401c81b5038e1974333810d03b7031c0808658838f042c35c86c30d5e046e1c78543010f021c29b410b82160314086c10d02ae052c4cc410d902e053440640878b76142404387e502260d8458a834517420fac1f384a68217091c38287150e12009c1c780e10a6e14e428480870d2e066c0ce818f0c5a1c4c365833b083e17d2043c1ff025212b2020c6bd0eba1d143988675048e0e3c013810901c214dc29c853b0a1216ec2f9836305421c8c043823100821c3a043c4fd04be0a3c00a86a1030607fc1444015802a04ca020c29702f201040ff86a1033600540ce818f0c6e04dc3ad86d306760fbc20f85c8808313f414484a904c2122c0f48700800300e417882ad051a0a540f7820b041a080c0e3823101a6000435e86530e8a1cc433a8091004e1ff43ff800585f61fea000c03912f6261c000865d0cf6196c31f86650cce13f40c181270252098411d8b4b03ca0802000c2ad12fa001403780030002005c02087350c9a174438280c516e9010601382fd0602190c0488912802f1ae4013872a8003010400080870c9d000604883590002031440a4005930e25ec00b80050c4e18c431986210c4a091c01381270ba90016156897d130e25ec04c804102161c24327869f018a00143d8410b81220d6432081270f69035e39580910c99026601080230d6501063fe8803074a1fc2003c041000e0f0c1e384e50215010612a804d039e2cec14a820d1812057a003c255009a120c10781cb01ae0e640038c730145001e12a8007181e0c5c0af4007821a013412a8483041e072c1e2809d01ae02142378099051e065c0ca8041000e006c05b40418c76161c29d8619175a12ec26082310c59001e026809904aa120c10781cb010a035c0f1810d031a0654003830f02f20a3c08483c5073211bc02085870a7214ec2858619175a12ec26082310e26034c1a089ab00c501060268b9908de1d343b184ff06820f2c3aa844115ca0adc5ec837e800f06540c68197021211bc0b18419062218143a687630c761b6435384ff06820f2c3aa844100821c9c00d8409000e0fd43db404195ca1d8c1f78bd90b3e0dfc02082b70e8104360f183c501ae0e642378255021a106418b857102be0a3c0bc81da821b0f140f186770cfa13ec026866f04aa120c10781cb013a035c1cc808508de058c6078b99005e0a3c0c681950c46228432f865b021a0d041e58673023619a416f8bd907050b7e32f8623096e2b9424b84930cda015433284cb0082045c444411b8cb6188c33b82bf000e0fd400d84090f9a046c08b866483c706642158c0e81af035c0f183c5076e19d20f1c255009a120c10781cb010a11bc04c82ad014603b442b8035013a19bc3358419085a0b7c225866881af09540268483041e072c042846f0132035c04e81e30ebe1d341db85dd0e6e028c42b8035083210b416f872708970e341508b8706c616ec2d642df80220ff416f40a38146058a0f1c0d7013209543028587083214e429d8163181e142c30c8857051e065c0c68199175a0edc31b86d30eb6) (ReplayFast.packedGroup 6 0x108426e86190a7601340008025000e00e421983c9007a0ab403780c703b62b241d68103044a089c528406b84921334035842109ba186429d806f01f219fc38c802703b503e612484bf018f199c3848027012f022c070406f808221c4013866680d71c1439c84bf00820d8c0ab815113c101060ed83f3141d00f600380010866009401c804d07920ab4126804103a208c41d680cd04be09e4139827500de00f433e866f0cd619fc33286590cbe26dc27d824907ae041c0bd8ac910b22134417886110d207541aa403d80de0934020823104ea09e41478001009a00941e481d1019a02ec0088483041e072c0428007007211bc12380dd0a6614fc04b80c70ed21a3c36c80f9007600f4035863a818f108409c40978e721a1c36680f9007600f4035863080df0934020823104e609e4147825f0002013401283c903a2033405d80110906083c0e58085000e10cc23786b30d8a197435686c70d02092c09c83d7083609c436080a908b21aec2578382808309340038001009a00941e4801108de12ec26483af045e09dc02086c50cba1b1c3408bad0c1e18742eb4041849a0004026802507920ebc1178275051e097c59a83ab09760044241820f03960274003843300720ab40208097159219ac39b86fb0d9a042412385eb013213ec0bd861b0c622ec403781f1001e1a6a04bc9b702ae054401389db126e27644ea89d712ea1bec366846d02322eca020c24d0002013401283c9075e08bc13b825f099212ec0088483041e072c0428007086600e423789b5136e091c07085330a76187430c8041175a1cda020c4210ed21a3c1eb84ec804b000402680110906083c2378007036a095c1e283bb0396021407280ed012e009411781d104f2132a012c2f108660ab426780250e1e1abc382847f02062b2443083a510e1009621982ad004a1b140f480c6804b10cc17882ad004a031c0208ac914061cc2012c23f05e20ab435986bd0c861ae44c3897b12fa13041c882a109b20454358860f0c2a151c2d885bb0b2a0d841a186bb0566171415b86b7079a0cc4171832080230004003804d036a073c042801104ae0f141dd80e501da025c0e6843305e20a340f7820f041608bc26780250d8a1af432186b90d5e1b0c348898712f613041c8823f08e204a45d34025899e0bc4156810b018e07a401280410c2a2b24297872b0e62193434d898712f60e4409380b083d30bc439b875f1592055c4bd40c785e2076c1b180c70e6e1d7c4bd897d05f6217a063c421018d042e156870508fe042c564886e804b0bc411d802500822b2426d80c789821cc2020c2f102ae10844bd8730804b08ec0ed834509aa0d8a008c1cf010a0004003804d013a08340e6828b046e093401281090022133c26683b7007210cc02086c50e9a1cdc38b802703fe038420f853b0ec610dc27886d903d204ec0bd82630e0624dc3b6883303aa0a22020c007009a073c04e820d039a09340008011099e0edc1d78025046e0a2c04280410c3214ec2c380dd018e009c16f8704818f1abc05e81010d0101060038001009a073c04e820d039a093400884cf076e133425d80250bd62eb406386b908e2010436140c788421cac2388735008313c425a4011804a031c02681cf013a08340e6824d046e0a4c14580850002001c00885dd17320ab4188875f01a61af438784fb065618dc0108b8303b614ec1b186190711004601280c7009a073c04e820d039a093411b8293051600040038011076e1d7c06986bd0e8a1c3c225831702021a2c05e8201038e28ac020835709aa26b2225c4fb010a0cac31b8021170614ec30c8345089602f4080868a889720441ab881486570424042806f001e079c08086a10e021a2c0c1826103e202f4144853b01b90046012804d039e027410681cd049a08dc0428001000e0f2401c8011065611fc225802702ae054439b89df09aa2782225c0e106c614ec30c844a88ff1c5c210870488970e2439b83cb07eb0534111881c879720d441982fb044a20dc1d6880c8437087c10d8832871313541a2436390520534420434589b220fc111884e865700440038001086600e4012804d039e027410681cd046e0a4c04281b50d661b1435c841b0d8211641f7827f01c214dc284832b05421ac400a83fd0d221b0c1c784710bed0cae42d84d510b909fe359802306020bfc313806b16d62af453a8a5917de27c2008c007000210cc01c8025009a073c04e820d039a0934149827f0d661ae435781db0046189c03780110d620a84194cac514ba088c53d427f800e00042198039009a00940e7809d041a0734126823705260a2c13f8705004e213441781e71012077437c427f810a076c01080270c621cdc035806f002213ec13f80bb05bf02f4080868684ff1c7408480dd020614f4067804b05721ca41c083890e59076e438884d044620f2012c0c7009a073c04e820d039a093411b829305160004003865d0cea19f43378667076e177427d8039086619ac4db81ff004a040c1d681da804b02ec01241ff8bba0eac0edcac910de21641ab8868820704344bf40258cd6027408181e30cd200945648871044a2132081cac5044a29ea012c2e10cd6005432d8183020219640838265020600440f386230cca0cec01281f1060616bc2c041038cb201bc16d8623065200940bb87ef007a197a063c04d039e)) (q (ReplayFast.packedGroup 6 0x20c3e740bd8d4e10743524055925a010401e80110042289c1268001009a120c10783b7099609e414b8025000e151405e8823062e00cc0338a07033e064402a8884817b020c2a28041007a00440108a27049a00040268483041e0edc2658279052e0094003881d062e00cc03389eb033e0644441805582da1b52020c04d00020044241820f007a0084513824d076e132c13c829700d6001c02a81510296010404bcba913d5015602a892c80af020c4ed405582ae28ec020c453085d0086035803d076e0094000804d0022120c10780c701a6015400f805709f6092402080d7012e03242608675004218dc07f8225044e036405e89d511ce1a2c0ab809d16c20a14025804914a20cac229844081ff00f41db804d00ae025c06484c10e8a009433a8055018e034c035801108de080407f8419062204e41ac8993029625e207fc01f0219032604b8025007a0edc03580c700aa015c02080d7003e034c3878667019203fc186810d820604340a8897481ff25ec0a5813a81931c3c05f851501530a140804097804a00f41db806b018e015402b804101ae034c04b80a90e1e199c01080bf0c5a14545b080c90096052c179897a815301ac012803d076e031c0698055012e02a403f8a5681af034c33f87610e32031426080968083015c012803d076e031c02084bf097a1c3a020c06b00ae092427d8055004a00f41db80c701a6000402680110906083c237800709b2186c04b80410e1e199c01080bf0c5a14540648151029625ec1868a0e819329ac1d080ff05e62992020c01f0906099c05489370f3a27840a9815701922ec40208675024a10bc01086a10c6e0ffc62d40a9829608844f7405780aa009401e83b7018e034c03580010cfa1c5c3af80c500ae1da42618097933a052c4c14057800201343a6803d076e1d7c01280c701a61c5c33e80c504020d0c3aa8011187a120a02ac025007a0edc06380d300020134008848300aa19f43a687170ebe031410080570686130c3aa8c3d0ed10156012803d076e031c026809700aa1c243a280c50982015a04bc025007a0edc06380d300d6199c33a84c100ae05ec18b830f12f6025c6308a6a812f08840a68aac80af009401e83b7018e034c03581c7062e206202ac06b049200f41db8001009a0044241820f012e015402b81cb0516035c26084bf0d161d8413280bd09ee037c24984950a661d3c380853f07a602a407b40d7800201340088483041e025c02a805703960a2c0358249004a00f41db80c70e1e1a0c25e83cf017e1c6406f84f70a66122c24984950b821c2c37c834301520e1c1be4057804a00f41db80c701a601ac000804d0022120c107846f000e02140e486050832107402b870f0d0602fc06b898912f6053409dc995073e265a02bc4c1097e1d6c3458761017a035c019819f052e0a0c21a86d300ae1cfc09d80431101015604b8025007a0edc06380d300d6000402680110906083c23781e9010a07243028419083a07fc26084bf0eb601543b041ff804a00f41db80c701a6000402680110906083c3878713097a1c6402acb6117d20a14631829716be067c21a805483d3009401e83b7018e034c000804d0022120c10781cb051604020aac155167d025e0358249002211bc5d686190a76025a0bdc16f108101ae01e83b7004a0004003804d0d8a1ae4035800700021b14012865d049600f41db86bd009a0044241820f08de12ec51384cb175a093413c8619039608bc29d8085091e0342035c06b0d5e031e1268c7080d71af432e8217018a13040698347138500f60128001000e01340da82ad079200e4219803d00d61acc362865d0d5e031c011862702f607a420d86c1033e09fa0f4c17b06520bf40f48a5114de298411283ad133107a60f48aad1522089c1d689a283d3088c11089c7075a2b5a0bdc3ab075e05ec0ea8a45044226b417e89b883ab29ec17e8a9082f70c0417f8a5914ea08844d440c7800e000403586c5004a1974125803d0d5e013435c86b3086600e41e482ad0022120c23780c709762eb430c853b01c202140488be50c85031e12581db018e05bc05d83ad01be14ec30c84d904462d5a0b7c15510a6088440c4155844e088c40740c787962102035c03d000e00042198025007201341e482ad00d619f439b8717004e031c08583ad0756035c1b182270795042e07c814d106a0bec41b40f9903e0bec41040d7821a202a063c1db01f20ebc081406b807a001c0008433004a00e4026801108de031c335872b0e0a035c03581db0082042c111814b13d5042e5288225011604e2035c0d7007a031c38280250cd60134000801108de001c01c843300d6092427d8483083a1ccc085809902ae054431889d513c2067c63c822508b225d425780cf01f613da085c70506c60fd43828363043619ac0848937103620cc0aa8225021a037c067853b17d20a2424a81d50df5035e01e80c70e0a0094335804d000200442378007007210cc1e4806b0492120c25d83af175a183c30c85670a76042c20e87330232037c07080bd010a035c3438b4317d62d8422c86fb00760ffc21b82610d361b340c1813b02dd04660ab81510d09042e08180bd0d0e2d8401d80f9013218c402486cd027605ec131816e81f32134110883c818f001c0008433004a00e402683c9055a108406383ab1595031e008846f0492) (q (ReplayFast.packedGroup 6 0x3fe1e6833105c60c8a06dc21d043e269a02ac3b501a6221c00086630cce19d40dc84c1152e269c1d08aa0809b133c000825f0516028c00f804d00aa13ec06d86630cce19d412281b9038613043d484a309b9036e27d80010212092c2be8611165613742f580df0386089c36f405581a6000437b867d0e2e1d7c12181b9021203143c48b3701bd013606984cf0002013437b867d0e2e1d7c12180c501b61e341118788809b034c00084fb0bf2198c3338675048a130426d861b17621ea4110878a804b004400080a1004a013402a874d0cde1a7c3738123024a04a408781bb11fe1ae448080ff02361d141db803c821b097c2fc40ff8212092c27d824f01b202ec06e853b0c320a242f5825f1025036659a822f0dfa09d408b86ce80ab0134012800101420154480806b01af23dc1ab88fc80d70c441564055809a009400080a1091200440dd86f70cc61a541258471024a049c37a80550dba0824375838700fe00045b98beb0c89015609281230212092c27d81d9051214ec03f80dc809b009400081c30cc6022c373402580220004012804d0d2a196c04a869e809b00040918129009a015437b80950e990156000824b09ba185c2f9807509122aa4552845108921bcc04a8748809b04a4093800101421224331866f03721eec55282d714fa01061ac8a9c807b114421640258002028424480110efe248448187810042048c09281270f7e0094331867d0cde043c0db87910cba186c5d8825f02d6086432f866717be0634127815f062e30ca012c0010912049c09281230f02240c490877f004a1bdc3a6810f036e1b1401e80dd0a6e14ec297828903fa097c0ec816b0432195c38186d90e2e081c0c6824f02b6057a01ec0bb04421c5c127822f166a09d438181170db1009603f813880431a9c32d80c70c0a02ec110801f02961a5c348824f045e0a3c0af40118002008434a86a70cb6004434f809508ee0152008c00100421a5435382450cb6221c1de83b50d361a8400884dd0c3214ec01281b91446286c1b28a17143a0bf41d080de804b000401086950d4e091400884dd0c3214ec1da86a10cb6031c03f8543009a2362008c3b5077a070c01281bb007a2614008804080cf093c06940218002008403381c30dee198c06b807300d5035e04280010dce11c404886f517ca1912035c0010dee0ef41da86ef01b2035c1da83bd0002198c12780a3003e01ac06880c918e9036601c84330d56052c41740c980021b8c37b824b097608ac57585eb0d561864051853b003e037a033c0210002019c0648353110e0ef41da80d9021e06e451189851442286c242836501a60344219842d082e285c10b824f04ee066409f8231052e158426584b30b1e287c1528435058a0afc15c8a1881b3000437b86630dde092c26e86190a76037c00f814b0d56028c12780d7899e1b7c06984c1131d032604280010912291c51181b90dce02f418883a6817b000424482ad074d019e0108085000202ec03381b90442198c36f80d900d61224373883117320e9a035c1d1077a0ed42658279045e093c01c8433105d019e0428001144612242428887076a287450d83a10cea1bbc0478be50ca500860008021004a015403f8a2306d2236202ac48901422392026c3b5110e00941b48367145e290451c83a10cea1d7c6278604804b00945108083147d009602a8433004a020450e40258286000411081bb004a1b7c00f800680430004010803d0082058c02a80a3049e01341da84cf01a6263c4c2822303761b7a026c46f00020284156804c80ab11bc00083bd06220284026c3a711b206ec3734041800201040a586ab0d8a06ec23b8a210d720ef42194041800220bc3fa8433077a028201ec001003e00f44c58a2111c6187c01283bd179500f600f83170072050c0128b391439009600081bb0dee198c12580e10a7618642f58223082a04fc2ad8b15178d00860128021062e00e40a1815d007a3044216403d800200f447288b311b21224242836506a6221c1da88db11be237406880d308da105c13b8217027e0a5c2b08af30966163c578832711c100f600080a106d2250452040258002238c523836901410086000802511ca22cc24483bd076a0082012c00101420da41de83b5131a0086219801181a6001e12780a2800301340038001002211bc241820f004a00f41db806b0042289c265824d04f2072c1178297010a02ec0208055017a0534033842f062e115c0ce80c7019220ac41640c98252212c433406780aa01ac05e814d0082009401e83b700220084513824d0002132c13c804d0906083c14b800700ce26cc0038025007a00440108a27049a00040268483041e0edc2658279052e010402a80bd00d60534033822f0176072c042846f0066066c03480c70192020c51040c9824e020c3ef40c78d4e04e432d4067947e21a401980670322066c03488a30fce05b40938692817b0154020803d00220084513824d00020134241820f076e132c13c829700d600940038937018e20e418b803314ce067c0cd8069017a049c3e840c78002001c06380c9085e28da064c041007a00440108a27049a00040268483041e0edc2658279052e0094003819f00662b3a063c041159e24dc02a804d004a00040088483041e00f40108a27049a0edc2658279052e01ac0038033033e066c03480bd024e) (ReplayFast.packedGroup 6 0xf641c683950e9619541da83bd04221d7439a81330006003c31c8023015e17ac26e84bb098206ec38a804d0163093c63840af8046185c30c850b0b5e14ec031830301be061420b80c50b41024e12185e508e6030c30c8393072e0e3c29d864b0e3e08441de81330e36003c01a862f00462e140dc884e8093001c00086630092054c33e809307de0ffc200867b0cd20e4c0614093800e01240a98093076a19d41de80010cc619f4122819b033a04d409b8459051a07bc10282130422000c21988a10cca19ec242809b0c7e028c26d8473072e00d4032861502ee21d4284852f0cbe1264057816d03c2288a049c67d033a000433184890cde2d343c8867b0c2a07ec1c7852f01860fbc09a81370422000c31f80930161054e00380490336000433183b9077e0f0c0c880a1007219740a9814b18e2034c0b78666833706740008663052204d41f783ff080219ec3348393018619f41df84e909ce066a061c1fb0bca11cc1fc40498002198c00380490cfa030c216842f077a0edc1868317032a1224337867502be11dc12784cf01a6199c04384c104422ac2061c0010cc6012433e82450cee001c0e38887077a0ed433580c30cea0ce41498291026604d42bf83ef088e17c430884db09ba13040dd866703aa093c02641c78912066e050813a8187000433180490cfa091433b80070186026c050836904220ed433a819b18e2199c2608aad03762b8a0cdc66b067219f425d84cf0996136c13c819b0c2d030e33b866b0672000433180490cfa0914003813b08de122424284dd076a084c30b80c3099e132c13c819b852e063c2fa865e81870ed44438c7101a6015401240498002198c00383b9077e0f0c1788675014219bc1568153009204ec2738c7101a625f401281b906b22a6a024c3bf07860ab400080a1077219d41788663024213a4272843118e2050c0ca80d302be25f401a81e30222016433485470026144c00587b8800f000400383b9077e0f0c17880a1055a0044331866f0cb619ac33a8153021e07dc32e825d18e2034c33389870472048c0948049032219dc27f8b270186188c2f981970b02058427282408323097421480db83320582061c339089d012610c80da80230efc1e182ad0002028406186e700220a4c14a804909c2138c0bd8091016a19120bdc9091852246a024c3b900021bbc1df86e707860ab405082f118e2034c36f897d018a0122061c001077e02841dc81530186094c63840c380020efc05081530772034c061415389c2138c09dc13b037230aa09dc90103762482061c3bf07860ab41dc82f101861394064811b046603fc384870f010e22e41ab88bc823724140dd892481ff08cc38783a507462442064c1b9038602545498ab1134a0e943a240c3804a06e404a8aad134602fe1138708804b22fc4898923074a08cc3874011877e0f0c156800101420ee417886e70dde004406986df018a00944be80498b2e07d41ac84e5117d009627084e3138a26b41af88be802300041df86e701420ee41e1825318e21384271816100721aac0a587ff10de0d6c4344007800200440128887077a0ed40248217000e1bdc33186950dc61bbc1258109024604940938129017e074463880bb01a2093c079843300721aac2da814b10c2037c17185390b261b94285805b0fde012c31540bf80021bdc27d84bb0996136c30b861b0be62ec40b586c9086e11243794021845e02ec0644007809200941da83bd110e00440038123024a04a4087802108661b1432e86b30d7a042405f86bd0d8a1b1c26584bd03a22ab405d81b9037604e205fc24509f602fc3608437086a1aa435b816d02d60f3419882e3176216cc19140bf848a0ce42248b290be205ac30886a909ba10ec0dd86b705c62a42010c24f014631c400f80350976132c0cb827902c208bc21680bb004206e40dd81b70186037c30285330e6e1d7c2d88437086a1b6405f8740818710b433e866b0cea136c30785b1086e10d432f866d017f05b407f4021885a0084335867508a22a3c21a82e30cd90086216824301be14ec30c85eb0e6e1d7c2288435151e0b8c3a040078d4e196c1228021000e01341278c710976132c26d82790c3208bc29d80bb01bd013621980391099001e00f814b000e1a42024c025076a004400084cf01a6012434a86a70cb61a5c35080c50982269c010c1b903760082024c3b501a6133c1de80010246049402484330072013408786c50cba1abc35e817b018a13040dc89a6809b1b7c355814b03b501260928123076a000402680490dee198c36f824b02a6086408d4049809a0ef41da8123024a034c267888702f61c5c333870f0e0a091402481bb0276030c3334049821213ec26e86050272186c00f8023017e2ec4316851502d62e3c02486ca82f70ed406984cf0472046c0dd8221044627241b488c28237034c26780db023613ec0a986750982136c3d484a282a713ec084857d0c222cac2f5822701b9046e33e875f021203142a18789166d01361de83b50246049402680d3099e221c000811b0dee19f438b875f0372031409dc99f134e0e7c4d0411b824a048c1da80d3077a000427d80550212092c08d86df0dde031426085eb134e186c10c8bb0823713ec0948125024606e40e184dd0c1e185c30d85b10be62ec40b580db0e1e1c143658bdf0076112438984390e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc5a6821502ba1a8414b8123021901260428a6314be29a40248a71073e1cc417e8062809329b4219842d0332021449b84cf0996093c0438279015e0a5c11780b301761f4c09380c6805b004c1da83c1077e0ef44438007001e24dc000802d085a10cc0cc8049037206ec47988eb090a23b402680a3003e018c1d0839f116a23d40698bab042612cc063812911dd018e33a86050ebd013612780d3010222d2024c00711ce01dc5274013800e003c009802d007a23cc52981c311cd00f600085e8805b30845284013800e003c00080a101da03bc1e283c7014612242198a51037629b2007c0010026003c05080ed01de0f141dd83c701461b8c15682f10866291441e400f8002004c373802d001e122427283c311e20ab4533835914b900b600080130dce008c0358a6706b623c2011c57714b60d6c474401380020ef41df83c1076a1b8c331801100421aac2198039004e20f2008c6ef0cc61bdc36f84cf01a60314260899c801f29a45368001001e221c1de83bf07820ed453184330cc61bbc1cf8021099e29c2007c0010dce01ac6128a5e800f000400383c1078a0eec1e38489055a0bc4007842d086606642cd801f01da00b407480110dce1bbc0098023007a0d6448a83a1118100f655d83a1135d008e54e80751239004e00383c500020f041dd83c70912003c219842d0332166c00f80ed005a03a400886e30c560cec15686e7074e1bdc23886f5169a1a5409181270252018c29285ab170e0c14370835706be0ff448c401185e20ab400881c3037623f447b88fb116e0e841ab874480230bc4009801500222a740dc891c80230e840084015918206e44d24013922a06e454940118ebe1d143988637048a137419d86170b5e0c141ac80831205003e00383c507760bc41e082ad00020f1c244800f027603940768163004606ec3e38add10de27140a583a10d79003e00383c507760bc41e082ad00020f1c24486e70dde003c008817b1852305a008c007000203b40b186ab029626d2007cabf15862ae41ad83a1121203944d640078002001c0248011002a003c02680a10dce024c0ca816302c22e64148824f026600f41db86e3006a02bc00986450dc2024415089088127000400a804d0dce028402480110912003c37b80070d56052c0498add10de24841ac8b991585024e37384710dea100c155817b06be0d6c55f404d801e01240088001002a1bdc1258887077a0ed4377803d00421aac01c814b009a2184049853b0c3217ac1cf8868812701fc06f403d8dde1bdc36f84cf01a6031426089c6801f00540248011001e0ef41da8433007a00861278c71099609e4010403d800200540248011001e0ed437786f704961b7c26780d3018a130426d89a70c3214ec03a80dc801f01240088001002a001c244806b0dce003c0ca80c302be024c1488135007a00041db830d0049030e00086e709121bdc00f8317085a02bc5a680c2801f000400a86e70092004424486f7000e10bc355800f169a052c061c6450dea0244238860481270654043400f8002005400380a109d61b8410880b9001e18ac19f80030dce012400884890dee092c21786ab169a052c0a286f500c611c46328524810f093c0af40258dde1b7c26780d303ea25f200ac0490022001c0008015004a10b421783bd076e0c5c186819502be12241278087099e034c06440258002024c04d80490022001c0e3813b110e0ef41da8365018600e40ca8161049e2d9406980890049030e01181b90185024e00a80490022001c000809302a612241b48365110e0ef421680af0187242448980c30ffd054e0498015009200440038001010e071c09d8887077a0d9c057802303761f1c561886f0187052c17e8bc2815f084401c8035032a003c0994087800210b421783bd076e0c5c186819502be028412784cf01a6046c11980ff0e2e1c243878477010d024e0038211010a02d2011c84d029607545e14015809200440038001033a024c0578211002a04cc09a8727001e0fbc1ff863b0ece121419f8393018606e40e180950e9a0ef439b80350046213a061c1fb0c76090c06184ad0c022cac0708b851706007c39b86c50856058a061c4fd0c76090c0dd84750e9a221c1de83b50e6e00d43af8023108e182c1cd8848815f01240088007033a000404d80af026a0ffc2428451027502be02480930022195c04781f90002026c0038291040a084c3818767090a0e5c09d80af120623940ee81df16de14c425440af872e023c0fc824308ea1d341de84330146007c5b48451000604da049c007033a0124008800101260fbc09a8459051a0a441098211090a026c061815308e611dc3a583bd076a10cc057823c82a7181409c8903003e052c05d822102be08bc35740c38386023c04a864f077a0ed421983a9015f007c0514093800e067402480110002024c09a82130422121404d80af0372070c55240af923e06ec47f409389f6001c0ce80490486004400083ff080212140498725015e030c30a86170c3214bc2d7853b02a61cd41de81c70e9610ac04a86c3029603820a9c53b0486042419b85d302a60c0c06f8b87073a1d2c1da875c82a7007c01186390c92000c007865503f20b4a061c2430f2217ac26e874b097606ec44383bd076a0aa439a875d09821c54638824f0866075402640af8092090c00880070242) (ReplayFast.packedGroup 6 0x6ec002804900d600540438093091200b4020883e8127021c002801303760da4045c08314d1021e00280130372020c476406b8092001400981b9000e106400083c3077e0f1c02680a100821fda024c005002606e4000804907860ee41df83c705e202844754049800a004c0dc81bb00020054024888705e212241dd80a111e5012600088eb1886298a00ac005002600041e283bd014212244794005802606e40dd8001000a0f0c1e283bd014212240244005800e053400981b9037610640008005009a01ac04382ad091200b448582fb01160e645878221044600541d7811a8117001c00981bb083201340008489055a06e4016890b05f60f2439880e9123a0e8400a408780d6001c20c8005009a007c2088013037206dc0dd8353076a0f0401c8035032e058412784cf01160bec0438737186219aa045c3c1076a034c17080130372022c1b28369121a03fc45c408b87820ed406982e1002606e40dd808b06ce249407f801481172b1c05789ae80d7001c20c8005009a004c0dc81bb00d60ed41e08887007200d40cb8161049e034c267808b07820ed4069888706d222ec07f8916811701fc4dd406b800e1064002804d002606e40dd8001091200b4024c083123900b60008876800b001c0a68013037206ec20c800102c62f0c00286c508361b04024802d055a12240458301157601ac485408b8002218c400806b85e20eec050402d88322f0c443806b053e0c04016836910c501ae20c8163078219744438bc300d60264313819f140a11642bf802d06d22aea035c86310aa0dac3fe4049800e10640b1814d1786004c0dc80050d8a106c36081b70376000402082fb00920ed41e086bd0cba0b8c07086b70a7618645d684bd086a1b1a024c2ad0912216a002c00700020ee41df83c705e20ab4050802d00820012016c7fd0602241a009c007083200040098049005a0f0c1dc83bf078e013417880a102c6293447d814d00d5012600980070832000402483c3078a0ef405984890dce02840a686ab02c60c3c1898a7511f60d7c54940498026001c20c800100920ee402682f102c629340a686aa809300043718013000e106437b841b08421bcc355819902c6058412d824f0cc601541da85dd09121b9c050808b11f623dc481804909aa0d5c5504013800e10640008013016202cc371809305fe1aac4198421009a1bda059c00107860f141de8a4f09121b9c0508a5306b6239a058c013000e1064000814d0d56024c17a83b707860f1402a8217049e2cc40b0831b031a066422040938832058c00086e3009a0bec37b841b0de606640b0825b049e01541da85dd09121b9c05088f714fa0d6c53b40558dbe198c37b86ef01a6133c06284c1134d004e00384190126004c0208833029a2f0c1f182ad06ca0d9c42781c30ff1010620c815705fe2f0a009c093000e1064026801300820f0401c8035032e0584127808900a902be1d280ae80ab0ed426783c100aa19f2026c3c7007200d412e804c8083024c15680070002004c24481c314fa0bec020872a812700041e183bd002612240e18077153901ae35c80950cb900b600981c3000e1064000802d077a122454e8a5315260534183830f14fa058c63b402d8026070c0038419000200b403580350072065c0b0824f0126122462e83b5151a293426780d3152e267c1d180af844e1c3a049c1c3010a294c5498887061601241788a7d15620eb454e801506b202fa035c00107820eec24482f1152500b600981c3000e1064000802d09120d9462e8a4d14ea211c0a68301178500b6003841914a62a4c427814d110e2f0c156830114f9004e00380010026122401680a101da03bc1e283bb01460ab4178806b07c629d4180884680d71cdc39586b308ee0534529402d8002004c24480070832239c481814d005a135423b811b0d72058c5cc88f7009223ec03582fb076e1caa024c30f07560bc2016c0010912240c20c874d0d8a058c5cc80d68027001c20c8353110e0ef41da8013081a012447388fb010e23dc01688fd09aa0e7c3af4087829a0bec57e87370e6216342608502809312ec1da83c1077a221c003836906ce012426a87370ebe021c5268a8d029a0e8c362899f0162034a043c2fb073e29da024ca7d15262a7417d839f0e61004e443801300922a4c1b488fa809300b41da8353000e103c035836914a629f40248ab080d7103c473890511ee01260a68048805b0d941b3890280270ed41de888706a6001c23781c1037e004c0a68411005a236447d811b099e085c09f85610ab62bcc2c78b1512b21ee457e88f70afe23f447f845f0c2500b60038013082205341da83c1077a221c1a98367005a2a845468a770093133c10b8bf8805b10440a6845f005a286c54b84cf042e0122031c035009b065c0b04049827e2bcc5fe8af107d62a52016c02d150230d45fe8a7e805b10440a682fb01022bf42f6866b0b1a13fc08480dd15e614ec09f81810f55004e1da888706a6001c49b88e7149a295c1b3840f1492293c17d845f169e0fac5fe8a54800f00040038937001e004c44383bd077e0f041da802d010a0da41b3809b009206ec5288a4d1492293c2168433033201341d0839f1322295c06980d11756021c10880b3006a01b43e7804b024e1a74171869a809b10cc2168199037e06ec49b86750ebe1cc423982fd0eba)) (q (ReplayFast.packedGroup 6 0x241e083bf076a003c3af8675048a2ad2003c009110e0f041df83b5000a034c26780070e1e012401289d5044a25d2004c005000200241e183b9078e0ab417880a1002201043a280150d72097401184e3009a058a00ac009078600141568001078e028400880410e5619bc0a180270072022a008c00907720f0c17882ad078e0014270803d09ce0134638816301a625ec33a87310d7a1c3c013810b020605540374009800200540508489000a0af40008015014212240078005002e007c5cc80410e9a19bc122805507920084187800700c602ec06f85390aca0044638824f0d7200243a4841d030e0562004c0010912001400a80a1002e2e64020800f0e9a11cc3a5805500420f241878007002231c414884b907de093c35c82450cde007c03180bb01be14dc2ac8b4d07fa1a7c38f81f7030604bc00180090172193a008c00f000a000400a80a10912005c5cc80410e9a0914337801f00c602ec06f853b0c32015401083c9061e001c18b802d08e61d2c08484fb002212ec265822b09b600bc3a48b4d0d3e07dc06d86b9028e0a2421b816b0d9d00be00f841d0d7200bc0b08633031a1e9c0b686ce80c7001400a800f00aa008400b83c9061e001c00080a109122e64020874d08e61d2c4bd84cb04f208bc1488bfd09690156000801501420014244801717320104007801100aa1c24031806b13d202044bb406b837a08844584063800a000400a80a10912005c5cc804100aa1c241db872b0022003c1d783ad00c601ac0de822311ad01ae4f389eb05f6278a031c00f000a000400a80a10912005c5cc80410e9a0914337801f0176037c29d861900aa1c2400884190bd6088c46489e880ab005c00a83b700720004050802d000a12245cc8041001e1d34239874b0cde042412284fb003e00441278013085a2d3434f81f701b202ec1d780df046214ec12f8275051205a4367402d801e00144e681bd1189005e00080150142021c244800f000a00b41db85dd00821d34337801700aa11cc051842d0e960a4422884b8805b0044000801501421224007800507920084016874d0cde091402a8419061a018c4688ab7119d018e044800e80ab000400a80a1010e0044007800502c61ae40358151037a27aa016c00f000a11dc020867d062202540b1806b0d8900863af84770e89005600880010912003c00283c507760ab4178801513e6278c4fb89f1037a232c01680e501de207c4bc80a304420e842198731179227d200ac3bb078a0ab40008489000a0054010806300821cac3a282fd00aa022e043882680ab0eec1e282f1000a03c40748054810f003c00287f3037a2072031c015078a001401680e501de028c2198a07010225fa010c3bb078a0bc40008489001e00144f38a0113fe06f42168433119e0664016859a802b0eec1e282f1055a0004244800f000a00544f38a0113fa06f41ab88cf0e5600b418080f8802b0eec1e282ad00021224007800505f61cdc398872b08ee010450480e507422602008c0010912003c00289d513be06f446380a101ca1a12007c0050002018c010800f00220f141dd83c10dc60ab417889d705f62762008c06300420004002801109121b9c05089df118e0d6c4ed401180c6008400083b5002a0042031c00500020f0c1dc83bf078e0ab417886ef0dce028402084e109ce008e4bd8c7101a500860028001004212243738023078a0eec15682f10dde010407280ef00ab31644bd4023800200843738489000a028402a80210046018c25d80010142198c37384890dee00141e4804106220c4c0b186ab00d60244322800500022fac05a86dd03de085437a8471071e18244e981df13d901ae46981510fe5018e00080a10dce122437b800500c60f24638804105220c4403588d714220d6c505406b8002028433186e7000a02d4322809111aa13544694063800a0152011c001004202843738489000a008c02ac5dd00810126323802480831e144f98a0906be2342012c9ef1882260a011c0010dbe198c37b80050dde034c26780c50982260a010c00500020ed41e080150dbe015406984cf0442088c4c1401580020f0433183bd076a1bdc00a8419004210ca00ac0010782198c1de86e3000a004c35580390842009c412401382c6093c031400781a6133c4bd40058002001c20c8013000a008c00a814d0d56058c01283b5077a0f0444386e3006a065c0b0824f0dbe034c2678221044626f417d89b106ce01d44614025800e10640028001004600540a686ab02c6007c37b84890dce00b45cc80410dc60edc1e2802f061e0e9c331862b049600941278161051e06340cc822f0d921bcc05d816d0f4d01060038419000a00040118015029a1aac0b1802d0dce122400f86f700260bd420d86f3033211640b083ef046e096c12786630dbe088411180df0a6e14ec2ce8619175a11c437a8b4d07fa1a5437082a1071a0cdc16781270179008e0028007083200041e183b9077e013437182f1055a058c35581570215005649b80050026001c20c80010dee005437183c5077a122437380a1011611c401186f506260aac20181630d2a1aac094812702ae20ec16b87b2802b000400286f7000e106420d84210de61aac0cc845902c6058412d824f00220ed42ee84890dce00b400a8c2505421b841fe86f508e229a200ac02314bd001600980070002) (ReplayFast.packedGroup 6 0x70603d8806823b055c0a688388133047404c81c0823b020c03e811c8383253c03c89a0837f1f6c0dec07d0f8106b649c80791309069603d8970834731146038c62833b0dd44a9419b82520f9c0b68b168333201403c880e832b103c57e82fb16b9064618f8b0c831710540ef82230ef9061e0c382f716e2160c2848611031612ac14381fb09b611f20c5c47b08f2091426d418789f613f423c418587da30120c1c9e900f624c20c0c0cf077603520bec17d15420e94546417d87420e8c54b417b88be11a4558412b83ba04aa0bcc21702d30e64268415f80022d120acc35705c90096209802482ab104461f415388d21312052c38b0149051e257848304b2311209dc5110f2d04e60a6854b0ac2044408a813f147a07dc0be81bb0382098c2bd413385f6053457e858d0b222bcc2f1854d027e28f42138111022a098c0be823f09b207dc251412b83c228c208dc3810941041e233812a8203105c2c240bd817a2a2447c89e481b72e8c08840118022036c51a83771485036e1bc837b146503264b781df129d030e03f8926817b02f40dc81bb121d02f64fd88cc81572c24524407386f22a0a02aca8b06ee2a7a017c02f021900c6018807b00f202f44d0403180e60154494402f98ae036c12a84df0906083c14d829901860b64018802f06de02ac0cc842d076e2ff425b40ab841e0a5c0558279094212da018c4cd09e212da017c031005e09dc080402f89be315c24180db005e083c5e8402f8186137c62b848301b600c414d825508de08bc59a8279005e0f1404e813309420322017c08505360e04344872f0eae1d0c3908759020e0f5c27d802e8187114401880db18ae137c2168255062e15c412a815f051e06344998c7b170100c614c829b18ae036c12a84df0906083c20c846f097602ec061842d0236051c0a9813b00620fbc204815b052e0b6c2b8817900060f144998bd11702021401d815509ae04e430b86790be611220aac765004e18f20a9c255006215e20a3c28307ed04ee26f848318ae083c06d8255018610b408d829b05320b64018815b078a15c409d4031851e09e4142815f0062033a09dcbd1013a006c01640c389be06645d580c3052d04ce1db8c6909260dfa097c29b0701036e63383b709be10bc24180db18ad047e041894c823b0204494411b876e31a208cc07b1505036e1078c69179e09e412680da821b00041f0410b858e0aca084c423127d040e1f58afe81ff019463d40f982da14045da40ef81c600ca076c4df085d0396424807d1009038607088af12ba0d644b640e181c222b41af895a81c30d6c1ab88aa81bf0a6c14e804b065d004e14c829b0025036e229829681b3067409a402f866e00ba06bc4f904de16f2064c215096d031e0d281ad029d03161f487948137038c04d40c389e61332011c413063e008a05fc27304fa033a05ec07d00ee229a039c08100e601e445640ad8aea08a2052c1f3014a02b2055c24d0155023e047824315ee14b406e40b9895e311c62240b7862a15fa05ac28b052605da059c31f056102c60a587aa80af020c03d8931010601ec02b893e810f30340054057810601ec059895f0162015c09480b712e2251c04380b5035e06a45918c1a810f104420b896b12c630dc043830912b502de041807b016211ac05a8415128d02ce041807b128e01ec04180b3127e02c44988129016a02560d781a9012902d609480af972a2e845738b15015e0472059c41705de258a058c08300f60f9c49f40098a8e0022057c1a30225028e16c801c813301fc04bc07b125502565aa81128127034458e80d28123052c5cd408b85260a540e64087984630dc18d82f507c901be041807b12c501ae03d808312b5018e17a85ee80af01ec03f8055810624aa026c07b11590126278843e808311a423689a6807b16dc2d3835107ba0ba2013c44d0a56009a017c38d054216e2016c215016d009e1a0818a804b11a45eb402388d20e7c589402188a210f200bc3e908ca2be416a4015823e2ba43d5401380261f543eb82c50fb9004e53c82c9059a29ca008c93b12860dd449f400f829a0b42002c00f000a01ec007c95500fa2a7a004c11303522e52003c955000b020c4b74001800a00241de83bf0782221c0038011007210cc00780010e6e1b140138825002a03e2007c009077e0ef4003801108660f0401c8887001e0014335865d136e27ac41289f506ca0d9c50681bd11a5000600483bf077a001c0088433078200e4443800f000a000400b80990046004c4ea89d913ba277c17f8473037a13545e186310e6a231c4f0841d01361ccc10a8119033e2eaa009c023002e00241df83bd000e00442198005012e001c0088009110e0ef4007800502a20084359836705fe004a011c01700120efc1de8007002210cc00283650046275401089ea8047001402b800906d2005c1b283bf077a001c0088433000a008403a88d28043001c0088009110e0ef400281510d660c0417f89f0802f001400483bd0782001c00880391605005600483bd0782001c0088039000a0d941b3808a8027279c46781bd1401004600483c1077e0ef41da800f0026093c6388419085a028c25d84cb003e09e411780bb002210d400a866d0cfa19ac17183cd048a170a00ac01100120efc1de800f0486037c29c853b0b5e18642f587370e820b8c19883028023))) (q (q (ReplayFast.packedGroup 6 0x2ec25d815515061e8c3d08187109201940a880ef062e050c54d8139153a253c1c080c502c62a7a0c3c15f150604340ea801f02960bf40558021153e253c1c28163825a0dec0f286fe82ab04cc0248417009a026400a807d029e0fb407b82f505fa20140a8c0e31865053e0af894a82830084428404980920804527413383aa01bc120404d8412013408ec20911fa01c44a74103972a2c4c2ca834b056903de5db8349069e2c1a06dc2c703c502ae18c81630d6901de0a581b10352053a01ec4170bc20f7c28d854d0b1e00f200ac077002a0fc4041801480ef01dc0ea8015015601ba05bc07b12b502ae00a81c3097602ac00a815f01060622056c07b12d102ae1f6831f00f602b420b816d035e06ac57a4077802a01260418218807b052c17e811500560a9c15181bb036e03741c685bf06c10056024888b03aa005401e80491122225c207889507ce04a40a681110b42152c2a48b15042e169c5798ba1147a059c031821f1125018e27889d109a1012600a803d03aa070c04b80b701b6012452780f7153501261f38129009205b420b877b03fe03dc58b8143023a169c03b834f1202018c2ec404987ce04a452881030156059c0248445184e11640cf819d081e01dc17d88e7084a03bc0a840ab881e0f9c0948b1706920d3c00080aa8207295423282251642040a06dca9101ee293205bc01502aa2a6201ec1c7016e00540e18097007a2a64094813309e2000406d8a4f02da105c3bd85cf028615542a785530b4e2c545798141042e13441cc85d903f22a7417a85cb02b317bc47e4133949e05b420b877b0336173c0a185550aa6169c5798141042e116c5e782f918cd00f605b81c3012e04cc0aa84f10002036c100816d082e1dec0fb819b0b9e050c22f807706920d341a78555109e240c031803c81b7057c26f84cd042e036c0b684170475036e52480db1495055600a8b7c826702dc00a8b7d040205b420b877b0336173c0a1823306920d341a7855518ce0bd401e40b7802a07540e18097112202dc546411380e223ea05bca8f0252088452685550a9e1dec0fb858f162a050c4238077022623ec0da85ef0c3e0bd418a8353054e29d2017c15f171900560178245038602dc00a888b112e224c3ba877307da12ec0008133111900561f684bb063e055454d8a4f02da00520aac31f02b2061c0aa819c830f103c18f83ed05f62c441a68b0a82b30fb418f807d097629440b680ad03a6061c55584f1046e00045978aa914f60dbc0ac4187882e0fb412340b7816e057c44740b782d200bc122815f150e292c20781fd00021584539858f0b4e2ee2053cbf5112500560fe814d0aba005408085950a3a254c02380a703dd00be12281d5016e00bc4498a4f01db0c7c228816d082e12942ae85a303b500be1f6845108320fbc25d802f091613c4010800100922f040ca888b0f3629240b3831b14a60d5c252845f02b2162c2fd837106e6061c153402f87da1144076889b043e2fdc0178017057e08aa017c02f09be00041a9842d18262232076c451063e03b4117855d0b4607ec0b6841703b704f40ed82e683f70fb452a8a5306ea05640cec001149103b618f83ed005e137c00080ed06a610b40a182f517aa29545248589033902de05b81c797da224a05bc0b702d3057c54140b78386025c1228451016e0434278800100922f040af8a7302ce0c6c525819515120d5c0e382f5046a050c11f8101045a05a20e3cb0505cd065626f8c69076e10b205bc24502be2a2c0fd8a4b07d605b420b8bbb043a2ef41ef8b17016e050c2c78121038e29ca099c1950265091e0ce846515f109160ea8241847a2a3211fcbdf170224ca0aac16d07da055c0aa834d173908f603e894c84772bec2e7410394aa040c4a240db82520c7c1f682c5011a036c0594237895e126c58f849c8467119422f8aae816f211452587d7151602dc61a8a86845f0fb42ca822b057e02ca115cc5f080a084c25a4225881e1782110ca8f187229320ffc16d0aaa15840ff421f88ca11b444d421d882e052c5de421b80f61f0a026c0750099086603d89468413020c03b807d1151080603e894483ff173c0aa8aa282af05340ab41c38102070a0fec16d02a903de1f38129082203da0fdc46508da2a2a0fcca991092224c52781f782961dea0f7c26b0595010602081ee83eb2b9c2ca84f117a61e5c0e98167165e2e4c22141f3873e0f7c2c785b7173e2c4c15785a483df270c23589a083d30d2415241a3829a03120cac40f06ae117c5f84179858a2e441f2858b0636177c1968bc08043105c278845100422f6c18d8167094a15742d1814102f20baa09cc2fb0272163c2d38afd054617fc2ec835d06660f3419e40c585f6103c0d18353032a2d6426981b5175d00060008b48804b104c1f48375018a16dc00b8351054200920e3cc5f0b5208d204fc1b5013d06ce0d9810f163104ce1f682fb081e04cc1a48504812f071c04b41db85ea076a09cc40f0271078e093860283b7050c11a41d985222cca0eac00117c5055e2088bbc81ab094406a415182ae20ca08ec14d0296213207cc0f910d2052c50340f982a2047441140f7829a03e2056c41702da0054248877d0a3e08ec2aa82650b4e2fcc1e780f70596150404180ac839b2f9c08d417b88da05ea0e3c08300fa24a20e1c07f00f2253a04bc0971341) (ReplayFast.packedGroup 6 0x1160228b31142a171c4e54045939e171c514404181a60edc619402b8056042403d802b00fa2872015c047008a02940158009015e0102022c047008a0754052800900c5011e022807b08260754083404583aa0114209811f12c50116052800903aa259c0158956808302940048aa0807b0db4018c385074e00443a1402f80ee2efa015c133082601ec49a800901e500060008ac08053105401485e103be088c283856903662e6a00bca17144a286c1628016802b0054014c4150019003e02f81ac801b057c0068b7b15060036055809500c2003c23781d5005600340048080801b00a40068045038d00361f6800d014e066c0ab8103030600f2014c3ed005e02140148bbd008e042a014c89100521fb2017c3ed17422c541ef8519001a04e4023809e8057002401780810062050c015806501de0472015c3ed17422c541ef85a7001204742f7802b05ea1f6c3ec81850fc500c61f68ba1162a2bc45798959022204f408b8167037d00be01d802f00620214020814b033101060208096805f0fb4017814b01c900be05d8ba1162a2bc43068af307be14640888115027a2bbc092812302d608e40178085038a0f6c2b5856d0ade15cc2be80d7045213ec3d181530f3d00be0068139011200ba020c3ed15e22bcc0048aef16ee05bc0148a96801f0754007401396fe2b6a007c061012a0024055800f00260102007c009025202cc18f800f029a02340b480ed0161003e004812901660c7c0b68ae10ef6003c0808169069e03b456d4013812a002405580ad053e03040a1814d02d2043408e80e30bde03bc60e82f500b2044c009850d024e0b1c228831b187604ea060c009023a038c060811300ee3074576824f02f1030609382c712b214d42a382f50a262d9c01a40138012044c16e81370026049c34c400f85f6068c007855f112902b603080950156075405640b398322292020c1c3008102b6004812902f60bf40a5855f015a02c656d8469154d02b657081a3095e05a420281eb080d01860ea8241023a02ac04a8061015a00240588081821a0ecc0e88097010205f455082270e2102c61f6800917422c541ef802b0162038c02280b3112622740ac889881670fb45d08b1515e22bcc0b38c1d0286044408b87aa81631f6c3f181590fc102b6120808507da0024023802910a6213c0ac8848808f0fb45ca8ae715e22bcc1ef85210b3205b45de831f029e02cc59284910ed602c40a48145008e0f3c16182c104c207c43b8876f0aa1027e044802880c3025400480ac808b038c1f68af115e60f7c290816d177a2c940a18217006631ac02c80448057049c163809f0f5900a61f68ba1162a2bc457983df0a32052c28b85fd05fa00a4015807912b20454091831d00c20304121879901b9003e0b6831f001d02260a582fd0056022408a40ff81fe05441de861e81570004055416787da2e5458c859515ce04843d28c6d02ce0afc3e5418787d60fb4545418588261eba0c1c0ed153505a60b48a9a82f7214c234884882f3038c6378aec826700240524129825211b4099416988d211b4556416587da075a0b1c3ed16f502be04180ae82b3104c0ac406f88da01ba038c07d00e1056623481f282ab0fb4011414f863e2c4a081c31f02050506236846b10d904e63c98848826711ac569408788da021a094ca8d08d22a5a056c17b0159044e3ed84690fc5042e0a58846820f01f45464091882a024207cc381093d03de0b08c0f03b1022e14a808b166503ce04181a481b70ec404940c5839227e200bc417002d030e1db8034816f08c412681d8815f01f44ab40ad95be2a8422e8a9c80e301c403d88fc804b0e7c01240a59716060a04acad913d101160798044810f11ac3f54079829604fa03bc3b7077630ca037c46115be29040048a0880d73124064893e80c701ec54b405f80f6030a02bca1b00f624f2026c1b911b900f60268950804b1194012401587d6062a004c057007a005400480ac80af015c01e404d80e223fa01ec015007a000453b403d802a00f40048a9903aa2a34527804d109204a402f83ed058a155c54f817903ea0bd42a3811100f201c40a18159012d017e00a8168809b105c09487830296152c28785630b42169c0f28167042e018c54f403d929e00560418014805f07143bc87771681005603e8014804303bc60a4015800225240108129002a053c1f682c5128a105c00b802f03ea2552017c58b03d22e52010c00912a100560ea894c801b044c4a6400b812a02ba004c00100ee0134010802f00d6049c04280990176005401d81d500de020c10c841702be06241f682c7007a00242ca851315ce0614085800d00162f4c3cb831d014a05fc293805e805f020c10d40218156013403b81d5005e05a43ed8a4f151a008406d8a9a8043049c0108a9f02ca253a017c099037a02dc01783ed058e080420b801701ee0bd417d82fd010e05044264087824e038c2f78035028601640438958816f075411e407780ee03e405b80c481f3020c062c07701572f1453b40778266005404c804d021a021405d81d5097601240aa8187032a00f403d807701560194077814307b61e1c4b5813912da0314083896e815703e4055886880ef058c403403d87da01dc01e4195830e05540af8188830f020c0aa40ab85f602aa0b1c31702a105560248133002a0264026810d02be)) (q (ReplayFast.packedGroup 6 0x32010c1330035003600d800d0091007e0af801b02c6059400d40178a9a141c3e481a7002d0076093800a80372d1c15d401988c600a2008c14102f5003e0438112801301ec006400781c6001c2f780030045001e003828b00122bb4116817880130ed4001801e800f038c0048007049e08c406d801105ea00240718007049e08c409982170286015c00783990125004600480e3000601b2007cb0f126d00260718011000631ac05b8217004206d40a180a500120454007854880230064001802104aa057c07180230702007401a801b076a012c0b0829718a205e4086820f0021008630f83690006038c010815d0046038c01a809b000600b430f801902be0ed41c080d118a205e4025810d0023127c099805700221d4439782e30e79008e1de88428043022c07b400f95e6003c49b401f81c6210a00ec0031085006e0718035032e17ba00cc0e3017e079c103820301350036015800c802f00ac03c400b8056002a00ac02b0bc1003e015813e8007000c0864007820a033a001c00f000e000c00a803b088610f40c98bdd025e1282003c0150076000c00284f509e20064034800700360a5c5f38081002d006e14d8055040e03e2003c00309e213d400a803b000a001c148823117ce060400bc29d012e0ecc02c4007803201a400184f5052e001c06280eb13f2027459d83bd0071001e00184f5003201a414b801b003a0a6414d8007039e007c1de814705b1001e00184f5003201a414b801b003a003c00b844109e2005401d80a5000a0a6414d829d0042009401c815b04ba11641fe8baf000e008a012c0a505320a6c14e83c3077a1224011c3a70dd21cec05e831f0099008607383fb00bd007e5e88b528037000c27a801f0262079c001801f001e005c22083ff0035007e00780170882000c06c82050426006e097849e8033008400780170882000c27884f5000a0a74617801900360a5c09a8bfb078603c41de83b70066318c2f38579003d008600780170882000c278800505320a6c16c8b8908a211540f6829d07860edc1de83c5090600cc0b0824f04aa007e06980a100c5005e00184f5002a00ec0bb818d00d200cc1e28036802b001443c800f160205d4032805300060a6c01181e7023600840544003801e001414c829b053a007c0018015007601945808109070a04b4008873d0dfe18d419a805d0a4618742d880250eb210dc3a98027002e28640f08a34802f00ac00b8c4d18920f4409540179426005c50e402587aa09b427784ed06460c940f08a17004a287200ac015000a21e4007829b070a00445f3873d0d12010c01f86d10c6a0a0c0348176802b001443c800f0536110c21e80b503262f740bb827505020054635809702120e1400880f50d11005613a828d10f2029414d829d03960e14008873d0dfe1c3437681a1009a0c7c50c400f800a003c14d829d0a52013c01780050536007c0018b810076014407d8041002a079c030829b070a004431a86ff02fe016c13481710a4500560238015004600c4623803c80832e040a882f501de050c071802f00a203ec18d800505320a7407f81b50af231b402082bf042e011200cc01b04220062027c04f00ce0222018c047002a008c018406780ee2e02027c29b053a14a4017806701d2013c068406781760a6c14e801f01be09dc06680cb0c5200cc01a8661049e08c4197803b00ce10fc36b84c70f4e092c36d4067886a0f0c265404f853600d402882ec805f00bc14d829d009e0cba017cb81005e0262031c98700c5017e14e83b3130e017a02cc98700b101360268a1a807b0a6414d803c80630a6414d84870061018e14c83a706da1d1a02cc879021203f4346400785320db41e083bd077e00e45e88484800b001c1468005004604cc02c80670406081c1028b2d003a04bc0318b9705320a741d983b50176026c07480b901c219c43748743011e1942031c13300c5019e14d805501f10166003800500aa0a6c02c80f880c7035404c4059800e081c10180710136026202ac2990536084c10a84b10145008e14d801500b203e200ac213042a307a002c29b070a04b40028023000a0fac09680151262253c004846712e200a44a3401585360e145bd837500ce1bfc004892e800f00ac14d806302662b8400a8055000e01f45668a9f03ba059a02ac063026604b414d8385004601545bd806785320a741ba86ff03be25344a4802512ad0156015801500c604cc570829b12be03240b340238536079437f837b06f2046200ac063026604b414d838500461bfc00a805500ce0dec039406785360a7443d894d00d6253a00ac06700f6020c43e8971002a251a033c07b05360a744b0887f12e625bc0aa89648047019c14d829d030e008c0f2889f01922534035c94b0322255a011c29b053a2a7c5458ab31136008c54a4067810601aa02ac29b00aa2552031c0630149018608d84f100ca0182031c09900c60024033806500a203ec030c08500c201940428231011303a406940678132019c0f380e9017d019e0048099053607340338081052e01a406a808581d2030a040c0e7019e034412783b70071019e14d81cd0132060413c811a80c70264010c06300ce05dc5ef8069031e0082033c29b04f613d408d406382e605d403b829700c3039c0338c1c80bf1bc4351810f0d7d01661038205183d011e106820b183d) (q (ReplayFast.packedGroup 2 0x3400f801d0042007c0068049014a008c000800f0fd601fc3e28075002a1ef4283800701221ed2000c01b000200140864011804225c2000c01f0092029400d800d0042008c0128591002a01bc23580110296031c00580010a1e0484009840b03aa0afc5428128804b003405280490046005c0e040238106) (ReplayFast.packedGroup 1 0xa0034052801f0036012400080150012020c0058017024e004400c87e9000621aa002c00100422b82000c0a50036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20270 : (runProg 6 (evenMask 217) (s20270,get4 s20270 0) p20270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h67 h69 h75 h82 h83 h85 h89 h105 h110 h114 h115 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20270 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z6914,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1432 32),(R Z7543 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2673,Z3859⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7070 u85 85),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1606 96),(R Z7696 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2988,Z4194⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R Z7243 u89 89),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z1943,Z3320,Z4494⟩,⟨⟨(R u32 Z1210 32),(R Z7408 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R (R (R Z2237 u75 75) u105 105) u108 108) u111 111),Z3617,Z6223⟩⟩,⟨⟨⟨Z261,(R Z6951 u82 82),Z261,Z261⟩,⟨Z1483,(R (R Z7583 u83 83) u89 89),Z1483,Z1483⟩,Z2754,Z3974⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z7132,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1723,(R (R Z7717 u89 89) u105 105),Z1723,Z1723⟩,(R (R Z3051 u115 115) u121 121),Z4294⟩,⟨⟨Z989,Z7284,Z989,Z989⟩,(R Z1998 u55 55),Z3388,Z4568⟩,⟨⟨Z1255,(R (R Z7437 u89 89) u105 105),Z1255,Z1255⟩,Z2313,Z3661,(R (R Z6505 u89 89) u105 105)⟩⟩,⟨⟨⟨Z310,(R Z6981 u85 85),Z310,Z310⟩,⟨(R u32 Z1530 32),(R (R Z7615 u83 83) u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4058⟩,⟨⟨(R u9 Z624 9),Z7199,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1819,(R Z7753 u105 105),Z1819,Z1819⟩,Z3115,Z4354⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7329 u75 75) u83 83),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u48 Z2050 48),Z3462,Z4642⟩,⟨⟨Z1325,(R Z7471 u105 105),Z1325,Z1325⟩,(R u112 (R u110 Z2387 110) 112),Z3716,(R (R Z6768 u75 75) u89 89)⟩⟩,⟨⟨⟨Z378,Z7011,Z378,Z378⟩,⟨(R u32 Z1573 32),(R Z7662 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2902 49),Z4136⟩,⟨⟨(R Z697 u46 46),(R Z7221 u83 83),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1871,(R Z7832 u105 105),Z1871,Z1871⟩,(R u110 Z3190 110),Z4430⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7368 u75 75),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R Z2159 u46 46),Z3524,Z4706⟩,⟨⟨Z1376,(R (R Z7511 u82 82) u85 85),Z1376,Z1376⟩,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z3774,(R Z6836 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6927 u75 75),Z161,Z161⟩,⟨(R u96 Z1446 96),(R (R Z7549 u82 82) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2677 u114 114) u115 115),Z3866⟩,⟨⟨(R u9 Z465 9),(R Z7106 u83 83),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1642 32),(R Z7702 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2997 u114 114) u121 121),Z4232⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7252,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1956,Z3333,Z4526⟩,⟨⟨(R u32 Z1219 32),(R (R Z7416 u83 83) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2247 48),Z3632,(R Z6307 u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6958 u82 82),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1489,(R Z7589 u83 83),Z1489,Z1489⟩,Z2775,Z3996⟩,⟨⟨Z531,(R (R Z7177 u75 75) u89 89),Z531,Z531⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7724 u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3075,Z4314⟩,⟨⟨Z993,(R (R Z7296 u75 75) u89 89),Z993,Z993⟩,Z2016,Z3395,Z4590⟩,⟨⟨(R u9 Z1264 9),Z7445,(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R Z2319 u46 46),Z3670,(R Z6529 u89 89)⟩⟩,⟨⟨⟨Z334,(R (R Z6985 u89 89) u105 105),Z334,Z334⟩,⟨(R u32 Z1534 32),(R (R Z7633 u85 85) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2862 u55 55),Z4080⟩,⟨⟨(R u9 Z637 9),(R (R Z7204 u82 82) u89 89),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1828,(R Z7769 u105 105),Z1828,Z1828⟩,Z3147,Z4370⟩,⟨⟨Z1100,(R (R Z7343 u75 75) u89 89),Z1100,Z1100⟩,(R u9 Z2093 9),Z3491,Z4658⟩,⟨⟨Z1352,Z7487,Z1352,Z1352⟩,(R u110 Z2399 110),Z3756,(R Z6803 u82 82)⟩⟩,⟨⟨⟨Z391,(R Z7017 u105 105),Z391,Z391⟩,⟨(R u32 Z1577 32),(R (R Z7670 u85 85) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u49 Z2910 49),Z4150⟩,⟨⟨(R u110 Z706 110),(R Z7228 u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R Z1896 u5 5) u33 33),(R u110 Z3204 110),Z4444⟩,⟨⟨Z1149,(R (R Z7377 u75 75) u105 105),Z1149,Z1149⟩,(R u110 Z2181 110),Z3561,Z4730⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R (R Z7515 u82 82) u89 89) u105 105),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u49 Z2589 49),Z3810,(R Z6867 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z185,Z6936,Z185,Z185⟩,⟨(R u96 Z1456 96),(R Z7565 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u49 Z2688 49),Z3874⟩,⟨⟨Z472,(R Z7120 u89 89),Z472,Z472⟩,⟨(R u96 Z1648 96),(R Z7707 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3025,Z4254⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7265 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u110 Z1967 110),Z3351,Z4536⟩,⟨⟨(R u96 Z1235 96),(R (R Z7423 u85 85) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2255 48),Z3641,(R (R Z6359 u82 82) u89 89)⟩⟩,⟨⟨⟨Z293,(R Z6968 u83 83),Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7595 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R Z2783 u114 114) u117 117),Z4014⟩,⟨⟨Z591,(R Z7188 u82 82),Z591,Z591⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7731 u89 89),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z3087,Z4330⟩,⟨⟨Z1035,(R (R (R Z7313 u75 75) u82 82) u105 105),Z1035,Z1035⟩,(R u48 Z2032 48),Z3437,Z4602⟩,⟨⟨(R u9 Z1273 9),Z7452,(R u9 Z1273 9),(R u9 Z1273 9)⟩,Z2341,Z3680,Z6716⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6990 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z7638 u85 85) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u119 Z2867 119),Z4096⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7208 u82 82) u105 105),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1847,(R Z7798 u105 105),Z1847,Z1847⟩,(R (R Z3157 u117 117) u121 121),Z4400⟩,⟨⟨Z1105,(R (R Z7347 u75 75) u89 89),Z1105,Z1105⟩,(R Z2104 u33 33),Z3500,Z4676⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R (R Z7494 u82 82) u83 83) u105 105),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u48 Z2406 48),Z3761,(R (R Z6822 u85 85) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),Z7030,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1582 32),(R Z7686 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2958,Z4164⟩,⟨⟨(R u110 Z717 110),(R Z7233 u85 85),(R u110 Z717 110),(R u110 Z717 110)⟩,(R (R Z1922 u69 69) u117 117),(R u119 Z3248 119),Z4452⟩,⟨⟨(R Z1173 u55 55),(R (R Z7382 u75 75) u105 105),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2191,Z3568,(R Z6059 u89 89)⟩,⟨⟨(R u32 Z1418 32),(R Z7523 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2638,Z3827,Z6902⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6945,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1477,(R (R Z7579 u83 83) u89 89),Z1477,Z1477⟩,Z2734,Z3878⟩,⟨⟨Z501,(R Z7125 u89 89),Z501,Z501⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7712 u89 89) u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3044,Z4276⟩,⟨⟨Z954,(R Z7272 u105 105),Z954,Z954⟩,(R Z1973 u104 104),Z3378,Z4550⟩,⟨⟨(R u96 Z1242 96),(R Z7429 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2295,Z3649,(R (R Z6421 u83 83) u105 105)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6975 u85 85) u105 105),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),(R Z7609 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 Z2823 119),Z4038⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7192,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7743,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3104 u108 108) u128 128),Z4342⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R (R (R Z7321 u75 75) u83 83) u89 89),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,(R u48 Z2044 48),Z3455,Z4618⟩,⟨⟨Z1315,Z7463,Z1315,Z1315⟩,(R u112 (R u110 Z2377 110) 112),Z3708,(R Z6750 u82 82)⟩⟩,⟨⟨⟨Z353,Z6996,Z353,Z353⟩,⟨(R u96 Z1558 96),(R Z7644 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2892 u104 104) u128 128),Z4122⟩,⟨⟨Z676,(R (R Z7216 u83 83) u89 89),Z676,Z676⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7818 u105 105),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z3181 u46 46),Z4414⟩,⟨⟨Z1121,(R Z7353 u75 75),Z1121,Z1121⟩,Z2145,Z3510,Z4692⟩,⟨⟨Z1371,(R (R Z7504 u82 82) u85 85),Z1371,Z1371⟩,(R u48 Z2465 48),Z3765,(R Z6831 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7055 u75 75) u83 83),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1602 96),(R Z7691 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2967 u50 50),Z4176⟩,⟨⟨Z748,(R Z7239 u89 89),Z748,Z748⟩,Z1927,(R u48 (R u32 Z3274 32) 48),Z4470⟩,⟨⟨Z1201,(R Z7401 u82 82),Z1201,Z1201⟩,Z2205,Z3613,(R Z6191 u89 89)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7532 u82 82) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2651 u50 50),Z3842,(R Z6906 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z6916,Z141,Z141⟩,⟨(R u96 Z1440 96),(R Z7545 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2674,Z3860⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R (R Z7084 u82 82) u89 89),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1607 96),(R (R Z7698 u89 89) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2993 u114 114) u121 121),Z4210⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7245 u89 89),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z1948 u46 46),Z3322,Z4506⟩,⟨⟨(R u32 Z1212 32),(R Z7410 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R (R (R (R Z2238 u75 75) u105 105) u108 108) u111 111),Z3618,(R (R Z6249 u75 75) u89 89)⟩⟩,⟨⟨⟨Z262,(R (R Z6952 u82 82) u105 105),Z262,Z262⟩,⟨Z1484,(R (R Z7585 u83 83) u89 89),Z1484,Z1484⟩,(R Z2756 u50 50),Z3978⟩,⟨⟨Z518,(R Z7153 u105 105),Z518,Z518⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7718 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3052,Z4296⟩,⟨⟨Z990,Z7286,Z990,Z990⟩,(R Z2001 u55 55),Z3392,Z4570⟩,⟨⟨(R u9 Z1257 9),(R Z7439 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,Z2314,Z3663,(R (R Z6507 u89 89) u105 105)⟩⟩,⟨⟨⟨Z320,(R Z6982 u89 89),Z320,Z320⟩,⟨(R u32 Z1531 32),(R (R Z7616 u83 83) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4062⟩,⟨⟨(R u9 Z625 9),Z7201,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1820,Z7760,Z1820,Z1820⟩,Z3121,Z4358⟩,⟨⟨Z1095,(R (R Z7330 u75 75) u83 83),Z1095,Z1095⟩,Z2084,Z3467,Z4652⟩,⟨⟨Z1327,(R Z7473 u105 105),Z1327,Z1327⟩,(R u112 (R u110 Z2388 110) 112),Z3733,(R (R Z6772 u75 75) u105 105)⟩⟩,⟨⟨⟨Z379,Z7013,Z379,Z379⟩,⟨(R u32 Z1574 32),(R Z7664 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u49 Z2904 49),Z4138⟩,⟨⟨Z702,(R Z7222 u83 83),Z702,Z702⟩,⟨Z1873,Z7847,Z1873,Z1873⟩,(R u110 Z3192 110),Z4434⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7370 u75 75) u105 105),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R Z2162 u46 46),Z3525,Z4714⟩,⟨⟨Z1378,(R (R Z7512 u82 82) u89 89),Z1378,Z1378⟩,(R u49 Z2577 49),Z3793,(R Z6838 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6932 u82 82),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1450 96),(R (R Z7551 u82 82) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2678 u114 114) u115 115),Z3868⟩,⟨⟨(R u9 Z466 9),(R (R Z7107 u85 85) u89 89),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1643 96),(R Z7703 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2999,Z4234⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7254,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1957,Z3335,Z4530⟩,⟨⟨(R u32 Z1221 32),(R Z7418 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2249 48),Z3633,Z6345⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6960 u83 83) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1502,(R (R Z7590 u83 83) u105 105),Z1502,Z1502⟩,Z2776,Z3998⟩,⟨⟨Z565,(R Z7178 u75 75),Z565,Z565⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7725 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3077,Z4318⟩,⟨⟨Z1005,(R (R Z7300 u75 75) u105 105),Z1005,Z1005⟩,(R u119 Z2019 119),Z3397,Z4594⟩,⟨⟨(R u9 Z1266 9),(R Z7446 u105 105),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u110 Z2329 110),Z3672,(R Z6541 u105 105)⟩⟩,⟨⟨⟨Z335,(R Z6986 u89 89),Z335,Z335⟩,⟨(R u32 Z1535 32),(R (R Z7634 u85 85) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2864 u55 55),Z4082⟩,⟨⟨Z647,(R Z7205 u82 82),Z647,Z647⟩,⟨Z1831,Z7775,Z1831,Z1831⟩,(R (R Z3152 u117 117) u121 121),Z4378⟩,⟨⟨Z1101,(R (R Z7344 u75 75) u89 89),Z1101,Z1101⟩,(R u9 Z2096 9),Z3495,Z4662⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R (R Z7489 u82 82) u83 83) u85 85),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2402 48),Z3758,(R (R Z6811 u83 83) u105 105)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7020 u105 105),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1578 32),(R (R Z7672 u85 85) u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u49 Z2911 49),Z4154⟩,⟨⟨Z714,(R Z7230 u85 85),Z714,Z714⟩,(R (R Z1897 u5 5) u33 33),Z3211,Z4446⟩,⟨⟨Z1159,(R (R Z7378 u75 75) u105 105),Z1159,Z1159⟩,Z2182,Z3563,Z5455⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z7517 u82 82) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u49 Z2590 49),Z3813,(R Z6868 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z186,Z6938,Z186,Z186⟩,⟨(R u96 Z1457 96),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u49 Z2698 49),Z3875⟩,⟨⟨Z475,(R (R Z7121 u89 89) u105 105),Z475,Z475⟩,⟨(R u96 Z1649 96),(R Z7709 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3031,Z4258⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7267,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u110 Z1968 110),Z3352,Z4538⟩,⟨⟨(R u96 Z1236 96),(R Z7424 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2259 48),Z3642,(R (R Z6405 u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6971 u85 85) u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7598 u83 83) u105 105),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2785 u114 114) u117 117),Z4022⟩,⟨⟨Z605,(R Z7189 u83 83),Z605,Z605⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z7732 u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,Z3093,Z4334⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z7317 u75 75) u82 82),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u48 Z2035 48),Z3451,Z4606⟩,⟨⟨(R Z1276 u17 17),Z7453,(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R (R Z2347 u105 105) u111 111),Z3688,(R Z6719 u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6991 u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7640 u85 85) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u119 Z2870 119),Z4102⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7210 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1848,(R Z7802 u105 105),Z1848,Z1848⟩,Z3158,Z4402⟩,⟨⟨Z1107,(R (R Z7348 u75 75) u89 89),Z1107,Z1107⟩,Z2136,Z3501,Z4680⟩,⟨⟨Z1360,(R (R Z7498 u82 82) u83 83),Z1360,Z1360⟩,(R u48 Z2408 48),Z3762,(R Z6826 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z7035,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1599 96),(R Z7688 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2959,Z4166⟩,⟨⟨Z724,(R Z7235 u85 85),Z724,Z724⟩,(R (R Z1923 u69 69) u117 117),(R u119 Z3252 119),Z4454⟩,⟨⟨(R u119 Z1184 119),(R Z7397 u75 75),(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2200,Z3589,(R Z6125 u89 89)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7524 u82 82) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2646,Z3829,(R Z6903 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6947 u82 82) u85 85),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1479,(R (R Z7580 u83 83) u89 89),Z1479,Z1479⟩,Z2748,Z3879⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z7126 u89 89),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7713 u89 89) u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3046 u115 115) u121 121),Z4278⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R Z7273 u105 105),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,Z1977,Z3380,Z4554⟩,⟨⟨(R u96 Z1244 96),(R Z7431 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2306,Z3651,(R (R Z6449 u85 85) u89 89)⟩⟩,⟨⟨⟨Z300,(R Z6976 u85 85),Z300,Z300⟩,⟨(R u32 Z1521 32),(R Z7611 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u119 Z2833 119),Z4042⟩,⟨⟨Z618,Z7194,Z618,Z618⟩,⟨(R (R Z1815 u67 67) u115 115),Z7745,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3105,Z4346⟩,⟨⟨Z1044,(R (R Z7323 u75 75) u83 83),Z1044,Z1044⟩,(R u48 Z2045 48),Z3456,Z4624⟩,⟨⟨Z1316,Z7465,Z1316,Z1316⟩,(R u112 (R u110 Z2378 110) 112),Z3710,(R Z6753 u89 89)⟩⟩,⟨⟨⟨Z374,Z6998,Z374,Z374⟩,⟨(R u96 Z1559 96),(R (R Z7645 u85 85) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2895 49),Z4126⟩,⟨⟨Z692,(R Z7217 u83 83),Z692,Z692⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7822 u105 105),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3182 u46 46),Z4416⟩,⟨⟨Z1137,(R (R Z7355 u75 75) u105 105),Z1137,Z1137⟩,Z2146,Z3517,Z4694⟩,⟨⟨Z1373,(R (R (R Z7505 u82 82) u85 85) u105 105),Z1373,Z1373⟩,(R u48 (R Z2471 u46 46) 48),Z3767,(R (R Z6832 u89 89) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),(R (R Z7057 u75 75) u89 89),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1603 96),(R Z7692 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2970 u50 50),Z4178⟩,⟨⟨Z764,(R Z7240 u89 89),Z764,Z764⟩,Z1930,(R u48 (R u32 Z3280 32) 48),Z4478⟩,⟨⟨(R u32 Z1203 32),(R Z7403 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2209,Z3614,Z6193⟩,⟨⟨(R u32 Z1426 32),(R Z7536 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2652 u50 50),Z3843,Z6907⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R (R Z6921 u75 75) u89 89),Z158,Z158⟩,⟨(R u96 Z1444 96),(R (R Z7546 u82 82) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2675 u114 114) u115 115),Z3861⟩,⟨⟨Z459,(R (R Z7088 u82 82) u105 105),Z459,Z459⟩,⟨(R u96 Z1608 96),(R Z7699 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2994 u114 114) u121 121),Z4212⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R Z7247 u89 89),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,(R Z1950 u46 46),Z3326,Z4518⟩,⟨⟨(R u32 Z1215 32),(R (R Z7412 u83 83) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R (R Z2241 u75 75) u105 105) u111 111),Z3619,(R (R Z6265 u75 75) u105 105)⟩⟩,⟨⟨⟨Z263,(R Z6954 u82 82),Z263,Z263⟩,⟨Z1485,(R (R Z7586 u83 83) u89 89),Z1485,Z1485⟩,(R Z2757 u50 50),Z3986⟩,⟨⟨Z522,(R Z7157 u105 105),Z522,Z522⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7720 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z3054,Z4298⟩,⟨⟨Z991,Z7291,Z991,Z991⟩,(R Z2002 u55 55),Z3393,Z4578⟩,⟨⟨Z1258,(R Z7441 u89 89),Z1258,Z1258⟩,Z2315,Z3665,(R Z6509 u89 89)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6983 u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),(R (R Z7617 u83 83) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2840,Z4070⟩,⟨⟨Z628,(R (R Z7202 u82 82) u83 83),Z628,Z628⟩,⟨Z1821,Z7762,Z1821,Z1821⟩,Z3126,Z4362⟩,⟨⟨Z1096,(R (R (R Z7332 u75 75) u85 85) u89 89),Z1096,Z1096⟩,Z2089,Z3488,Z4654⟩,⟨⟨Z1330,Z7480,Z1330,Z1330⟩,(R u112 (R u110 Z2389 110) 112),Z3735,(R Z6786 u105 105)⟩⟩,⟨⟨⟨Z380,Z7015,Z380,Z380⟩,⟨(R u32 Z1575 32),(R Z7666 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2907 49),Z4142⟩,⟨⟨(R u110 Z704 110),(R Z7224 u83 83),(R u110 Z704 110),(R u110 Z704 110)⟩,Z1879,(R u110 Z3201 110),Z4438⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7375 u75 75),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u110 Z2179 110),Z3531,Z4716⟩,⟨⟨Z1380,(R (R Z7513 u82 82) u89 89),Z1380,Z1380⟩,(R u49 Z2578 49),Z3794,(R Z6841 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6934 u85 85),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1451 96),(R Z7558 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u49 Z2686 49),Z3869⟩,⟨⟨(R u9 Z469 9),(R Z7118 u89 89),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1644 96),(R (R Z7705 u89 89) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3009,Z4236⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7256,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u110 Z1958 110),Z3337,Z4532⟩,⟨⟨(R u96 Z1229 96),(R Z7420 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2253 48),Z3635,Z6347⟩⟩,⟨⟨⟨Z287,(R (R Z6964 u83 83) u105 105),Z287,Z287⟩,⟨Z1508,(R Z7592 u83 83),Z1508,Z1508⟩,(R (R Z2781 u114 114) u117 117),Z4006⟩,⟨⟨Z588,(R (R Z7181 u75 75) u105 105),Z588,Z588⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7726 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3078,Z4322⟩,⟨⟨Z1014,(R (R (R Z7308 u75 75) u82 82) u85 85),Z1014,Z1014⟩,(R u119 Z2022 119),Z3433,Z4598⟩,⟨⟨Z1267,Z7448,Z1267,Z1267⟩,(R u110 Z2330 110),Z3674,Z6557⟩⟩,⟨⟨⟨Z336,(R Z6987 u89 89),Z336,Z336⟩,⟨(R u96 Z1546 96),(R (R Z7635 u85 85) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2865 u55 55),Z4086⟩,⟨⟨Z660,(R Z7206 u82 82),Z660,Z660⟩,⟨Z1834,(R Z7780 u105 105),Z1834,Z1834⟩,(R (R Z3153 u117 117) u121 121),Z4386⟩,⟨⟨Z1102,(R (R Z7345 u75 75) u89 89),Z1102,Z1102⟩,(R u9 Z2099 9),Z3496,Z4666⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2403 48),Z3759,(R Z6812 u83 83)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z7021 u105 105),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1579 32),(R Z7679 u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u49 Z2913 49),Z4158⟩,⟨⟨(R u110 Z715 110),(R (R Z7231 u85 85) u105 105),(R u110 Z715 110),(R u110 Z715 110)⟩,Z1899,(R Z3235 u55 55),Z4448⟩,⟨⟨Z1160,(R (R Z7380 u75 75) u105 105),Z1160,Z1160⟩,(R (R Z2186 u105 105) u108 108),Z3564,(R Z6055 u85 85)⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R Z7519 u82 82) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u49 Z2591 49),Z3823,(R Z6890 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6939 u105 105),Z187,Z187⟩,⟨(R u96 Z1458 96),(R (R Z7568 u83 83) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u49 Z2699 49),Z3876⟩,⟨⟨Z478,(R Z7122 u89 89),Z478,Z478⟩,⟨(R u96 Z1652 96),(R Z7710 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3032,Z4262⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7269,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1969,Z3357,Z4542⟩,⟨⟨(R u96 Z1238 96),(R Z7426 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2260 48),Z3644,(R Z6413 u83 83)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6972 u85 85),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7603 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u119 Z2821 119),Z4028⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z7190 u85 85),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7734 u105 105),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R (R Z3101 u108 108) u128 128),Z4336⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z7319 u75 75) u82 82),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u48 Z2039 48),Z3452,Z4610⟩,⟨⟨Z1307,(R Z7454 u105 105),Z1307,Z1307⟩,(R u112 (R u110 Z2375 110) 112),Z3703,(R Z6724 u105 105)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6993,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7641 u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u119 Z2873 119),Z4110⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7212 u82 82),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1854,Z7809,Z1854,Z1854⟩,Z3163,Z4406⟩,⟨⟨Z1108,(R (R Z7351 u75 75) u89 89),Z1108,Z1108⟩,Z2138,Z3505,Z4686⟩,⟨⟨Z1362,(R (R (R Z7501 u82 82) u85 85) u89 89),Z1362,Z1362⟩,(R u48 Z2409 48),Z3763,(R Z6829 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R Z7042 u89 89),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1600 96),(R Z7689 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2962,Z4170⟩,⟨⟨Z735,(R Z7237 u85 85),Z735,Z735⟩,Z1924,(R u119 Z3255 119),Z4458⟩,⟨⟨(R u119 Z1194 119),(R (R Z7399 u82 82) u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2203,Z3591,(R Z6127 u89 89)⟩,⟨⟨(R u32 Z1420 32),(R Z7526 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2647,Z3830,(R Z6904 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6948 u82 82) u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1480,(R (R (R Z7581 u83 83) u89 89) u105 105),Z1480,Z1480⟩,Z2749,Z3880⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7127 u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7715 u89 89) u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3047 u115 115) u121 121),Z4282⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R Z7275 u105 105),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,Z1978,Z3384,Z4556⟩,⟨⟨(R u96 Z1245 96),(R Z7433 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2310,Z3654,(R Z6489 u85 85)⟩⟩,⟨⟨⟨Z308,(R Z6977 u85 85),Z308,Z308⟩,⟨(R u32 Z1522 32),(R (R Z7612 u83 83) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4044⟩,⟨⟨Z621,(R Z7195 u105 105),Z621,Z621⟩,⟨(R (R Z1817 u67 67) u115 115),Z7747,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3108,Z4350⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z7324 u75 75) u83 83),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u48 Z2047 48),Z3458,Z4628⟩,⟨⟨Z1317,Z7467,Z1317,Z1317⟩,(R u112 (R u110 Z2385 110) 112),Z3713,(R Z6757 u105 105)⟩⟩,⟨⟨⟨Z375,Z7000,Z375,Z375⟩,⟨(R u96 Z1560 96),(R Z7647 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2898 49),Z4130⟩,⟨⟨(R Z694 u46 46),(R Z7219 u83 83),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1867 u104 104),(R Z7824 u105 105),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z3184 u46 46),Z4422⟩,⟨⟨Z1141,(R Z7359 u75 75),Z1141,Z1141⟩,Z2150,Z3519,Z4698⟩,⟨⟨Z1374,(R (R Z7507 u82 82) u85 85),Z1374,Z1374⟩,(R u49 Z2499 49),Z3769,(R Z6833 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z7061 u75 75) u105 105),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1604 96),(R Z7694 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2971 u50 50),Z4182⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R (R Z7241 u89 89) u105 105),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1931,(R u48 (R u32 Z3283 32) 48),Z4486⟩,⟨⟨(R u32 Z1206 32),(R (R Z7404 u82 82) u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2212,Z3615,(R Z6205 u105 105)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7539 u82 82) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2671,Z3852,Z6909⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R (R Z6925 u75 75) u105 105),Z160,Z160⟩,⟨(R u96 Z1445 96),(R (R Z7547 u82 82) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2676 u114 114) u115 115),Z3863⟩,⟨⟨(R u9 Z460 9),(R (R Z7096 u83 83) u89 89),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1632 32),(R Z7700 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2996 u114 114) u121 121),Z4218⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7249,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u110 Z1955 110),Z3328,Z4522⟩,⟨⟨(R u32 Z1216 32),(R Z7415 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2243 48),Z3620,(R (R Z6267 u75 75) u105 105)⟩⟩,⟨⟨⟨Z267,(R Z6956 u82 82),Z267,Z267⟩,⟨Z1486,(R Z7588 u83 83),Z1486,Z1486⟩,(R Z2759 u50 50),Z3990⟩,⟨⟨(R u9 Z528 9),(R Z7173 u75 75),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7722 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3073,Z4306⟩,⟨⟨Z992,(R (R Z7294 u75 75) u83 83),Z992,Z992⟩,(R u119 Z2015 119),Z3394,Z4582⟩,⟨⟨(R u9 Z1260 9),(R Z7443 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R Z2318 u46 46),Z3668,(R Z6511 u89 89)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6984 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1533 32),(R Z7624 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2861 u55 55),Z4078⟩,⟨⟨Z634,(R (R Z7203 u82 82) u85 85),Z634,Z634⟩,⟨Z1822,Z7767,Z1822,Z1822⟩,Z3135,Z4366⟩,⟨⟨Z1099,(R (R (R Z7336 u75 75) u85 85) u105 105),Z1099,Z1099⟩,(R u9 Z2090 9),Z3489,Z4656⟩,⟨⟨Z1349,Z7482,Z1349,Z1349⟩,(R u112 (R u110 Z2390 110) 112),Z3741,(R (R Z6795 u82 82) u89 89)⟩⟩,⟨⟨⟨Z382,(R Z7016 u105 105),Z382,Z382⟩,⟨(R u32 Z1576 32),(R (R Z7668 u85 85) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u49 Z2908 49),Z4146⟩,⟨⟨Z705,(R (R Z7227 u85 85) u89 89),Z705,Z705⟩,(R (R Z1894 u5 5) u33 33),(R u110 Z3203 110),Z4442⟩,⟨⟨Z1148,(R Z7376 u75 75),Z1148,Z1148⟩,(R u110 Z2180 110),Z3536,Z4722⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7514 u82 82) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u49 Z2579 49),Z3799,(R Z6864 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6935 u89 89),Z184,Z184⟩,⟨(R u96 Z1452 96),(R Z7560 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u49 Z2687 49),Z3873⟩,⟨⟨Z471,(R Z7119 u89 89),Z471,Z471⟩,⟨(R u96 Z1645 96),(R Z7706 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3020,Z4246⟩,⟨⟨Z894,Z7262,Z894,Z894⟩,(R u110 Z1959 110),Z3339,Z4534⟩,⟨⟨(R u96 Z1232 96),(R Z7422 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2254 48),Z3639,(R (R Z6357 u82 82) u89 89)⟩⟩,⟨⟨⟨Z289,(R Z6966 u83 83),Z289,Z289⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7594 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2782 u114 114) u117 117),Z4010⟩,⟨⟨Z590,(R Z7185 u75 75),Z590,Z590⟩,⟨Z1770,(R Z7730 u89 89),Z1770,Z1770⟩,Z3080,Z4326⟩,⟨⟨Z1015,(R (R (R Z7309 u75 75) u82 82) u89 89),Z1015,Z1015⟩,(R (R Z2025 u104 104) u111 111),Z3434,Z4600⟩,⟨⟨(R u9 Z1270 9),Z7450,(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u110 Z2331 110),Z3675,(R Z6641 u105 105)⟩⟩,⟨⟨⟨Z346,(R Z6989 u89 89),Z346,Z346⟩,⟨(R u96 Z1547 96),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2866,Z4094⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7207 u82 82),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1844,(R Z7781 u105 105),Z1844,Z1844⟩,(R (R Z3156 u117 117) u121 121),Z4394⟩,⟨⟨Z1104,(R (R (R Z7346 u75 75) u89 89) u105 105),Z1104,Z1104⟩,(R u9 Z2102 9),Z3498,Z4674⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R Z7493 u82 82) u83 83),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u48 Z2405 48),Z3760,(R (R Z6818 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),Z7028,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1581 32),(R Z7681 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2946,Z4162⟩,⟨⟨(R u110 Z716 110),(R Z7232 u85 85),(R u110 Z716 110),(R u110 Z716 110)⟩,(R (R Z1920 u69 69) u117 117),(R Z3236 u55 55),Z4450⟩,⟨⟨(R Z1172 u55 55),(R (R Z7381 u75 75) u105 105),(R Z1172 u55 55),(R Z1172 u55 55)⟩,Z2189,Z3566,(R Z6057 u89 89)⟩,⟨⟨Z1413,(R (R Z7521 u82 82) u89 89),Z1413,Z1413⟩,Z2628,Z3826,Z6896⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6941,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1466,(R (R Z7578 u83 83) u89 89),Z1466,Z1466⟩,(R u49 Z2700 49),Z3877⟩,⟨⟨Z497,(R Z7123 u89 89),Z497,Z497⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7711 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3035,Z4270⟩,⟨⟨Z941,Z7271,Z941,Z941⟩,(R u110 Z1970 110),Z3375,Z4546⟩,⟨⟨(R u96 Z1241 96),(R (R Z7427 u85 85) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2261 48),Z3647,(R Z6415 u83 83)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6974 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1519,(R (R Z7605 u83 83) u105 105),Z1519,Z1519⟩,(R u119 Z2822 119),Z4030⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R Z7191 u89 89),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1796,(R Z7741 u105 105),Z1796,Z1796⟩,(R (R Z3103 u108 108) u128 128),Z4338⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R (R (R Z7320 u75 75) u83 83) u85 85),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,(R u48 Z2041 48),Z3454,Z4614⟩,⟨⟨Z1312,Z7460,Z1312,Z1312⟩,(R u112 (R u110 Z2376 110) 112),Z3704,Z6725⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6994 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7642 u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2879,Z4114⟩,⟨⟨Z671,(R Z7214 u82 82),Z671,Z671⟩,⟨Z1860,Z7811,Z1860,Z1860⟩,(R Z3179 u46 46),Z4408⟩,⟨⟨Z1114,(R (R Z7352 u75 75) u89 89),Z1114,Z1114⟩,Z2144,Z3506,Z4688⟩,⟨⟨Z1369,(R (R Z7502 u82 82) u85 85),Z1369,Z1369⟩,(R u48 Z2411 48),Z3764,(R Z6830 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z7050,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1601 96),(R (R Z7690 u89 89) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2965,Z4174⟩,⟨⟨Z747,(R Z7238 u89 89),Z747,Z747⟩,Z1925,(R (R Z3260 u111 111) u128 128),Z4462⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7400 u82 82) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2204,Z3596,(R Z6189 u89 89)⟩,⟨⟨(R u32 Z1424 32),(R Z7528 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R Z2649 u50 50),Z3831,(R Z6905 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z6949 u82 82),Z247,Z247⟩,⟨Z1481,(R (R Z7582 u83 83) u89 89),Z1481,Z1481⟩,Z2750,Z3881⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z7130 u105 105),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1712,(R (R Z7716 u89 89) u105 105),Z1712,Z1712⟩,(R (R Z3049 u115 115) u121 121),Z4286⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7280,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,Z1990,Z3385,Z4562⟩,⟨⟨(R u96 Z1247 96),(R Z7436 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2312,Z3656,(R Z6503 u89 89)⟩⟩,⟨⟨⟨Z309,(R Z6979 u85 85),Z309,Z309⟩,⟨(R u32 Z1523 32),(R (R Z7613 u83 83) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4050⟩,⟨⟨Z622,Z7197,Z622,Z622⟩,⟨Z1818,(R Z7749 u105 105),Z1818,Z1818⟩,Z3109,Z4352⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z7325 u75 75) u83 83) u105 105),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u48 Z2048 48),Z3460,Z4630⟩,⟨⟨Z1322,(R Z7469 u105 105),Z1322,Z1322⟩,(R u112 (R u110 Z2386 110) 112),Z3715,Z6761⟩⟩,⟨⟨⟨Z377,(R Z7009 u105 105),Z377,Z377⟩,⟨Z1572,(R Z7649 u85 85),Z1572,Z1572⟩,(R u49 Z2901 49),Z4134⟩,⟨⟨(R Z695 u46 46),(R (R Z7220 u83 83) u105 105),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7831 u105 105),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3189,Z4426⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7363 u75 75) u105 105),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2156,Z3521,Z4702⟩,⟨⟨Z1375,(R (R Z7509 u82 82) u85 85),Z1375,Z1375⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3773,(R Z6834 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R Z7066 u75 75),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1605 96),(R Z7695 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2985,Z4186⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R Z7242 u89 89),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,Z1934,(R u48 (R u32 Z3284 32) 48),Z4492⟩,⟨⟨(R u32 Z1209 32),(R Z7406 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R (R Z2236 u105 105) u108 108) u111 111),Z3616,Z6221⟩,⟨⟨(R u32 Z1431 32),(R Z7541 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2672,Z3854,Z6912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20270 ok20270)
